"""
MCTS 搜索引擎 — 证明搜索核心

Monte Carlo Tree Search for Lean 4 proof search:
  1. Select: UCB1 选择最优节点
  2. Expand: LLM 生成候选 Tactic
  3. Simulate: Lean REPL 验证 Tactic
  4. Backpropagate: 更新节点价值

搜索树的每个节点代表一个 Tactic State,
边代表施加的 Tactic。
"""

import logging
import math
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional

from .config import MCTSConfig
from .lean_repl import LeanREPL, SorryLocation, TacticResult, TacticState
from .tactic_generator import TacticCandidate, TacticGenerator

logger = logging.getLogger(__name__)


@dataclass
class MCTSNode:
    """MCTS 搜索树节点"""
    # 节点标识
    node_id: int
    parent: Optional["MCTSNode"] = None
    children: list["MCTSNode"] = field(default_factory=list)

    # 状态信息
    tactic_state: Optional[TacticState] = None  # 当前 tactic state
    tactic_applied: str = ""                      # 到达此节点所用的 tactic
    depth: int = 0                                # 深度 (根=0)

    # MCTS 统计
    visit_count: int = 0     # N(s)
    total_value: float = 0.0  # Q(s) 累计
    prior: float = 0.5        # P(s) 先验 (来自 LLM 置信度)

    # 结果
    is_terminal: bool = False  # 是否为终端节点 (成功或无法继续)
    is_success: bool = False   # 是否成功关闭所有 goals
    result: Optional[TacticResult] = None

    @property
    def q_value(self) -> float:
        """平均价值 Q(s) = total_value / visit_count"""
        if self.visit_count == 0:
            return 0.0
        return self.total_value / self.visit_count

    def ucb1(self, exploration_constant: float) -> float:
        """UCB1 值: Q/N + c * sqrt(ln(N_parent) / N)"""
        if self.visit_count == 0:
            return float("inf")  # 未访问的节点优先
        parent_visits = self.parent.visit_count if self.parent else 1
        exploitation = self.q_value
        exploration = exploration_constant * math.sqrt(
            math.log(parent_visits) / self.visit_count
        )
        return exploitation + exploration

    @property
    def tactic_sequence(self) -> list[str]:
        """从根到当前节点的 tactic 序列"""
        sequence = []
        node = self
        while node.parent is not None:
            if node.tactic_applied:
                sequence.append(node.tactic_applied)
            node = node.parent
        return list(reversed(sequence))


@dataclass
class SearchResult:
    """搜索结果"""
    success: bool               # 是否找到完整证明
    tactic_sequence: list[str]  # 成功时的 tactic 序列
    iterations: int             # 总迭代次数
    nodes_explored: int         # 探索的节点总数
    time_elapsed: float         # 耗时 (秒)
    best_partial: Optional[MCTSNode] = None  # 最佳部分结果


class MCTSEngine:
    """MCTS 证明搜索引擎"""

    def __init__(
        self,
        config: MCTSConfig,
        lean_repl: LeanREPL,
        tactic_gen: TacticGenerator,
    ):
        self.config = config
        self.lean_repl = lean_repl
        self.tactic_gen = tactic_gen
        self._node_counter = 0
        self._best_node: Optional[MCTSNode] = None

    def search(
        self,
        file_path: Path,
        sorry_loc: SorryLocation,
        initial_state: TacticState,
        rag_results: Optional[list[str]] = None,
    ) -> SearchResult:
        """执行 MCTS 搜索, 尝试找到替换 sorry 的 tactic 序列

        Args:
            file_path: Lean 源文件
            sorry_loc: sorry 位置
            initial_state: sorry 处的初始 tactic state
            rag_results: RAG 检索到的相关定理

        Returns:
            SearchResult
        """
        start_time = time.time()
        self._node_counter = 0
        self._best_node = None

        # 创建根节点
        root = self._create_node(
            parent=None,
            tactic_state=initial_state,
            tactic_applied="",
            depth=0,
        )

        iterations = 0
        nodes_explored = 1

        for iteration in range(self.config.max_iterations):
            # 检查超时
            elapsed = time.time() - start_time
            if elapsed >= self.config.total_timeout:
                logger.info(f"搜索超时 ({self.config.total_timeout}s), "
                           f"已迭代 {iteration} 次")
                break

            iterations = iteration + 1

            # 1. SELECT: 从根选择最优叶节点
            leaf = self._select(root)

            if leaf.is_terminal:
                if leaf.is_success:
                    # 已找到成功路径
                    break
                # 终端但失败, 回溯
                self._backpropagate(leaf, self.config.reward_failure)
                continue

            # 2. EXPAND: LLM 生成候选 tactic
            candidates = self.tactic_gen.generate_candidates(
                goal_text=leaf.tactic_state.full_goal_text if leaf.tactic_state else "",
                context=sorry_loc.context,
                rag_results=rag_results,
            )

            if not candidates:
                leaf.is_terminal = True
                self._backpropagate(leaf, self.config.reward_failure)
                continue

            # 3. SIMULATE: 对每个候选 tactic, 在 Lean 中验证
            for candidate in candidates[:self.config.max_width]:
                if leaf.depth + 1 > self.config.max_depth:
                    break

                # 构建从根到此处的 tactic 序列 + 新候选
                full_sequence = leaf.tactic_sequence + [candidate.tactic]

                # 验证: 将整个 tactic 序列应用到原始文件
                result = self._verify_sequence(
                    file_path, sorry_loc, full_sequence,
                    initial_state.num_goals
                )
                nodes_explored += 1

                # 创建子节点
                child = self._create_node(
                    parent=leaf,
                    tactic_state=None,  # 可后续填充
                    tactic_applied=candidate.tactic,
                    depth=leaf.depth + 1,
                    prior=candidate.confidence,
                )
                child.result = result
                leaf.children.append(child)

                # 判断结果
                if result.success:
                    child.is_terminal = True
                    child.is_success = True
                    reward = self.config.reward_success
                    self._backpropagate(child, reward)
                    logger.info(
                        f"找到证明! 迭代={iteration}, 深度={child.depth}, "
                        f"序列={full_sequence}"
                    )
                    return SearchResult(
                        success=True,
                        tactic_sequence=child.tactic_sequence,
                        iterations=iterations,
                        nodes_explored=nodes_explored,
                        time_elapsed=time.time() - start_time,
                    )
                elif result.error:
                    child.is_terminal = True
                    reward = self.config.reward_error
                elif result.partial:
                    reward = self.config.reward_partial
                    # 更新最佳部分结果
                    if (self._best_node is None or
                            result.num_remaining < (self._best_node.result.num_remaining
                                                    if self._best_node.result else float("inf"))):
                        self._best_node = child
                else:
                    child.is_terminal = True
                    reward = self.config.reward_failure

                # 4. BACKPROPAGATE
                self._backpropagate(child, reward)

        # 搜索结束, 未找到完整证明
        elapsed = time.time() - start_time
        return SearchResult(
            success=False,
            tactic_sequence=[],
            iterations=iterations,
            nodes_explored=nodes_explored,
            time_elapsed=elapsed,
            best_partial=self._best_node,
        )

    def _create_node(self, **kwargs) -> MCTSNode:
        """创建新节点"""
        self._node_counter += 1
        return MCTSNode(node_id=self._node_counter, **kwargs)

    def _select(self, node: MCTSNode) -> MCTSNode:
        """UCB1 选择: 从根到叶的路径"""
        current = node
        while current.children and not current.is_terminal:
            # 选择 UCB1 最大的子节点
            best_child = max(
                current.children,
                key=lambda c: c.ucb1(self.config.exploration_constant)
            )
            # 如果所有子节点都是终端, 当前节点也标为终端
            if all(c.is_terminal for c in current.children):
                current.is_terminal = True
                return current
            # 如果最佳子节点是终端, 跳过它
            if best_child.is_terminal:
                non_terminal = [c for c in current.children if not c.is_terminal]
                if not non_terminal:
                    current.is_terminal = True
                    return current
                best_child = max(
                    non_terminal,
                    key=lambda c: c.ucb1(self.config.exploration_constant)
                )
            current = best_child
        return current

    def _backpropagate(self, node: MCTSNode, reward: float):
        """回溯: 从叶到根更新价值"""
        current: Optional[MCTSNode] = node
        while current is not None:
            current.visit_count += 1
            current.total_value += reward
            current = current.parent

    def _verify_sequence(
        self,
        file_path: Path,
        sorry_loc: SorryLocation,
        tactic_sequence: list[str],
        original_num_goals: int,
    ) -> TacticResult:
        """验证 tactic 序列: 将序列组合为单个 tactic 块并验证

        如果序列只有一个 tactic, 直接验证。
        如果有多个, 用换行连接 (Lean 4 tactic 块)。
        """
        if len(tactic_sequence) == 1:
            combined_tactic = tactic_sequence[0]
        else:
            # 多个 tactic: 用换行连接
            combined_tactic = "\n  ".join(tactic_sequence)

        return self.lean_repl.verify_tactic(
            file_path=file_path,
            sorry_loc=sorry_loc,
            tactic=combined_tactic,
            original_num_goals=original_num_goals,
        )

    def get_search_stats(self, root: MCTSNode) -> dict:
        """获取搜索统计信息"""
        def count_nodes(node: MCTSNode) -> tuple[int, int, int]:
            """返回 (total, success, terminal)"""
            total = 1
            success = 1 if node.is_success else 0
            terminal = 1 if node.is_terminal else 0
            for child in node.children:
                t, s, te = count_nodes(child)
                total += t
                success += s
                terminal += te
            return total, success, terminal

        total, success, terminal = count_nodes(root)
        return {
            "total_nodes": total,
            "success_nodes": success,
            "terminal_nodes": terminal,
            "max_depth_reached": self._get_max_depth(root),
            "max_width_reached": max(
                len(n.children) for n in self._all_nodes(root)
            ) if total > 1 else 0,
        }

    def _get_max_depth(self, node: MCTSNode) -> int:
        if not node.children:
            return node.depth
        return max(self._get_max_depth(c) for c in node.children)

    def _all_nodes(self, node: MCTSNode) -> list[MCTSNode]:
        result = [node]
        for child in node.children:
            result.extend(self._all_nodes(child))
        return result
