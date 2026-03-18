"""
auto_prover.py — MCTS 证明搜索引擎 主入口

G3 Gate 工程准入产物:
  接收含 sorry 的 Lean 4 文件 → 自动搜索 Tactic 填充 → 输出完成的证明

用法:
  # 端到端处理
  python -m src.utils.auto_prover.auto_prover --input file.lean --output solved.lean

  # 测试 REPL 通信
  python -m src.utils.auto_prover.auto_prover --test-repl file.lean

  # RAG 检索测试
  python -m src.utils.auto_prover.auto_prover --test-rag "∀ x : ℝ, 0 < x → x * x > 0"

  # 构建 Mathlib 索引
  python -m src.utils.auto_prover.auto_prover --build-index
"""

import argparse
import json
import logging
import sys
import time
from pathlib import Path
from typing import Optional

from .config import AutoProverConfig
from .lean_repl import LeanREPL, SorryLocation
from .mcts_engine import MCTSEngine, SearchResult
from .tactic_generator import TacticGenerator
from .mathlib_rag import MathLibRAG

logger = logging.getLogger(__name__)


class AutoProver:
    """MCTS 证明搜索引擎 — 主控制器"""

    def __init__(self, config: Optional[AutoProverConfig] = None):
        self.config = config or AutoProverConfig()

        # 初始化组件
        self.lean_repl = LeanREPL(self.config.lean)
        self.tactic_gen = TacticGenerator(self.config.tactic)
        self.rag = MathLibRAG(self.config.rag) if self.config.enable_rag else None
        self.mcts = MCTSEngine(self.config.mcts, self.lean_repl, self.tactic_gen)

    def prove_file(
        self,
        input_path: Path,
        output_path: Optional[Path] = None,
    ) -> dict:
        """端到端处理: 解析 sorry → MCTS 搜索 → 输出证明

        Args:
            input_path: 含 sorry 的 Lean 文件
            output_path: 输出文件路径 (默认: input_solved.lean)

        Returns:
            处理报告 dict
        """
        start_time = time.time()
        input_path = Path(input_path)

        if output_path is None:
            output_path = input_path.with_stem(input_path.stem + "_solved")

        logger.info(f"开始处理: {input_path}")

        # 1. 解析 sorry 位置
        sorry_locations = self.lean_repl.parse_sorry_locations(input_path)
        logger.info(f"找到 {len(sorry_locations)} 个 sorry")

        if not sorry_locations:
            logger.info("文件中没有 sorry, 无需处理")
            return {
                "success": True,
                "num_sorry": 0,
                "num_solved": 0,
                "time_elapsed": 0.0,
            }

        # 2. 加载 RAG 索引 (如果启用)
        rag_available = False
        if self.rag:
            rag_available = self.rag.load_index()
            if not rag_available:
                logger.warning("RAG 索引未加载, 将不使用检索增强")

        # 3. 逐个处理 sorry
        replacements = {}
        results_log = []

        for i, sorry_loc in enumerate(sorry_locations):
            logger.info(
                f"处理 sorry {i+1}/{len(sorry_locations)}: "
                f"行 {sorry_loc.line}, 定理 {sorry_loc.theorem_name}"
            )

            # 获取 tactic state
            tactic_state = self.lean_repl.get_tactic_state(input_path, sorry_loc)
            if tactic_state is None:
                logger.warning(f"  无法获取 tactic state, 跳过")
                results_log.append({
                    "sorry_line": sorry_loc.line,
                    "theorem": sorry_loc.theorem_name,
                    "status": "skipped",
                    "reason": "无法获取 tactic state",
                })
                continue

            logger.info(f"  Goals: {tactic_state.num_goals}")
            logger.info(f"  Goal text: {tactic_state.full_goal_text[:200]}...")

            # RAG 检索
            rag_results = None
            if rag_available:
                search_results = self.rag.search(tactic_state.full_goal_text)
                if search_results:
                    rag_results = self.rag.format_results(search_results)
                    logger.info(f"  RAG 返回 {len(search_results)} 个相关定理")

            # MCTS 搜索
            search_result = self.mcts.search(
                file_path=input_path,
                sorry_loc=sorry_loc,
                initial_state=tactic_state,
                rag_results=rag_results,
            )

            if search_result.success:
                # 成功: 记录替换
                combined_tactic = "\n  ".join(search_result.tactic_sequence)
                replacements[sorry_loc.line] = combined_tactic
                logger.info(
                    f"  成功! tactic: {combined_tactic[:100]}... "
                    f"(迭代={search_result.iterations}, "
                    f"耗时={search_result.time_elapsed:.1f}s)"
                )
                results_log.append({
                    "sorry_line": sorry_loc.line,
                    "theorem": sorry_loc.theorem_name,
                    "status": "solved",
                    "tactic": combined_tactic,
                    "iterations": search_result.iterations,
                    "nodes_explored": search_result.nodes_explored,
                    "time": search_result.time_elapsed,
                })
            else:
                logger.warning(
                    f"  失败. 迭代={search_result.iterations}, "
                    f"耗时={search_result.time_elapsed:.1f}s"
                )
                best_info = ""
                if search_result.best_partial and search_result.best_partial.result:
                    best_info = (
                        f", 最佳部分结果: 剩余 {search_result.best_partial.result.num_remaining} goals"
                    )
                results_log.append({
                    "sorry_line": sorry_loc.line,
                    "theorem": sorry_loc.theorem_name,
                    "status": "failed",
                    "iterations": search_result.iterations,
                    "nodes_explored": search_result.nodes_explored,
                    "time": search_result.time_elapsed,
                    "best_partial": best_info,
                })

        # 4. 生成输出文件
        if replacements:
            self.lean_repl.apply_tactics_to_file(
                input_path, replacements, output_path
            )
            logger.info(f"输出文件: {output_path}")

            # 5. 验证输出文件
            success, verify_output = self.lean_repl.verify_full_file(output_path)
            if success:
                logger.info("验证通过: 输出文件 0 errors, 0 sorry!")
            else:
                logger.warning(f"验证未通过: {verify_output[:300]}")
        else:
            logger.warning("未能解决任何 sorry")

        total_time = time.time() - start_time
        num_solved = sum(1 for r in results_log if r["status"] == "solved")

        report = {
            "success": num_solved == len(sorry_locations),
            "num_sorry": len(sorry_locations),
            "num_solved": num_solved,
            "success_rate": num_solved / len(sorry_locations) if sorry_locations else 0,
            "time_elapsed": total_time,
            "input_file": str(input_path),
            "output_file": str(output_path) if replacements else None,
            "details": results_log,
        }

        # 保存报告
        self._save_report(report, input_path)

        return report

    def test_repl(self, file_path: Path) -> bool:
        """测试 REPL 通信 (G3.1a 验收)"""
        file_path = Path(file_path)
        logger.info(f"测试 REPL 通信: {file_path}")

        # 1. 解析 sorry
        locations = self.lean_repl.parse_sorry_locations(file_path)
        logger.info(f"  找到 {len(locations)} 个 sorry")

        if not locations:
            logger.info("  文件中没有 sorry")
            return True

        # 2. 获取 tactic state
        for loc in locations:
            state = self.lean_repl.get_tactic_state(file_path, loc)
            if state:
                logger.info(f"  行 {loc.line}: {state.num_goals} goals")
                logger.info(f"  Goal: {state.full_goal_text[:200]}")
            else:
                logger.warning(f"  行 {loc.line}: 无法获取 tactic state")

        return True

    def test_rag(self, query: str, top_k: int = 10) -> list:
        """测试 RAG 检索 (G3.2b 验收)"""
        if self.rag is None:
            logger.error("RAG 未启用")
            return []

        if not self.rag.load_index():
            logger.error("RAG 索引未加载, 请先运行 --build-index")
            return []

        start_time = time.time()
        results = self.rag.search(query, top_k)
        elapsed = time.time() - start_time

        logger.info(f"检索耗时: {elapsed:.3f}s (要求 < 2s)")
        for entry, dist in results:
            logger.info(f"  [{dist:.4f}] {entry.module}.{entry.name}")
            logger.info(f"    {entry.signature[:100]}")

        return results

    def build_index(self) -> int:
        """构建 Mathlib 索引 (G3.2a 验收)"""
        if self.rag is None:
            logger.error("RAG 未启用")
            return 0
        return self.rag.build_index()

    def _save_report(self, report: dict, input_path: Path):
        """保存处理报告"""
        output_dir = self.config.output_dir
        output_dir.mkdir(parents=True, exist_ok=True)

        report_path = output_dir / f"{input_path.stem}_report.json"
        with open(report_path, "w", encoding="utf-8") as f:
            json.dump(report, f, ensure_ascii=False, indent=2)
        logger.info(f"报告已保存: {report_path}")

    def cleanup(self):
        """清理资源"""
        self.lean_repl.cleanup()


def main():
    """命令行入口"""
    parser = argparse.ArgumentParser(
        description="auto_prover — MCTS 证明搜索引擎"
    )
    parser.add_argument(
        "--input", type=str,
        help="输入 Lean 文件 (含 sorry)"
    )
    parser.add_argument(
        "--output", type=str, default=None,
        help="输出 Lean 文件 (默认: input_solved.lean)"
    )
    parser.add_argument(
        "--test-repl", type=str, default=None,
        help="测试 REPL 通信"
    )
    parser.add_argument(
        "--test-rag", type=str, default=None,
        help="测试 RAG 检索 (传入查询字符串)"
    )
    parser.add_argument(
        "--build-index", action="store_true",
        help="构建 Mathlib 索引"
    )
    parser.add_argument(
        "--top-k", type=int, default=10,
        help="RAG 检索返回数量"
    )
    parser.add_argument(
        "--max-iterations", type=int, default=None,
        help="MCTS 最大迭代次数"
    )
    parser.add_argument(
        "--timeout", type=float, default=None,
        help="总超时时间 (秒)"
    )
    parser.add_argument(
        "--no-rag", action="store_true",
        help="禁用 RAG 检索增强"
    )
    parser.add_argument(
        "--log-level", type=str, default="INFO",
        choices=["DEBUG", "INFO", "WARNING", "ERROR"],
        help="日志级别"
    )

    args = parser.parse_args()

    # 配置日志
    logging.basicConfig(
        level=getattr(logging, args.log_level),
        format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
        datefmt="%H:%M:%S",
    )

    # 构建配置
    config = AutoProverConfig()
    config.log_level = args.log_level

    if args.no_rag:
        config.enable_rag = False
    if args.max_iterations:
        config.mcts.max_iterations = args.max_iterations
    if args.timeout:
        config.mcts.total_timeout = args.timeout

    # 创建 prover
    prover = AutoProver(config)

    try:
        if args.build_index:
            count = prover.build_index()
            print(f"索引构建完成: {count} 个定理")

        elif args.test_repl:
            prover.test_repl(Path(args.test_repl))

        elif args.test_rag:
            results = prover.test_rag(args.test_rag, args.top_k)
            if not results:
                print("未找到相关定理")

        elif args.input:
            output_path = Path(args.output) if args.output else None
            report = prover.prove_file(Path(args.input), output_path)

            # 打印摘要
            print(f"\n{'='*60}")
            print(f"auto_prover 报告")
            print(f"{'='*60}")
            print(f"输入文件: {report['input_file']}")
            print(f"sorry 总数: {report['num_sorry']}")
            print(f"已解决: {report['num_solved']}")
            print(f"成功率: {report['success_rate']:.1%}")
            print(f"总耗时: {report['time_elapsed']:.1f}s")
            if report['output_file']:
                print(f"输出文件: {report['output_file']}")
            print(f"完全成功: {'是' if report['success'] else '否'}")
            print(f"{'='*60}")

            sys.exit(0 if report['success'] else 1)

        else:
            parser.print_help()
            sys.exit(1)

    finally:
        prover.cleanup()


if __name__ == "__main__":
    main()
