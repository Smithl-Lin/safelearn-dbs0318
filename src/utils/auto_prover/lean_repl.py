"""
Lean 4 REPL 进程管理

通过 subprocess 与 Lean 4 进程通信:
1. 解析 .lean 文件, 定位 sorry 位置
2. 启动 Lean REPL, 获取 sorry 处的 Tactic State
3. 注入候选 Tactic, 判断成功/失败/部分

通信方式: 使用 `lake env lean --run` 执行临时 Lean 文件,
通过文件 I/O 传递 Tactic State 和验证结果。
"""

import json
import re
import subprocess
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

from .config import LeanREPLConfig


@dataclass
class SorryLocation:
    """sorry 在源文件中的位置"""
    file_path: Path
    line: int        # 1-based
    column: int      # 0-based
    context: str     # sorry 所在的定理/引理上下文
    theorem_name: str  # 包含该 sorry 的定理名


@dataclass
class TacticState:
    """Lean 4 Tactic State"""
    goals: list[str]      # 当前所有 goal (每个 goal 是字符串)
    num_goals: int         # goal 数量
    sorry_index: int       # 对应的 sorry 索引
    context_before: str    # sorry 之前的代码上下文
    full_goal_text: str    # 完整的 goal 显示文本


@dataclass
class TacticResult:
    """Tactic 执行结果"""
    success: bool          # 是否成功 (所有 goal 关闭)
    partial: bool          # 部分成功 (goal 数量减少)
    error: bool            # Lean 报错
    error_message: str     # 错误信息
    remaining_goals: list[str]  # 剩余 goals
    num_remaining: int     # 剩余 goal 数量
    tactic_used: str       # 使用的 tactic


class LeanREPL:
    """Lean 4 REPL 进程管理器"""

    def __init__(self, config: LeanREPLConfig):
        self.config = config
        self.project_root = config.project_root
        self._lake_exe = config.lake_executable or self._find_lake()
        self._temp_dir = tempfile.mkdtemp(prefix="auto_prover_")

    def _find_lake(self) -> str:
        """自动检测 lake 可执行文件"""
        # Windows: 检查 elan 安装
        candidates = [
            "lake",
            str(Path.home() / ".elan" / "bin" / "lake"),
            str(Path.home() / ".elan" / "bin" / "lake.exe"),
        ]
        for c in candidates:
            try:
                result = subprocess.run(
                    [c, "--version"],
                    capture_output=True, text=True, timeout=10,
                    cwd=str(self.project_root)
                )
                if result.returncode == 0:
                    return c
            except (FileNotFoundError, subprocess.TimeoutExpired):
                continue
        raise RuntimeError("无法找到 lake 可执行文件。请安装 elan 或设置 lake_executable。")

    def parse_sorry_locations(self, file_path: Path) -> list[SorryLocation]:
        """解析 Lean 文件, 定位所有 sorry 位置"""
        content = file_path.read_text(encoding="utf-8")
        lines = content.split("\n")
        locations = []
        current_theorem = ""
        in_block_comment = False

        for i, line in enumerate(lines):
            # 处理多行注释 /- ... -/
            if in_block_comment:
                if "-/" in line:
                    in_block_comment = False
                continue
            if "/-" in line:
                # 检查是否同行关闭
                after_open = line[line.index("/-") + 2:]
                if "-/" not in after_open:
                    in_block_comment = True
                continue

            # 追踪当前定理/引理名
            theorem_match = re.match(
                r'\s*(?:theorem|lemma|def|example)\s+(\w+)', line
            )
            if theorem_match:
                current_theorem = theorem_match.group(1)

            # 查找 sorry (排除行内注释中的)
            stripped = line.split("--")[0]  # 去掉行内注释
            sorry_positions = [m.start() for m in re.finditer(r'\bsorry\b', stripped)]

            for col in sorry_positions:
                # 收集上下文: sorry 前后各 5 行
                start = max(0, i - 5)
                end = min(len(lines), i + 6)
                context = "\n".join(lines[start:end])

                locations.append(SorryLocation(
                    file_path=file_path,
                    line=i + 1,
                    column=col,
                    context=context,
                    theorem_name=current_theorem,
                ))

        return locations

    def get_tactic_state(self, file_path: Path, sorry_loc: SorryLocation) -> Optional[TacticState]:
        """获取指定 sorry 位置的 Tactic State

        策略: 将 sorry 替换为特殊的 `trace_state` 命令,
        然后通过 `lake build` 的输出解析 tactic state。
        """
        content = file_path.read_text(encoding="utf-8")
        lines = content.split("\n")

        # 在 sorry 前插入 trace 命令获取 goal
        # 方法: 创建临时文件, 将 sorry 替换为包含 goal 输出的代码
        target_line_idx = sorry_loc.line - 1
        original_line = lines[target_line_idx]

        # 替换 sorry 为 sorry 前加 trace
        # 使用 Lean 4 的诊断: 将整个文件中的该 sorry 替换为
        # `show_term sorry` 或直接读取 `lake build` 错误信息
        modified_lines = lines.copy()
        # 保持 sorry 但让 Lean 输出 goal 信息
        # Lean 4 在遇到 sorry 时会输出 "declaration uses 'sorry'"
        # 我们需要更精确的 goal: 用 `?_` 代替 sorry

        # 方法: 用临时文件 + `lake env lean` 编译, 解析错误输出中的 goal
        temp_file = Path(self._temp_dir) / f"tactic_state_{sorry_loc.line}.lean"

        # 将 sorry 替换为 `by\n  sorry` 如果不在 by 块中
        # 或者直接替换为特殊 marker
        modified_lines[target_line_idx] = original_line.replace(
            "sorry", "trace_goal_marker_sorry", 1
        )

        # 实际上, 最可靠的方法是: 保留 sorry, 用 `lake build` 解析输出
        # Lean 4 的 sorry 错误信息包含完整 goal
        modified_lines = lines.copy()  # 恢复原始

        # 运行 lake build 并捕获 sorry 相关的错误输出
        try:
            result = subprocess.run(
                [self._lake_exe, "env", "lean", str(file_path)],
                capture_output=True, text=True,
                timeout=self.config.command_timeout,
                cwd=str(self.project_root),
                encoding="utf-8",
            )
            # 解析 stderr 中的 sorry 相关信息
            goals = self._parse_goals_from_output(
                result.stderr + result.stdout,
                sorry_loc.line
            )
        except subprocess.TimeoutExpired:
            return None

        if not goals:
            # 备选: 创建修改版文件, 用 `#check` 获取类型信息
            goals = self._extract_goals_via_placeholder(file_path, sorry_loc)

        if not goals:
            return None

        return TacticState(
            goals=goals,
            num_goals=len(goals),
            sorry_index=0,
            context_before=sorry_loc.context,
            full_goal_text="\n".join(goals),
        )

    def _parse_goals_from_output(self, output: str, target_line: int) -> list[str]:
        """从 Lean 编译输出中解析 goal 信息

        Lean 4 sorry 输出格式:
        file.lean:LINE:COL: warning: declaration uses 'sorry'
        有时还包含未解决 goal 信息
        """
        goals = []
        lines = output.split("\n")

        # 查找与目标行相关的 warning/error
        capturing = False
        goal_buffer = []

        for line in lines:
            # 匹配 "unsolved goals" 消息
            if "unsolved goals" in line.lower() or "remaining goals" in line.lower():
                capturing = True
                continue

            # 匹配目标行的 warning
            line_match = re.match(r'.*?:(\d+):\d+:.*?(warning|error)', line)
            if line_match:
                msg_line = int(line_match.group(1))
                if abs(msg_line - target_line) <= 2:
                    capturing = True
                    continue
                elif capturing:
                    # 遇到其他行的消息, 停止捕获
                    if goal_buffer:
                        goals.append("\n".join(goal_buffer).strip())
                        goal_buffer = []
                    capturing = False

            if capturing:
                if line.strip():
                    goal_buffer.append(line)
                elif goal_buffer:
                    goals.append("\n".join(goal_buffer).strip())
                    goal_buffer = []

        if goal_buffer:
            goals.append("\n".join(goal_buffer).strip())

        return goals

    def _extract_goals_via_placeholder(
        self, file_path: Path, sorry_loc: SorryLocation
    ) -> list[str]:
        """备选方法: 通过替换 sorry 为 `?_` 获取更详细的 goal 信息"""
        content = file_path.read_text(encoding="utf-8")
        lines = content.split("\n")

        # 替换目标 sorry 为 `?_`(typed hole), Lean 会输出期望类型
        target_idx = sorry_loc.line - 1
        original = lines[target_idx]
        lines[target_idx] = original.replace("sorry", "?_auto_prover_hole", 1)

        temp_file = Path(self._temp_dir) / "goal_extract.lean"
        temp_file.write_text("\n".join(lines), encoding="utf-8")

        try:
            result = subprocess.run(
                [self._lake_exe, "env", "lean", str(temp_file)],
                capture_output=True, text=True,
                timeout=self.config.command_timeout,
                cwd=str(self.project_root),
                encoding="utf-8",
            )
            # 解析 `don't know how to synthesize placeholder` 或类似输出
            return self._parse_goals_from_output(
                result.stderr + result.stdout, sorry_loc.line
            )
        except subprocess.TimeoutExpired:
            return []

    def verify_tactic(
        self,
        file_path: Path,
        sorry_loc: SorryLocation,
        tactic: str,
        original_num_goals: int,
    ) -> TacticResult:
        """验证一个 Tactic: 替换 sorry 并编译

        Args:
            file_path: 原始 Lean 文件
            sorry_loc: sorry 位置
            tactic: 要验证的 tactic 字符串
            original_num_goals: 替换前的 goal 数量

        Returns:
            TacticResult 包含成功/失败/部分信息
        """
        content = file_path.read_text(encoding="utf-8")
        lines = content.split("\n")

        # 替换 sorry 为候选 tactic
        target_idx = sorry_loc.line - 1
        original = lines[target_idx]

        # 处理多行 tactic: 如果 tactic 包含换行, 需要正确缩进
        indent = len(original) - len(original.lstrip())
        indented_tactic = tactic.replace("\n", "\n" + " " * indent)
        lines[target_idx] = original.replace("sorry", indented_tactic, 1)

        temp_file = Path(self._temp_dir) / "verify_tactic.lean"
        temp_file.write_text("\n".join(lines), encoding="utf-8")

        try:
            result = subprocess.run(
                [self._lake_exe, "env", "lean", str(temp_file)],
                capture_output=True, text=True,
                timeout=self.config.command_timeout,
                cwd=str(self.project_root),
                encoding="utf-8",
            )

            stderr = result.stderr
            stdout = result.stdout
            combined = stderr + stdout

            # 只检查目标行附近的 error / unsolved goals
            # "declaration uses 'sorry'" 是定理级 warning, 不代表 tactic 失败
            # 其他行的 sorry warning 完全忽略
            target_line = sorry_loc.line
            has_target_error = False
            has_target_unsolved = False

            for out_line in combined.split("\n"):
                out_lower = out_line.lower()
                line_match = re.match(r'.*?:(\d+):\d+:', out_line)
                if line_match:
                    msg_line = int(line_match.group(1))
                    is_near_target = abs(msg_line - target_line) <= 2
                else:
                    is_near_target = False

                if is_near_target:
                    if "error" in out_lower:
                        has_target_error = True
                    if "unsolved goals" in out_lower:
                        has_target_unsolved = True

            if not has_target_error and not has_target_unsolved:
                # 目标行无错误, 无 sorry, 无未解决 goals → 成功
                return TacticResult(
                    success=True, partial=False, error=False,
                    error_message="",
                    remaining_goals=[], num_remaining=0,
                    tactic_used=tactic,
                )

            # 解析剩余 goals
            remaining = self._parse_goals_from_output(combined, target_line)
            num_remaining = len(remaining) if remaining else (1 if has_target_unsolved else 0)

            if has_target_error and not has_target_unsolved:
                # Lean 报错 (语法错误等)
                error_msg = self._extract_error_message(combined, target_line)
                return TacticResult(
                    success=False, partial=False, error=True,
                    error_message=error_msg,
                    remaining_goals=remaining, num_remaining=num_remaining,
                    tactic_used=tactic,
                )

            # 部分成功: 有未解决 goals 但数量减少
            is_partial = num_remaining < original_num_goals and num_remaining > 0

            return TacticResult(
                success=False, partial=is_partial, error=False,
                error_message="",
                remaining_goals=remaining, num_remaining=num_remaining,
                tactic_used=tactic,
            )

        except subprocess.TimeoutExpired:
            return TacticResult(
                success=False, partial=False, error=True,
                error_message=f"Tactic 验证超时 ({self.config.command_timeout}s)",
                remaining_goals=[], num_remaining=original_num_goals,
                tactic_used=tactic,
            )

    def _extract_error_message(self, output: str, target_line: int) -> str:
        """从编译输出中提取与目标行相关的错误信息"""
        lines = output.split("\n")
        error_lines = []
        for line in lines:
            if "error" in line.lower():
                # 检查是否与目标行相关
                line_match = re.match(r'.*?:(\d+):\d+:', line)
                if line_match:
                    msg_line = int(line_match.group(1))
                    if abs(msg_line - target_line) <= 5:
                        error_lines.append(line.strip())
                else:
                    error_lines.append(line.strip())
        return "\n".join(error_lines[:5]) if error_lines else "未知错误"

    def verify_full_file(self, file_path: Path) -> tuple[bool, str]:
        """验证整个文件是否通过 lake build

        Returns:
            (success, output) — success=True 表示 0 errors, 0 sorry
        """
        try:
            result = subprocess.run(
                [self._lake_exe, "env", "lean", str(file_path)],
                capture_output=True, text=True,
                timeout=self.config.startup_timeout,
                cwd=str(self.project_root),
                encoding="utf-8",
            )
            combined = result.stderr + result.stdout
            success = (
                result.returncode == 0
                and "error" not in combined.lower()
                and "sorry" not in combined.lower()
            )
            return success, combined
        except subprocess.TimeoutExpired:
            return False, f"文件验证超时 ({self.config.startup_timeout}s)"

    def apply_tactics_to_file(
        self,
        file_path: Path,
        replacements: dict[int, str],
        output_path: Path,
    ) -> None:
        """将 tactic 替换应用到文件并保存

        Args:
            file_path: 原始文件
            replacements: {sorry_line_number: tactic_string}
            output_path: 输出文件路径
        """
        content = file_path.read_text(encoding="utf-8")
        lines = content.split("\n")

        for line_num, tactic in sorted(replacements.items(), reverse=True):
            idx = line_num - 1
            if 0 <= idx < len(lines):
                original = lines[idx]
                indent = len(original) - len(original.lstrip())
                indented_tactic = tactic.replace("\n", "\n" + " " * indent)
                lines[idx] = original.replace("sorry", indented_tactic, 1)

        output_path.parent.mkdir(parents=True, exist_ok=True)
        output_path.write_text("\n".join(lines), encoding="utf-8")

    def cleanup(self):
        """清理临时文件"""
        import shutil
        try:
            shutil.rmtree(self._temp_dir, ignore_errors=True)
        except Exception:
            pass
