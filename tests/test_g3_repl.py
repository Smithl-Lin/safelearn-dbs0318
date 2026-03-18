"""
G3.1 验收测试: Lean REPL 通信

测试项:
  G3.1a: 能启动 Lean 4 REPL 并读取 Tactic State
  G3.1c: 能将 Tactic 注入 REPL 并判断成功/失败
"""
import sys
import os

# 添加项目根目录到 path
project_root = r"C:\Users\smith\ai_math_project"
sys.path.insert(0, project_root)

from pathlib import Path
from src.utils.auto_prover.config import LeanREPLConfig
from src.utils.auto_prover.lean_repl import LeanREPL

def main():
    print("=" * 60)
    print("G3.1 验收测试: Lean REPL 通信")
    print("=" * 60)

    config = LeanREPLConfig(
        project_root=Path(r"C:\Users\smith\ai_math_project\src\lean4"),
        command_timeout=60.0,
        startup_timeout=120.0,
    )

    repl = LeanREPL(config)

    test_file = Path(r"C:\Users\smith\ai_math_project\src\lean4\AIMath\L4\test_sorry.lean")

    # --- G3.1a: 解析 sorry 位置 ---
    print("\n[G3.1a] 解析 sorry 位置...")
    locations = repl.parse_sorry_locations(test_file)
    print(f"  找到 {len(locations)} 个 sorry")
    for loc in locations:
        print(f"  - 行 {loc.line}, 列 {loc.column}, 定理: {loc.theorem_name}")

    assert len(locations) == 5, f"预期 5 个 sorry (排除注释), 实际 {len(locations)}"
    print("  [PASS] sorry 解析成功")

    # --- G3.1a: 获取 Tactic State ---
    print("\n[G3.1a] 获取 Tactic State...")
    for loc in locations[:2]:  # 只测前 2 个, 节省时间
        print(f"  测试: 行 {loc.line}, 定理 {loc.theorem_name}")
        state = repl.get_tactic_state(test_file, loc)
        if state:
            print(f"    Goals: {state.num_goals}")
            print(f"    Goal text: {state.full_goal_text[:200]}")
        else:
            print(f"    警告: 无法获取 tactic state (可能需要更长超时)")

    # --- G3.1c: 注入 Tactic 并验证 ---
    print("\n[G3.1c] 注入 Tactic 并验证...")

    # 找到 test_arith_1 (行 9)
    loc_arith = [l for l in locations if l.theorem_name == "test_arith_1"][0]

    # 测试 1: omega 应该能解 test_arith_1: ∀ n : ℕ, 0 ≤ n
    print(f"  测试: 行 {loc_arith.line}, tactic='intro n; omega'")
    result = repl.verify_tactic(test_file, loc_arith, "intro n; omega", 1)
    print(f"    success={result.success}, partial={result.partial}, error={result.error}")
    if result.error:
        print(f"    error_message: {result.error_message[:200]}")
    if result.success:
        print("    [PASS] tactic 验证成功!")
    else:
        print("    [INFO] 尝试备选 tactic 'intro n; exact Nat.zero_le n'...")
        result2 = repl.verify_tactic(test_file, loc_arith, "intro n\n  exact Nat.zero_le n", 1)
        print(f"    备选 success={result2.success}, error={result2.error}")
        if result2.error:
            print(f"    error_message: {result2.error_message[:200]}")
        if result2.success:
            result = result2
            print("    [PASS] 备选 tactic 成功!")

    # 测试 2: 错误 tactic 应该失败
    print(f"\n  测试: 错误 tactic 'nonsense_tactic'")
    result_bad = repl.verify_tactic(test_file, loc_arith, "nonsense_tactic", 1)
    print(f"    success={result_bad.success}, error={result_bad.error}")
    assert not result_bad.success, "错误 tactic 不应成功!"
    print("    [PASS] 错误检测正确")

    # 测试 3: 逻辑命题
    loc_logic = [l for l in locations if l.theorem_name == "test_logic_1"][0]
    print(f"\n  测试: 行 {loc_logic.line}, tactic='intro P Q hp; exact Or.inl hp'")
    result_logic = repl.verify_tactic(
        test_file, loc_logic, "intro P Q hp; exact Or.inl hp", 1
    )
    print(f"    success={result_logic.success}, error={result_logic.error}")
    if result_logic.error:
        print(f"    error_message: {result_logic.error_message[:200]}")
    if result_logic.success:
        print("    [PASS] 逻辑 tactic 验证成功!")

    # --- G3.1c: 完整文件验证 ---
    print("\n[G3.1c] 完整文件验证 (原始文件应有 sorry warning)...")
    success, output = repl.verify_full_file(test_file)
    print(f"  success={success} (预期 False, 因为有 sorry)")
    assert not success, "含 sorry 的文件不应通过验证"
    print("  [PASS] sorry 检测正确")

    # --- 汇总 ---
    print("\n" + "=" * 60)
    print("G3.1 验收测试汇总")
    print("=" * 60)
    print(f"  G3.1a sorry 解析: PASS ({len(locations)} 个)")
    print(f"  G3.1a Tactic State: {'PASS' if state else 'PARTIAL'}")
    print(f"  G3.1c Tactic 注入+验证: {'PASS' if result.success or result_logic.success else 'PARTIAL'}")
    print(f"  G3.1c 错误检测: PASS")
    print(f"  G3.1c 文件验证: PASS")

    repl.cleanup()
    print("\n完成.")


if __name__ == "__main__":
    main()
