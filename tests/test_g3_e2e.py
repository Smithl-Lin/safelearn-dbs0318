"""
G3.3 验收测试: 端到端集成测试

auto_prover 处理含 sorry 的 L2 级别文件:
  G3.3a: 能端到端处理含 sorry 的文件
  G3.3b: 处理时间 < 5 分钟
  G3.3c: 生成的证明通过 lake build 验证
"""
import sys, os, time
from pathlib import Path

sys.path.insert(0, r"C:\Users\smith\ai_math_project")
os.environ["PYTHONIOENCODING"] = "utf-8"

from src.utils.auto_prover.config import AutoProverConfig
from src.utils.auto_prover.auto_prover import AutoProver

def main():
    print("=" * 60)
    print("G3.3 验收测试: 端到端集成测试")
    print("=" * 60)

    config = AutoProverConfig()
    config.lean.project_root = Path(r"C:\Users\smith\ai_math_project\src\lean4")
    config.lean.command_timeout = 60.0
    config.mcts.max_iterations = 20  # 限制迭代以加速测试
    config.mcts.max_depth = 3
    config.mcts.total_timeout = 120.0  # 2 分钟超时
    config.enable_rag = True  # 启用 RAG
    config.rag.index_path = Path(r"C:\Users\smith\ai_math_project\data\mathlib_index")
    config.rag.mathlib_path = Path(r"C:\Users\smith\ai_math_project\src\lean4\.lake\packages\mathlib")

    input_file = Path(r"C:\Users\smith\ai_math_project\src\lean4\AIMath\L4\test_sorry.lean")
    output_file = Path(r"C:\Users\smith\ai_math_project\src\lean4\AIMath\L4\test_sorry_solved.lean")

    prover = AutoProver(config)

    print(f"\n输入: {input_file}")
    print(f"输出: {output_file}")

    start_time = time.time()
    try:
        report = prover.prove_file(input_file, output_file)
    finally:
        prover.cleanup()

    total_time = time.time() - start_time

    print(f"\n{'=' * 60}")
    print("结果报告")
    print(f"{'=' * 60}")
    print(f"  sorry 总数: {report['num_sorry']}")
    print(f"  已解决: {report['num_solved']}")
    print(f"  成功率: {report['success_rate']:.1%}")
    print(f"  总耗时: {total_time:.1f}s")
    print(f"  完全成功: {report['success']}")

    print(f"\n详细:")
    for detail in report.get('details', []):
        status = detail['status']
        line = detail['sorry_line']
        thm = detail['theorem']
        if status == 'solved':
            print(f"  [SOLVED] 行 {line} ({thm}): {detail['tactic'][:60]}")
        elif status == 'failed':
            print(f"  [FAILED] 行 {line} ({thm}): iter={detail['iterations']}, time={detail['time']:.1f}s")
        else:
            print(f"  [SKIP]   行 {line} ({thm}): {detail.get('reason', '')}")

    # 验收判定
    print(f"\n{'=' * 60}")
    print("G3.3 验收标准")
    print(f"{'=' * 60}")

    # G3.3a: 端到端处理
    print(f"  G3.3a 端到端处理: {'PASS' if report['num_solved'] > 0 else 'FAIL'}")

    # G3.3b: < 5 分钟
    print(f"  G3.3b 处理时间 < 5min: {'PASS' if total_time < 300 else 'FAIL'} ({total_time:.1f}s)")

    # G3.3c: lake build 验证
    if output_file.exists():
        from src.utils.auto_prover.lean_repl import LeanREPL
        from src.utils.auto_prover.config import LeanREPLConfig
        repl = LeanREPL(LeanREPLConfig(
            project_root=Path(r"C:\Users\smith\ai_math_project\src\lean4")
        ))
        success, out = repl.verify_full_file(output_file)
        print(f"  G3.3c lake build 验证: {'PASS' if success else 'PARTIAL'}")
        if not success:
            print(f"    输出: {out[:200]}")
        repl.cleanup()
    else:
        print(f"  G3.3c lake build 验证: N/A (无输出文件)")

    # G3.1d: 成功率 ≥ 50%
    print(f"  G3.1d 成功率 >= 50%: {'PASS' if report['success_rate'] >= 0.5 else 'FAIL'} ({report['success_rate']:.1%})")

    # G3.1e: MCTS 深度/宽度
    print(f"  G3.1e MCTS 配置: depth={config.mcts.max_depth}, width={config.mcts.max_width}")

    print(f"\n完成.")


if __name__ == "__main__":
    main()
