"""
G3.2 验收测试: Mathlib RAG 索引构建与检索
"""
import sys, os, time
from pathlib import Path

sys.path.insert(0, r"C:\Users\smith\ai_math_project")
os.environ["PYTHONIOENCODING"] = "utf-8"

from src.utils.auto_prover.config import RAGConfig
from src.utils.auto_prover.mathlib_rag import MathLibRAG

def main():
    print("=" * 60)
    print("G3.2 验收测试: Mathlib RAG")
    print("=" * 60)

    config = RAGConfig(
        index_path=Path(r"C:\Users\smith\ai_math_project\data\mathlib_index"),
        mathlib_path=Path(r"C:\Users\smith\ai_math_project\src\lean4\.lake\packages\mathlib"),
        top_k=10,
        embedding_model="all-MiniLM-L6-v2",
        batch_size=500,
    )

    rag = MathLibRAG(config)

    # --- G3.2a: 索引构建 ---
    print("\n[G3.2a] 构建 Mathlib 索引...")
    print(f"  Mathlib 路径: {config.mathlib_path}")
    assert config.mathlib_path.exists(), f"Mathlib 路径不存在: {config.mathlib_path}"

    start = time.time()
    count = rag.build_index()
    elapsed = time.time() - start

    print(f"  索引定理数: {count}")
    print(f"  构建耗时: {elapsed:.1f}s")
    print(f"  AC: count >= 50000? {'PASS' if count >= 50000 else 'PARTIAL (' + str(count) + ')'}")

    # --- G3.2b: 检索测试 ---
    print("\n[G3.2b] 检索测试...")
    queries = [
        "Nat.Prime p",
        "∀ x : ℝ, 0 < x → x * x > 0",
        "Finset.card_dvd_card_of_dvd",
        "Group.order_eq_card_pow_div",
        "MeasureTheory.integral",
    ]

    for query in queries:
        start = time.time()
        results = rag.search(query, top_k=10)
        elapsed_ms = (time.time() - start) * 1000
        print(f"\n  Query: {query[:60]}")
        print(f"  延迟: {elapsed_ms:.0f}ms (AC: < 2000ms? {'PASS' if elapsed_ms < 2000 else 'FAIL'})")
        print(f"  Top-3 结果:")
        for entry, dist in results[:3]:
            print(f"    [{dist:.4f}] {entry.name}: {entry.signature[:80]}")

    # --- 汇总 ---
    print("\n" + "=" * 60)
    print("G3.2 验收测试汇总")
    print("=" * 60)
    print(f"  G3.2a 索引构建: {'PASS' if count >= 50000 else 'PARTIAL'} ({count} 定理)")
    print(f"  G3.2b 检索测试: 已执行 {len(queries)} 个查询")
    print(f"  G3.2c RAG 增强命中率: 待端到端测试")

    print("\n完成.")


if __name__ == "__main__":
    main()
