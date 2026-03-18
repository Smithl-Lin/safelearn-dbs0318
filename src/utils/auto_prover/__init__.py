"""
auto_prover — MCTS 证明搜索引擎

G3 Gate 工程准入产物: 接收含 sorry 的 Lean 4 文件,
通过 MCTS + LLM 策略网络自动搜索 Tactic 填充。

架构:
  lean_repl.py        — Lean 4 REPL 进程管理
  tactic_generator.py — LLM 策略网络 (Claude API)
  mcts_engine.py      — MCTS 搜索核心
  mathlib_rag.py      — Mathlib 向量检索 (FAISS)
  config.py           — 参数配置
  auto_prover.py      — 主入口
"""
