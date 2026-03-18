"""
auto_prover 配置模块

所有可调参数集中在此文件, 便于实验调优。
"""

from dataclasses import dataclass, field
from pathlib import Path
from typing import Optional


@dataclass
class LeanREPLConfig:
    """Lean 4 REPL 通信配置"""
    # Lean 项目根目录 (包含 lakefile.toml / lakefile.lean)
    project_root: Path = Path(r"C:\Users\smith\ai_math_project\src\lean4")
    # 单次 Lean 命令超时 (秒)
    command_timeout: float = 30.0
    # REPL 启动超时 (秒)
    startup_timeout: float = 120.0
    # lake env 可执行文件路径 (None = 自动检测)
    lake_executable: Optional[str] = None


@dataclass
class TacticGeneratorConfig:
    """LLM 策略网络配置"""
    # 主模型 (速度优先)
    primary_model: str = "claude-sonnet-4-6"
    # 回退模型 (复杂状态)
    fallback_model: str = "claude-opus-4-6"
    # 每次生成的候选 Tactic 数量
    num_candidates: int = 8
    # 温度 (多样性)
    temperature: float = 0.7
    # 最大输出 tokens
    max_tokens: int = 2048
    # 使用回退模型的条件: 主模型连续失败次数
    fallback_threshold: int = 3
    # API 调用超时 (秒)
    api_timeout: float = 60.0


@dataclass
class MCTSConfig:
    """MCTS 搜索引擎配置"""
    # 最大搜索迭代次数
    max_iterations: int = 100
    # 最大搜索深度 (Tactic 序列长度)
    max_depth: int = 10
    # 搜索宽度 (每层展开的最大节点数)
    max_width: int = 8
    # UCB1 探索常数 (c in UCB1 = Q/N + c * sqrt(ln(N_parent)/N))
    exploration_constant: float = 1.414
    # 成功奖励
    reward_success: float = 1.0
    # 部分成功奖励 (减少了目标数)
    reward_partial: float = 0.5
    # 失败奖励
    reward_failure: float = 0.0
    # 发现错误 (Lean 报错) 的惩罚
    reward_error: float = -0.1
    # 单次搜索总超时 (秒)
    total_timeout: float = 300.0


@dataclass
class RAGConfig:
    """Mathlib RAG 检索配置"""
    # FAISS 索引存储路径
    index_path: Path = Path(r"C:\Users\smith\ai_math_project\data\mathlib_index")
    # Mathlib 源码路径 (lake 下载后)
    mathlib_path: Optional[Path] = None  # 自动检测: project_root/.lake/packages/mathlib/
    # 检索返回的 Top-K 数量
    top_k: int = 10
    # Embedding 维度
    embedding_dim: int = 384
    # 最小定理签名长度 (过短的跳过)
    min_signature_length: int = 20
    # 索引构建: 批量大小
    batch_size: int = 1000
    # Embedding 模型 (用于将 Goal/定理转为向量)
    # 使用 sentence-transformers 本地模型, 避免 API 依赖
    embedding_model: str = "all-MiniLM-L6-v2"


@dataclass
class AutoProverConfig:
    """auto_prover 主配置"""
    lean: LeanREPLConfig = field(default_factory=LeanREPLConfig)
    tactic: TacticGeneratorConfig = field(default_factory=TacticGeneratorConfig)
    mcts: MCTSConfig = field(default_factory=MCTSConfig)
    rag: RAGConfig = field(default_factory=RAGConfig)

    # 日志级别
    log_level: str = "INFO"
    # 是否启用 RAG 增强
    enable_rag: bool = True
    # 结果输出目录
    output_dir: Path = Path(r"C:\Users\smith\ai_math_project\results\auto_prover")

    def __post_init__(self):
        """自动检测路径"""
        if self.rag.mathlib_path is None:
            candidate = self.lean.project_root / ".lake" / "packages" / "mathlib"
            if candidate.exists():
                self.rag.mathlib_path = candidate
