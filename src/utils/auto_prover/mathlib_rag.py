"""
Mathlib RAG 检索增强

从 Mathlib 源码中提取 theorem/lemma 签名,
构建 FAISS 向量索引, 支持基于 Goal 的语义检索。

索引构建: 一次性扫描 .lake/packages/mathlib/ 的 .lean 文件
检索: Goal → embedding → Top-K 最相似定理签名
"""

import json
import logging
import os
import re
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

from .config import RAGConfig

logger = logging.getLogger(__name__)


@dataclass
class TheoremEntry:
    """Mathlib 中的一个定理/引理条目"""
    name: str           # 完全限定名 (如 Nat.Prime.eq_one_or_self_of_dvd)
    signature: str      # 类型签名
    docstring: str      # 文档字符串
    file_path: str      # 源文件路径 (相对于 mathlib root)
    module: str          # 模块名
    kind: str            # theorem / lemma / def


class MathLibRAG:
    """Mathlib 向量检索引擎"""

    def __init__(self, config: RAGConfig):
        self.config = config
        self.index = None         # FAISS 索引
        self.entries: list[TheoremEntry] = []  # 定理条目列表
        self.model = None         # sentence-transformers 模型
        self._index_loaded = False

    def build_index(self, mathlib_path: Optional[Path] = None) -> int:
        """构建 Mathlib 索引

        扫描所有 .lean 文件, 提取 theorem/lemma 签名,
        生成 embedding, 构建 FAISS 索引。

        Args:
            mathlib_path: Mathlib 源码路径 (默认使用 config)

        Returns:
            索引中的定理数量
        """
        mathlib_root = mathlib_path or self.config.mathlib_path
        if mathlib_root is None or not mathlib_root.exists():
            raise FileNotFoundError(
                f"Mathlib 源码路径不存在: {mathlib_root}\n"
                "请先运行 `lake build` 下载 Mathlib 依赖。"
            )

        logger.info(f"开始扫描 Mathlib 源码: {mathlib_root}")
        start_time = time.time()

        # 1. 扫描 .lean 文件, 提取定理签名
        self.entries = self._scan_lean_files(mathlib_root)
        logger.info(f"提取了 {len(self.entries)} 个定理/引理签名")

        if not self.entries:
            logger.warning("未找到任何定理签名!")
            return 0

        # 2. 生成 embedding
        embeddings = self._generate_embeddings(self.entries)

        # 3. 构建 FAISS 索引
        self._build_faiss_index(embeddings)

        # 4. 保存索引和元数据
        self._save_index()

        elapsed = time.time() - start_time
        logger.info(
            f"索引构建完成: {len(self.entries)} 条目, "
            f"耗时 {elapsed:.1f}s"
        )
        self._index_loaded = True
        return len(self.entries)

    def load_index(self) -> bool:
        """加载已保存的索引

        Returns:
            是否加载成功
        """
        index_dir = self.config.index_path
        faiss_path = index_dir / "mathlib.faiss"
        meta_path = index_dir / "mathlib_meta.json"

        if not faiss_path.exists() or not meta_path.exists():
            logger.info("索引文件不存在, 需要重新构建")
            return False

        try:
            import faiss
            self.index = faiss.read_index(str(faiss_path))

            with open(meta_path, "r", encoding="utf-8") as f:
                meta = json.load(f)
            self.entries = [TheoremEntry(**e) for e in meta["entries"]]

            self._ensure_model()
            self._index_loaded = True
            logger.info(f"索引加载成功: {len(self.entries)} 条目")
            return True
        except Exception as e:
            logger.error(f"索引加载失败: {e}")
            return False

    def search(self, query: str, top_k: Optional[int] = None) -> list[tuple[TheoremEntry, float]]:
        """检索最相关的定理

        Args:
            query: 搜索查询 (通常是 Lean goal 文本)
            top_k: 返回数量 (默认使用 config)

        Returns:
            [(TheoremEntry, distance)] 列表, 按相关性降序
        """
        if not self._index_loaded:
            if not self.load_index():
                logger.warning("索引未加载, 无法检索")
                return []

        k = top_k or self.config.top_k
        self._ensure_model()

        # 将 query 转为 embedding
        query_vec = self.model.encode([query])

        # FAISS 检索
        import numpy as np
        query_vec = np.array(query_vec, dtype=np.float32)
        distances, indices = self.index.search(query_vec, k)

        results = []
        for i, (dist, idx) in enumerate(zip(distances[0], indices[0])):
            if idx < 0 or idx >= len(self.entries):
                continue
            results.append((self.entries[idx], float(dist)))

        return results

    def format_results(self, results: list[tuple[TheoremEntry, float]]) -> list[str]:
        """将检索结果格式化为字符串列表 (用于注入 LLM prompt)"""
        formatted = []
        for entry, dist in results:
            text = f"-- {entry.module}.{entry.name}\n"
            if entry.docstring:
                text += f"-- {entry.docstring[:200]}\n"
            text += f"{entry.kind} {entry.name} : {entry.signature}"
            formatted.append(text)
        return formatted

    # ── 内部方法 ──

    def _scan_lean_files(self, mathlib_root: Path) -> list[TheoremEntry]:
        """扫描 Mathlib .lean 文件, 提取 theorem/lemma/def 签名"""
        entries = []
        lean_files = list(mathlib_root.rglob("*.lean"))
        logger.info(f"找到 {len(lean_files)} 个 .lean 文件")

        for file_path in lean_files:
            try:
                content = file_path.read_text(encoding="utf-8", errors="ignore")
                file_entries = self._extract_theorems(content, file_path, mathlib_root)
                entries.extend(file_entries)
            except Exception as e:
                # 跳过无法读取的文件
                continue

        return entries

    def _extract_theorems(
        self, content: str, file_path: Path, mathlib_root: Path
    ) -> list[TheoremEntry]:
        """从单个 .lean 文件中提取定理签名"""
        entries = []
        rel_path = str(file_path.relative_to(mathlib_root))
        # 从文件路径推断模块名
        module = rel_path.replace("\\", "/").replace("/", ".").removesuffix(".lean")

        # 匹配 theorem/lemma/def 声明
        # 模式: (docstring?) (protected/private?) (theorem|lemma|def) name ... : type := ...
        pattern = re.compile(
            r'(?:/--\s*(.*?)\s*-/\s*)?'  # 可选 docstring
            r'(?:protected\s+|private\s+|noncomputable\s+|@\[.*?\]\s+)*'
            r'(theorem|lemma)\s+'         # 关键字
            r'(\S+)\s*'                   # 名称
            r'([^:]*?)\s*:\s*'            # 参数
            r'(.*?)(?:\s*:=|\s*where|\s*\|)',  # 类型签名 (到 := 或 where 为止)
            re.DOTALL
        )

        for match in pattern.finditer(content):
            docstring = (match.group(1) or "").strip()
            kind = match.group(2)
            name = match.group(3).strip()
            params = match.group(4).strip()
            sig_body = match.group(5).strip()

            # 构建完整签名
            signature = f"{params} : {sig_body}" if params else sig_body

            # 过滤过短的签名
            if len(signature) < self.config.min_signature_length:
                continue

            # 截断过长的签名
            if len(signature) > 500:
                signature = signature[:500] + "..."

            entries.append(TheoremEntry(
                name=name,
                signature=signature,
                docstring=docstring[:300] if docstring else "",
                file_path=rel_path,
                module=module,
                kind=kind,
            ))

        return entries

    def _ensure_model(self):
        """确保 embedding 模型已加载"""
        if self.model is None:
            try:
                from sentence_transformers import SentenceTransformer
                self.model = SentenceTransformer(self.config.embedding_model)
                logger.info(f"Embedding 模型加载: {self.config.embedding_model}")
            except ImportError:
                raise ImportError(
                    "需要安装 sentence-transformers:\n"
                    "pip install sentence-transformers"
                )

    def _generate_embeddings(self, entries: list[TheoremEntry]):
        """为所有定理生成 embedding 向量"""
        import numpy as np
        self._ensure_model()

        # 构建文本: name + docstring + signature
        texts = []
        for e in entries:
            text = f"{e.name} {e.docstring} {e.signature}"
            texts.append(text)

        logger.info(f"生成 {len(texts)} 个 embedding...")

        # 批量编码
        embeddings = self.model.encode(
            texts,
            batch_size=self.config.batch_size,
            show_progress_bar=True,
        )

        return np.array(embeddings, dtype=np.float32)

    def _build_faiss_index(self, embeddings):
        """构建 FAISS 索引"""
        import faiss
        import numpy as np

        dim = embeddings.shape[1]
        logger.info(f"构建 FAISS 索引: {embeddings.shape[0]} 向量, 维度={dim}")

        # 使用 IndexFlatIP (内积, 因为 sentence-transformers 默认归一化)
        # 对于大数据集可以换成 IndexIVFFlat
        if len(embeddings) > 100000:
            # 大索引: 使用 IVF
            nlist = min(int(math.sqrt(len(embeddings))), 4096)
            quantizer = faiss.IndexFlatIP(dim)
            self.index = faiss.IndexIVFFlat(quantizer, dim, nlist)
            self.index.train(embeddings)
            self.index.add(embeddings)
            self.index.nprobe = min(nlist // 4, 64)
        else:
            # 小索引: 暴力搜索
            self.index = faiss.IndexFlatIP(dim)
            # 归一化
            faiss.normalize_L2(embeddings)
            self.index.add(embeddings)

    def _save_index(self):
        """保存索引和元数据到磁盘"""
        import faiss

        index_dir = self.config.index_path
        index_dir.mkdir(parents=True, exist_ok=True)

        # 保存 FAISS 索引
        faiss_path = index_dir / "mathlib.faiss"
        faiss.write_index(self.index, str(faiss_path))

        # 保存元数据
        meta_path = index_dir / "mathlib_meta.json"
        meta = {
            "num_entries": len(self.entries),
            "embedding_model": self.config.embedding_model,
            "entries": [
                {
                    "name": e.name,
                    "signature": e.signature,
                    "docstring": e.docstring,
                    "file_path": e.file_path,
                    "module": e.module,
                    "kind": e.kind,
                }
                for e in self.entries
            ],
        }
        with open(meta_path, "w", encoding="utf-8") as f:
            json.dump(meta, f, ensure_ascii=False, indent=2)

        logger.info(f"索引已保存: {faiss_path}")


# 添加缺失的 import
import math
