"""
LLM 策略网络 — Claude API Tactic 生成器

将 Lean 4 Tactic State 发送给 Claude,
获取 5-10 个候选 Tactic, 按置信度排序返回。

主模型: Claude Sonnet (速度优先)
回退模型: Claude Opus (复杂状态)
"""

import json
import re
from dataclasses import dataclass
from typing import Optional

import anthropic

from .config import TacticGeneratorConfig


@dataclass
class TacticCandidate:
    """一个候选 Tactic"""
    tactic: str            # Lean 4 tactic 代码
    confidence: float      # 模型自评置信度 [0, 1]
    reasoning: str         # 简短推理说明
    source: str            # "primary" / "fallback" / "rag"


SYSTEM_PROMPT = """\
你是一个 Lean 4 形式化数学证明专家。你的任务是为给定的 Tactic State 生成候选 Tactic。

## 规则
1. 每个候选必须是合法的 Lean 4 tactic 语法
2. 优先使用简单、可靠的 tactic (exact, apply, rw, simp, linarith, omega)
3. 对于复杂 goal, 可以使用组合 tactic (如 `constructor <;> simp`)
4. 不要生成 `sorry` — 那是我们要消除的
5. 如果 goal 涉及算术, 优先尝试 `omega`, `linarith`, `norm_num`
6. 如果 goal 涉及等式重写, 优先尝试 `simp`, `ring`, `rw [...]`
7. 如果 goal 涉及逻辑结构, 优先尝试 `exact`, `apply`, `constructor`, `cases`, `intro`
8. 如果有 Mathlib RAG 检索结果, 优先尝试使用检索到的定理

## 输出格式
返回 JSON 数组, 每个元素包含:
- "tactic": Lean 4 tactic 代码 (字符串)
- "confidence": 置信度 0.0-1.0 (数字)
- "reasoning": 简短推理 (字符串)

示例:
```json
[
  {"tactic": "omega", "confidence": 0.9, "reasoning": "目标是线性算术不等式"},
  {"tactic": "simp [Nat.add_comm]", "confidence": 0.7, "reasoning": "目标涉及加法交换律"},
  {"tactic": "exact ⟨2, rfl⟩", "confidence": 0.5, "reasoning": "存在量词, 尝试提供 witness"}
]
```

只返回 JSON 数组, 不要其他文字。
"""

USER_PROMPT_TEMPLATE = """\
## Tactic State
```
{goal_text}
```

## 上下文 (sorry 周围的代码)
```lean
{context}
```

{rag_section}

请生成 {num_candidates} 个候选 Tactic, 按置信度从高到低排列。
"""

RAG_SECTION_TEMPLATE = """\
## Mathlib 相关定理 (RAG 检索结果)
以下是与当前 Goal 最相关的 Mathlib 定理, 可以尝试使用:
```
{rag_results}
```
"""


class TacticGenerator:
    """LLM 策略网络"""

    def __init__(self, config: TacticGeneratorConfig):
        self.config = config
        self.client = anthropic.Anthropic()
        self._consecutive_failures = 0

    def generate_candidates(
        self,
        goal_text: str,
        context: str,
        rag_results: Optional[list[str]] = None,
        num_candidates: Optional[int] = None,
    ) -> list[TacticCandidate]:
        """生成候选 Tactic

        Args:
            goal_text: 当前 Tactic State (所有 goals)
            context: sorry 周围的代码上下文
            rag_results: RAG 检索到的相关 Mathlib 定理 (可选)
            num_candidates: 覆盖默认候选数量

        Returns:
            按置信度降序排列的候选 Tactic 列表
        """
        n = num_candidates or self.config.num_candidates

        # 构建 RAG 部分
        rag_section = ""
        if rag_results:
            rag_section = RAG_SECTION_TEMPLATE.format(
                rag_results="\n".join(rag_results)
            )

        user_prompt = USER_PROMPT_TEMPLATE.format(
            goal_text=goal_text,
            context=context,
            rag_section=rag_section,
            num_candidates=n,
        )

        # 选择模型
        model = self._select_model()
        source = "fallback" if model == self.config.fallback_model else "primary"

        try:
            response = self.client.messages.create(
                model=model,
                max_tokens=self.config.max_tokens,
                temperature=self.config.temperature,
                system=SYSTEM_PROMPT,
                messages=[{"role": "user", "content": user_prompt}],
            )

            candidates = self._parse_response(response, source)

            if candidates:
                self._consecutive_failures = 0
            else:
                self._consecutive_failures += 1

            return candidates

        except Exception as e:
            self._consecutive_failures += 1
            # 返回一些基础的硬编码 tactic 作为兜底
            return self._fallback_tactics(goal_text)

    def _select_model(self) -> str:
        """根据连续失败次数选择模型"""
        if self._consecutive_failures >= self.config.fallback_threshold:
            return self.config.fallback_model
        return self.config.primary_model

    def _parse_response(
        self, response: anthropic.types.Message, source: str
    ) -> list[TacticCandidate]:
        """解析 LLM 响应为 TacticCandidate 列表"""
        text = response.content[0].text.strip()

        # 提取 JSON 数组 (可能被 ```json ... ``` 包裹)
        json_match = re.search(r'\[.*\]', text, re.DOTALL)
        if not json_match:
            return []

        try:
            items = json.loads(json_match.group())
        except json.JSONDecodeError:
            return []

        candidates = []
        for item in items:
            if not isinstance(item, dict):
                continue
            tactic = item.get("tactic", "").strip()
            if not tactic or tactic == "sorry":
                continue
            candidates.append(TacticCandidate(
                tactic=tactic,
                confidence=float(item.get("confidence", 0.5)),
                reasoning=item.get("reasoning", ""),
                source=source,
            ))

        # 按置信度降序排列
        candidates.sort(key=lambda c: c.confidence, reverse=True)
        return candidates

    def _fallback_tactics(self, goal_text: str) -> list[TacticCandidate]:
        """当 API 调用失败时, 返回基础的硬编码 tactic"""
        basic_tactics = [
            ("omega", 0.3, "线性算术兜底"),
            ("simp", 0.2, "化简兜底"),
            ("ring", 0.2, "环运算兜底"),
            ("norm_num", 0.2, "数值计算兜底"),
            ("linarith", 0.2, "线性算术兜底"),
            ("exact?", 0.1, "搜索精确匹配"),
            ("apply?", 0.1, "搜索可应用定理"),
            ("constructor", 0.1, "构造器兜底"),
        ]

        # 根据 goal 内容过滤
        goal_lower = goal_text.lower()
        candidates = []
        for tactic, conf, reason in basic_tactics:
            # 简单启发式: 算术 goal 优先 omega/linarith
            if any(kw in goal_lower for kw in ["≤", "≥", "<", ">", "nat", "int"]):
                if tactic in ("omega", "linarith", "norm_num"):
                    conf += 0.2
            if any(kw in goal_lower for kw in ["=", "+"  , "*", "ring"]):
                if tactic in ("ring", "simp", "norm_num"):
                    conf += 0.2

            candidates.append(TacticCandidate(
                tactic=tactic,
                confidence=min(conf, 1.0),
                reasoning=reason,
                source="hardcoded_fallback",
            ))

        candidates.sort(key=lambda c: c.confidence, reverse=True)
        return candidates[:8]

    def reset_failure_count(self):
        """重置连续失败计数"""
        self._consecutive_failures = 0
