# AI数学证明项目 — 学术发表战略 (Publication Strategy)

> 版本: 2.0 | 日期: 2026-03-11 | 框架: LAW 2
> v2.0变更: 新增P8-P10(Track B神经数学)、Gap6-7、Tier 4神经科学venue

---

## 1. 研究差距分析 (Research Gaps)

基于 `AI_Math_Proof_Tools_Report_2026.md` 30篇文献综述，识别以下7个核心差距（v2.0新增Gap6-7）：

### Gap 1: 工具集成碎片化
- **现状**: LeanCopilot、ReProver、DeepSeek-Prover-V2等工具各自独立，缺乏统一编排框架
- **我们的优势**: MCP标准化工具集群 + CC顶层编排 = 首个端到端AI数学证明管道
- **对应论文**: P1 (Tool Paper)

### Gap 2: 缺乏跨难度基准
- **现状**: miniF2F、ProofNet等基准集中于单一难度层级；无从"1+1=2"到研究级问题的完整阶梯
- **我们的优势**: L1-L5阶梯覆盖本科→研究前沿，12个任务构成自然基准
- **对应论文**: P2 (Benchmark Paper)

### Gap 3: 人-AI协作方法论缺失
- **现状**: 多数工作关注全自动证明；CC+Lean的交互式协作模式未被系统研究
- **我们的优势**: LAW 2框架定义了REVIEWER-WORKER角色，CC编排过程可观测
- **对应论文**: P3 (Method Paper)

### Gap 4: 高级数学形式化空白
- **现状**: 模形式、自守形式、Ramanujan猜想相关的Lean形式化极少
- **我们的优势**: L4-L5任务直接填补此空白
- **对应论文**: P4 (Discovery), P5 (Scaling), P7 (Conjecture)

### Gap 5: 工具演化与扩展性
- **现状**: 缺乏工具链随数学复杂度增长而演化的系统性研究
- **我们的优势**: 三层架构+Gate条件记录了工具引入时机与效果
- **对应论文**: P6 (Integration Paper)

---

## 2. 论文规划 (P1-P7)

### 2.1 论文概览矩阵

| 论文 | 类型 | Level依赖 | 核心贡献 | 目标Venue | 预计提交 |
|------|------|-----------|----------|-----------|----------|
| P1 | Tool | L2 | MCP工具集群架构 + CC编排 | ITP 2027 / CPP 2027 | 2027 Q1 |
| P2 | Benchmark | L2 | AI-MathProof-Bench: 12任务阶梯基准 | MATH-AI Workshop (ICML) | 2026 Q4 |
| P3 | Method | L2-L3 | 人-AI协作证明方法论 | ICLR 2027 | 2027 Q1 |
| P4 | Discovery | L3-L4 | 模形式/高级代数Lean形式化 | ITP 2027 | 2027 Q3 |
| P5 | Scaling | L4 | 工具效果随难度的扩展性分析 | ICML 2027 | 2027 Q3 |
| P6 | Integration | L4 | 端到端管道：工具协同实证研究 | NeurIPS 2027 | 2027 Q4 |
| P7 | Conjecture | L5 | Ramanujan猜想形式化与部分结果 | 数学期刊 | 2028+ |

### 2.2 论文类型-Level矩阵

```
             L1    L2    L3    L4    L5
Tool         ───   P1    ───   ───   ───
Benchmark    P2◐   P2●   ───   ───   ───
Method       ───   P3◐   P3●   ───   ───
Discovery    ───   ───   P4◐   P4●   ───
Scaling      ───   ───   ───   P5●   ───
Integration  ───   ───   ───   P6●   ───
Conjecture   ───   ───   ───   ───   P7●

◐ = 数据开始收集  ● = 论文可提交
```

---

## 3. 各论文详细规划

### P1: Tool Paper — "MCP-MathProver: A Modular Tool Orchestration Framework for AI-Assisted Mathematical Proof"

**核心贡献**:
1. 基于MCP标准的三层工具架构（核心/扩展/实验）
2. CC作为顶层编排器的设计模式
3. 工具注册、健康检查、降级机制的工程实践
4. L1-L2任务上的工具集成效果实证

**实验设计**:
- 对比实验: CC-only vs CC+lean-lsp-mcp vs CC+全扩展层
- 指标: 证明完成率、步数、时间、工具调用次数
- 消融研究: 移除各扩展层工具的影响

**目标Venue**:
- Tier 1: ITP (Interactive Theorem Proving) 2027, CPP (Certified Programs and Proofs) 2027
- Tier 2: MATH-AI Workshop @ NeurIPS 2026 (shortened version)

**写作时间线**:
- 2026 Q3: 收集L2实验数据
- 2026 Q4: 初稿
- 2027 Q1: 提交

---

### P2: Benchmark Paper — "AI-MathProof-Bench: A Graduated Benchmark for AI Mathematical Reasoning in Lean 4"

**核心贡献**:
1. 12个任务的阶梯基准，覆盖L1(初等)到L5(前沿)
2. 每个任务的难度标注、所需能力、工具需求
3. 多个AI系统的基线结果（CC, DeepSeek-Prover, GPT-4等）
4. 与miniF2F/ProofNet的对比分析

**实验设计**:
- 基线系统: CC (Opus), DeepSeek-Prover-V2, GPT-4+Lean, Codex+Lean
- 评估指标: 完成率、证明长度、策略多样性、人工辅助量
- L1-L2任务足够产出首篇论文（L3+后续更新）

**目标Venue**:
- Tier 1: MATH-AI Workshop @ ICML 2026 (短文/preprint)
- Tier 2: Datasets and Benchmarks Track @ NeurIPS 2026
- 首选Preprint: arXiv cs.AI + cs.LO

**写作时间线**:
- 2026 Q2: L1完成，开始基线实验
- 2026 Q3: L2完成，主实验数据
- 2026 Q4: 投稿（或先发preprint）

**为何首发**: 门槛最低——L2完成即可产出；Benchmark论文引用潜力大；为后续论文建立引用锚点

---

### P3: Method Paper — "Human-AI Collaborative Theorem Proving: A Structured Approach with Claude Code"

**核心贡献**:
1. LAW 2框架在数学证明中的应用方法论
2. REVIEWER-WORKER角色分配对证明质量的影响
3. CC交互模式分类学（直接生成/引导/验证/搜索）
4. 协作效率的量化分析

**实验设计**:
- 协作模式: 全自动 vs 人引导AI vs AI引导人 vs 协作
- 定性分析: 10+个证明session的交互模式编码
- 定量指标: 证明效率、正确性、创造性

**目标Venue**:
- Tier 1: ICLR 2027 (AI + HCI交叉)
- Tier 2: CHI 2027 (如果更偏HCI方向)
- Tier 3: ACL 2027 Findings (如果更偏NLP方向)

**写作时间线**:
- 2026 Q3-Q4: L2-L3交互数据收集
- 2027 Q1: 投稿

---

### P4: Discovery Paper — "Formalizing Modular Forms in Lean 4: AI-Assisted Construction of Advanced Mathematical Structures"

**核心贡献**:
1. 模形式空间的Lean 4形式化（若Mathlib尚无完整支持）
2. AI辅助形式化过程的方法论记录
3. 新发现的引理/简化路径（如有）
4. 对Mathlib的贡献（PR）

**目标Venue**:
- Tier 1: ITP 2027 / Journal of Formalized Reasoning
- Tier 2: Experimental Mathematics (如有新发现)

**写作时间线**:
- 2027 Q1-Q2: L4-01完成
- 2027 Q3: 投稿

---

### P5: Scaling Paper — "How Tools Scale with Mathematical Complexity: An Empirical Study of AI Proof Assistants"

**核心贡献**:
1. 工具效果随数学难度(L1→L4)的系统性变化
2. 工具组合的最优策略（哪些组合在哪个难度上最有效）
3. "工具天花板"现象的量化分析
4. 对未来工具开发的建议

**实验设计**:
- 纵向分析: 同一工具链在L1-L4上的表现变化
- 横向分析: 不同工具组合在同一Level上的对比
- 关键指标: 工具贡献率、自动化程度、人工干预频率

**目标Venue**:
- Tier 1: ICML 2027
- Tier 2: AAAI 2028

**写作时间线**:
- 2027 Q2: L4数据收集完成
- 2027 Q3: 投稿

---

### P6: Integration Paper — "End-to-End AI Mathematical Proving: From Peano Axioms to Automorphic Forms"

**核心贡献**:
1. 完整管道(L1-L4)的端到端实证报告
2. Gate条件的有效性评估
3. 失败案例分析与经验教训
4. 对AI数学证明未来方向的展望

**目标Venue**:
- Tier 1: NeurIPS 2027 (系统性实证论文)
- Tier 2: Nature Machine Intelligence (如果结果足够突出)

**写作时间线**:
- 2027 Q3-Q4: L4完成
- 2027 Q4: 投稿

---

### P7: Conjecture Paper — "Towards Formalizing the Ramanujan Conjecture: Infrastructure, Partial Results, and AI-Assisted Exploration"

**核心贡献**:
1. Ramanujan猜想的完整Lean 4形式化陈述
2. 部分结果（Deligne定理特殊情形等）的形式化
3. AI辅助猜想验证的方法论
4. 前沿数学形式化的挑战与开放问题

**目标Venue**:
- Tier 1: Annals of Mathematics (如有突破性结果)
- Tier 2: Journal of Number Theory / Experimental Mathematics
- Tier 3: ITP/CPP (如果更偏形式化方法)

**写作时间线**:
- 2028+: 取决于L5进展

**现实预期**: 即使无法证明猜想，形式化陈述+基础设施+AI方法论分析 = 独立的有价值贡献

---

## 3b. Track B 论文规划 (P8-P10) ⚠️ `[v2.0 NEW]`

### Gap 6: 神经动力学模型缺乏形式化验证
- **现状**: Hodgkin-Huxley/FitzHugh-Nagumo等神经元模型广泛使用，但其稳定性/安全性从未经过形式化验证
- **我们的优势**: Lean 4 + Mathlib ODE库 + 临床DBS专业知识
- **对应论文**: P8, P9

### Gap 7: AI辅助跨学科（数学↔神经科学）方法论空白
- **现状**: AI形式化验证和计算神经科学是两个不交叉的社区
- **我们的优势**: 同时具备形式化验证工具链和神经外科临床视角
- **对应论文**: P10

---

### P8: NeuroFormal Paper — "Formally Verified Neural Dynamics: Lean 4 Proofs of ODE Stability in FitzHugh-Nagumo Models"

**核心贡献**:
1. FitzHugh-Nagumo模型平衡点稳定性的首个Lean 4形式化证明
2. Picard-Lindelöf定理和Lyapunov稳定性判据的Lean形式化
3. 参数空间中稳定/不稳定区域的形式化刻画
4. 从形式化证明到论文叙事的自动转换方法 (formal2informal)

**实验设计**:
- 对比: 手动纸笔证明 vs Lean形式化 vs AI辅助形式化
- 参数扫描: 不同(ε, a, b, I_ext)下的稳定性分类
- 验证: Lean证明结果与数值仿真的一致性

**目标Venue**:
- Tier 1: **Journal of Mathematical Biology** (数学生物学顶刊)
- Tier 2: **PLOS Computational Biology** (计算生物学)
- Tier 3: ITP/CPP (形式化方法视角)
- Backup: **Frontiers in Computational Neuroscience**

**写作时间线**:
- 2026 Q4: NM2完成，收集数据
- 2027 Q1: 投稿

**为何优先级高**: 空白领域，首篇"形式化验证+神经动力学"论文将获得高度关注

---

### P9: DBS Verification Paper — "Formal Safety Verification of Deep Brain Stimulation Parameters: A Lean 4 Framework"

**核心贡献**:
1. DBS刺激参数安全边界的形式化验证框架
2. 电荷密度约束、组织阻抗模型的Lean编码
3. 治疗窗口存在性定理的形式化证明
4. 从数学验证到临床参数推荐的桥梁

**临床意义**:
- 当前DBS programming主要靠经验+试错
- 形式化验证可提供参数选择的**数学保证**
- 潜在FDA/CE申报支撑材料

**目标Venue**:
- Tier 1: **NeuroImage** / **Brain Stimulation** (神经科学顶刊)
- Tier 2: **Journal of Neural Engineering**
- Tier 3: **Stereotactic and Functional Neurosurgery**
- Dream: **Nature Biomedical Engineering** (如果结果足够突破性)

**写作时间线**:
- 2027 Q1-Q2: NM3完成
- 2027 Q2: 投稿

---

### P10: Integration Paper — "From Peano to Parkinson's: AI-Assisted Formal Verification Across Mathematics and Neuroscience"

**核心贡献**:
1. 双轨制项目的完整方法论报告
2. Track A(纯数学) vs Track B(神经数学)的工具效果对比
3. formal2informal转换的系统性评估
4. AI在跨学科形式化验证中的角色分析
5. 开放问题: 形式化验证能否成为计算神经科学的标准实践？

**目标Venue**:
- Tier 1: **Nature Machine Intelligence** (跨学科AI)
- Tier 2: **Patterns** (Cell子刊, 数据科学)
- Tier 3: **Frontiers in AI** (开放获取)

**写作时间线**:
- 2027 Q3-Q4: 双轨数据汇总
- 2027 Q4: 投稿

---

### 论文概览矩阵 (v2.0, P1-P10)

| 论文 | 类型 | 轨道 | Level依赖 | 目标Venue | 预计提交 |
|------|------|------|-----------|-----------|----------|
| P1 | Tool | A | L2 | ITP/CPP | 2027 Q1 |
| P2 | Benchmark | A | L2 | MATH-AI/ICML | 2026 Q4 |
| P3 | Method | A | L2-L3 | ICLR | 2027 Q1 |
| P4 | Discovery | A | L3-L4 | ITP | 2027 Q3 |
| P5 | Scaling | A | L4 | ICML | 2027 Q3 |
| P6 | Integration | A | L4 | NeurIPS | 2027 Q4 |
| P7 | Conjecture | A | L5 | 数学期刊 | 2028+ |
| **P8** | **NeuroFormal** | **B** | **NM2** | **J Math Biol** | **2027 Q1** |
| **P9** | **DBS Verify** | **B** | **NM3** | **Brain Stim** | **2027 Q2** |
| **P10** | **Cross-disc** | **A+B** | **NM3+L3** | **Nat Mach Intel** | **2027 Q4** |

---

## 4. 目标Venue详细列表

### Tier 1: 专业会议 (核心目标)

| Venue | 全称 | 方向 | 截稿月 | 适合论文 |
|-------|------|------|--------|----------|
| ITP | Interactive Theorem Proving | 形式化验证 | ~3月 | P1, P4 |
| CPP | Certified Programs and Proofs | 形式化验证 | ~10月 | P1, P4 |
| MATH-AI | Mathematics and AI Workshop | AI+数学 | 随主会 | P2 (短文) |

### Tier 2: 顶级AI会议

| Venue | 方向 | 截稿月 | 适合论文 |
|-------|------|--------|----------|
| ICML | 机器学习 | ~1月 | P2, P5 |
| ICLR | 表示学习 | ~9月 | P3 |
| NeurIPS | AI综合 | ~5月 | P2, P6 |
| AAAI | AI综合 | ~8月 | P5 (备选) |

### Tier 3: 数学期刊

| Venue | 方向 | 适合论文 |
|-------|------|----------|
| Annals of Mathematics | 纯数学 | P7 (突破性结果) |
| Journal of Number Theory | 数论 | P7 |
| Experimental Mathematics | 计算数学 | P4, P7 |
| Journal of Formalized Reasoning | 形式化 | P4 |

### Tier 4: 神经科学/生物医学 ⚠️ `[v2.0 NEW]`

| Venue | 方向 | IF | 适合论文 |
|-------|------|:--:|----------|
| Nature Biomedical Engineering | 生物医学工程 | ~28 | P9 (dream) |
| Nature Machine Intelligence | AI跨学科 | ~25 | P10 |
| Brain Stimulation | 神经调控 | ~8 | P9 |
| NeuroImage | 神经影像/计算 | ~6 | P9 |
| Journal of Neural Engineering | 神经工程 | ~4 | P9 (备选) |
| Journal of Mathematical Biology | 数学生物学 | ~3 | P8 |
| PLOS Computational Biology | 计算生物学 | ~4 | P8 (备选) |
| Frontiers in Computational Neuroscience | 计算神经科学 | ~3 | P8 (开放获取备选) |

---

## 5. 季度时间线 (v2.0 双轨)

```
2026 Q2 (4-6月)
├── L1完成 ✅ → P2数据收集
├── L2 (含L2-01b禁自动化, L2-03归纳变体)
├── P2 arXiv preprint v1 (L1基线)
└── 工具链搭建 → P1素材

2026 Q3 (7-9月)
├── L2完成 → G_branch
├── ★ NM1 测度论/概率论         [Track B启动]
├── L3-01 FTA开始               [Track A并行]
├── formal2informal-mcp开发
└── P2主实验数据完成

2026 Q4 (10-12月)
├── ★ NM2 ODE/FHN模型          [Track B核心]
├── L3完成
├── P2正式版投稿
├── P3初稿 (含禁自动化对比)
└── ★ P8初稿 (ODE形式化)       [Track B首篇]

2027 Q1 (1-3月)
├── ★ NM3 DBS刺激响应开始      [Track B临床连接]
├── P1投稿 → ITP
├── P3投稿 → ICLR
├── ★ P8投稿 → J Math Biol     [Track B首投]
└── L4开始 (Track A)

2027 Q2 (4-6月)
├── ★ NM3完成 + GN Gate
├── ★ P9投稿 → Brain Stim      [Track B核心论文]
├── L4-01 模形式
├── P4初稿
└── P5数据收集

2027 Q3 (7-9月)
├── L4-02/03
├── P4投稿, P5投稿
├── P10初稿 (双轨汇总)
└── Track B扩展评估

2027 Q4 (10-12月)
├── P6投稿 → NeurIPS
├── ★ P10投稿 → Nat Mach Intel  [跨学科旗舰]
├── G4 Gate
└── 全年修订/camera-ready

2028+
├── L5 Ramanujan (Track A)
├── P7
├── NM4 扩展 (Track B, 如需)
└── 综述/展望论文
```

**Track B产出节奏** (★标记):
- 2026 Q4: P8初稿 (首篇Track B)
- 2027 Q1: P8投稿
- 2027 Q2: P9投稿
- 2027 Q4: P10投稿
- **1年内3篇Track B论文** vs Track A同期仅P1-P3 → Track B发表效率更高

---

## 6. 发表质量保证

### 6.1 LAW 2审核流程

每篇论文提交前经过：
1. **Round 1 (自审)**: WORKER完成初稿，自查完整性
2. **Round 2 (REVIEWER审)**: Opus REVIEWER逐段审查，提出修改意见
3. **Round 3 (终审)**: 修改后再次REVIEWER审查，确认提交质量

### 6.2 实验可复现性

- 所有实验代码在 `src/` 目录下版本控制
- 每个实验的Lean文件在 `src/lean4/AIMath/` 下按Level组织
- `registry.toml` 锁定工具版本确保环境可复现
- 数据和日志存储在 `reports/` 下

### 6.3 伦理声明模板

所有论文包含：
- AI工具使用声明（CC角色说明）
- 数据来源声明（Mathlib开源）
- 利益冲突声明
- 代码开源承诺（GitHub repo upon acceptance）

---

## 7. 风险与应对

| 风险 | 概率 | 影响 | 应对 |
|------|------|------|------|
| L3+任务证明失败 | 中 | P4-P7延迟 | 调整论文为"过程报告"类型；记录失败经验同样有价值 |
| 被类似工作抢先 | 低-中 | P1/P2降级 | 保持preprint速度；强调MCP+CC的独特组合 |
| Venue拒稿 | 中 | 延迟 | 每篇论文准备2-3个备选Venue |
| Lean/Mathlib重大更新 | 中 | 重构成本 | 季度升级窗口+版本锁定；L5开始前完成迁移 |
| Ramanujan猜想无进展 | 高 | P7缩减 | P7调整为"基础设施+方法论"论文，不依赖突破性结果 |
| **NM2 Mathlib ODE库不足** | 中 | **P8延迟** | 自建缺失引理；降低为半形式化；改投ITP而非J Math Biol |
| **DBS模型过于特化** | 中 | **P9范围缩减** | 抽象为一般ODE参数约束验证；论文改为框架提出 |
| **Track B被跨学科审稿人误解** | 低-中 | **拒稿** | 准备给CS审稿人的"为什么形式化验证重要"补充；给神经科学审稿人的"Lean是什么"补充 |

---

*v2.0: 双轨发表战略。Track B优先（1年3篇 vs Track A同期3篇）。每季度回顾Venue和时间线。*
