# Track B 研究计划 — 神经数学形式化验证

> **版本**: 1.0 | **日期**: 2026-03-11
> **框架**: LAW 2 双轨制 | **优先级**: Track B > Track A
> **前置条件**: G2 Gate CONDITIONAL PASS (2026-03-11)
> **负责人**: Wei Lin MD PhD, Mayo Clinic Jacksonville

---

## 一、研究背景与动机

### 1.1 核心观察

神经动力学模型（Hodgkin-Huxley, FitzHugh-Nagumo, Wilson-Cowan）已在计算神经科学中使用超过60年，深脑刺激（DBS）的参数编程（频率、脉宽、幅值）直接依赖这些模型的稳定性分析。然而：

- **从未有人对这些模型的稳定性结论做过形式化验证**
- 纸笔证明的Lyapunov分析依赖隐含假设，无法被机器审计
- DBS参数安全边界的确定依靠经验+试错，缺乏数学保证
- "AI形式化验证 + 神经动力学"是**几乎空白的交叉领域**

### 1.2 为什么是我们？

| 优势维度 | 具体内容 |
|----------|---------|
| **形式化工具链** | Lean 4 + Mathlib4 + MCP架构 (L1-L2已验证, 89个定理) |
| **临床专业知识** | Mayo Clinic 神经外科, DBS programming 实践经验 |
| **数学训练基础** | L2完成: 群作用不动点(L2-04) → 网络同步理论; 归纳变体(L2-03) → ODE迭代逼近 |
| **AI辅助管道** | Claude Opus 4.6 + LAW 2 审核框架, 已建立累积式质量标准 (proof_standards.md) |

### 1.3 研究差距 (Research Gaps)

**Gap B1: 神经动力学模型缺乏形式化验证**
- 现状: FHN/HH模型的稳定性分析均为纸笔证明，存在隐含假设风险
- 机会: Mathlib4 已有 ODE 存在唯一性支持 (`Analysis.ODE.PicardLindelof`)，Lyapunov理论需部分自建
- 价值: 首篇"形式化验证+神经动力学"论文

**Gap B2: DBS参数安全性无数学保证**
- 现状: DBS programming 主要依靠经验规则 (130Hz, 60μs, 3V "standard settings")
- 机会: 将参数约束形式化为不等式链，用 Lean 证明安全边界
- 价值: 潜在FDA/CE支撑材料，直接临床影响

**Gap B3: AI辅助跨学科方法论空白**
- 现状: AI形式化验证社区 (ITP/CPP) 和计算神经科学社区 (CNS/OCNS) 几乎不交叉
- 机会: 双轨制项目同时产出两类成果，方法论本身是创新
- 价值: 开辟新的跨学科研究方向

---

## 二、任务路线图 (NM1 → NM2 → NM3)

### 2.1 总体架构

```
L2 (已完成, 89定理)
    │
    ├─ L2-03 归纳变体 ─→ NM2 Picard迭代收敛 (强归纳)
    ├─ L2-04 Brouwer FPT ─→ NM2 FHN平衡点存在性 (不动点)
    └─ L2-04 对称网络 ─→ NM3 STN去同步化 (对称破缺)
    │
    ▼
NM1 测度论/概率论基础 ──→ NM2 ODE稳定性/FHN ──→ NM3 DBS刺激响应
  │                          │                       │
  │ 2-3周                    │ 1-2月                  │ 2-3月
  │                          │                       │
  ▼                          ▼                       ▼
Track B Paper 1 素材       Track B Paper 1 主体     Track B Paper 2 主体
                                                       │
                                                       ▼
                                                    Track B Paper 3 (跨学科方法论)
```

### 2.2 NM1: 测度论与概率论基础

**目标**: 建立实分析/概率论的 Lean 4 形式化基础，为 NM2 的 ODE 理论做准备

**证明目标**:
1. σ-代数的基本性质 (`MeasureTheory.MeasurableSpace`)
2. Lebesgue 测度的可数可加性
3. 条件期望的基本不等式 (Markov / Chebyshev)

**能力增益**:
- Mathlib `MeasureTheory` 模块体系
- 实数分析 (`ℝ`, `ENNReal`, `NNReal`) 在 Lean 中的表示
- 极限与连续性 (`Filter`, `Tendsto`)
- 为 NM2 随机微分方程做准备

**Lean 文件**: `src/lean4/AIMath/NM1/MeasureTheory.lean`
**Mathlib 支持度**: **高** — 成熟的测度论库
**预计周期**: 2-3周
**验收标准**: 3个核心定理完整证明, 0 sorry

**与 Track A 交叉**: NM1 的实分析基础与 L3-01 FTA (代数基本定理) 共享 `Analysis.SpecificLimits`, `Topology.Order`

---

### 2.3 NM2: ODE 稳定性 — Hodgkin-Huxley 与 FitzHugh-Nagumo

**目标**: 神经元动力学模型的形式化验证 — Track B 的核心任务

**证明目标**:

**(a) Picard-Lindelöf 定理 (ODE存在唯一性)**
```
给定 Lipschitz 连续的 f: ℝ × ℝⁿ → ℝⁿ,
初值问题 x'(t) = f(t, x(t)), x(t₀) = x₀
在某邻域内有唯一解
```
- Lean 形式化: 基于 Mathlib `Analysis.ODE.PicardLindelof`
- 训练价值: Banach 不动点定理 + 压缩映射 (与 L2-04 不动点定理连接)

**(b) Lyapunov 稳定性判据**
```
若存在正定函数 V(x) 使得 dV/dt ≤ 0 沿轨道,
则平衡点局部稳定;
若 dV/dt < 0 (严格), 则渐近稳定
```
- Lean 形式化: 需部分自建 (Mathlib 支持有限)
- 关键: 正定性 + 导数符号判定的形式化

**(c) FitzHugh-Nagumo 模型平衡点分析**
```
dv/dt = v - v³/3 - w + I_ext
dw/dt = ε(v + a - bw)

参数约束: ε > 0 (小), 1 - 2b/3 > 0, a > 1 - 2b/3
```
- 平衡点: (v*, w*) 由代数方程确定
- 稳定性: Jacobian 特征值分析 → Routh-Hurwitz 判据
- 形式化: 证明给定参数约束下平衡点的局部渐近稳定性

**(d) Hodgkin-Huxley 简化**
- 动作电位阈值存在性的形式化陈述 (完整证明需 L3+ 级别)

**Lean 文件**:
- `src/lean4/AIMath/NM2/PicardLindelof.lean`
- `src/lean4/AIMath/NM2/LyapunovStability.lean`
- `src/lean4/AIMath/NM2/FitzHughNagumo.lean`

**Mathlib 支持度**: **中** — ODE 存在性有支持，Lyapunov 需部分自建
**预计周期**: 1-2月
**验收标准**:
- Picard-Lindelöf + Lyapunov 形式化完成
- FHN 模型至少一个参数区域的稳定性证明
- 0 sorry (核心定理)

**与 Track A 交叉**: NM2 的 ODE 理论与 L4-02 椭圆曲线 (Abel 群上的流) 共享微分方程框架

---

### 2.4 NM3: DBS 刺激响应函数的形式化验证

**目标**: 将 DBS 参数安全性从经验规则提升为数学保证 — 直接临床产出

**证明目标**:

**(a) DBS 脉冲响应模型**
```
I_DBS(t) = A · Σ rect((t - nT) / pw)

A: 刺激幅值 (V 或 mA)
T: 周期 = 1/f (f = 130Hz → T ≈ 7.69ms)
pw: 脉宽 (典型 60-90μs)
```
- Lean 形式化: 方波函数的周期性和 Fourier 级数表示
- 与 L4-03 自守形式的 Fourier 展开共享基础

**(b) 频率-响应关系**
```
定理: 当 f > f_crit(ε, τ_m) 时，
STN 神经元群体从同步振荡 → 去同步化
其中 f_crit 由膜时间常数和耦合强度决定
```
- 连接: L2-04 的 `equivariant_preserves_sync` → 对称破缺条件
- 形式化: 证明存在频率阈值使同步态不稳定

**(c) 刺激参数安全边界**
```
约束1: Q = A · pw < Q_max (电荷密度限制, Shannon criterion)
约束2: P = A² · pw · f / Z < P_max (功率限制, 组织热损伤)
约束3: |A| < V_max / Z (电压/阻抗约束)

治疗窗口: ∃ (A, f, pw) 满足以上约束 ∧ f > f_crit ∧ 症状改善
```
- 形式化: 不等式链的 Lean 编码 + 可行域非空证明
- 临床意义: 可验证的参数推荐框架

**(d) 治疗窗口存在性**
```
定理: 给定组织参数 (Z, Q_max, P_max) 和神经元参数 (ε, τ_m),
若某些生理可行性条件满足,
则存在参数三元组 (A, f, pw) 使得:
  ① 安全 (满足约束1-3)
  ② 有效 (f > f_crit)
```
- 这是 Track B 的**旗舰定理** — 首次从数学上证明 DBS 治疗窗口存在

**Lean 文件**:
- `src/lean4/AIMath/NM3/DBSPulseModel.lean`
- `src/lean4/AIMath/NM3/FrequencyResponse.lean`
- `src/lean4/AIMath/NM3/StimSafety.lean`

**Mathlib 支持度**: **低** — 需大量自建 (这正是发表价值所在)
**预计周期**: 2-3月
**验收标准**:
- DBS 脉冲模型形式化
- 至少一个安全边界条件的完整证明
- 治疗窗口存在性定理 (允许简化假设)

**与 Track A 交叉**: Fourier 级数 (L4-03 自守形式)、不等式链 (贯穿 L1-L5)

---

## 三、论文规划 (Track B 独立编号)

### 3.1 论文矩阵

| 编号 | 标题方向 | 类型 | 任务依赖 | 目标 Venue | 预计提交 |
|------|---------|------|---------|-----------|---------|
| **Track B Paper 1** | 神经动力学模型的形式化验证 | NeuroFormal | NM1 + NM2 | J Math Biol / PLOS Comp Biol | 2027 Q1 |
| **Track B Paper 2** | DBS参数安全性形式化验证框架 | Clinical Verification | NM3 | Brain Stimulation / J Neural Eng | 2027 Q2 |
| **Track B Paper 3** | 从Peano到Parkinson: AI跨学科形式化方法论 | Cross-disciplinary | NM1-NM3 + L2 | Nature Machine Intelligence | 2027 Q4 |

---

### 3.2 Track B Paper 1

**"Formally Verified Neural Dynamics: Lean 4 Proofs of ODE Stability in FitzHugh-Nagumo Models"**

**研究问题**: 神经元动力学模型的稳定性结论能否被机器验证？

**核心贡献**:
1. FitzHugh-Nagumo 模型平衡点稳定性的**首个** Lean 4 形式化证明
2. Picard-Lindelöf 定理和 Lyapunov 稳定性判据的 Lean 形式化
3. 参数空间中稳定/不稳定区域的形式化刻画
4. AI 辅助形式化 (Claude Opus 4.6) 的工作流分析

**论文结构**:
```
§1 Introduction
   - 神经动力学模型的重要性 + 形式化验证的动机
   - "纸笔证明的隐含假设"问题

§2 Background
   - FHN 模型数学描述
   - Lean 4 + Mathlib 生态系统
   - AI辅助定理证明现状

§3 Formalization
   §3.1 Picard-Lindelöf in Lean 4
   §3.2 Lyapunov Stability Criterion
   §3.3 FHN Equilibrium Analysis
   §3.4 Parameter-dependent Stability Classification

§4 AI-Assisted Workflow
   - Claude Opus 4.6 + LAW 2 审核框架
   - 人-AI协作模式分析
   - 工具贡献统计

§5 Results
   - 形式化证明 vs 纸笔证明对比
   - 发现的隐含假设 (如有)
   - Lean 证明与数值仿真一致性验证

§6 Discussion
   - 形式化验证在计算神经科学中的前景
   - 局限性与未来方向
```

**实验设计**:
| 实验 | 内容 | 指标 |
|------|------|------|
| E1 形式化效率 | 手动纸笔 vs Lean形式化 vs AI辅助形式化 | 时间、引理数、错误发现数 |
| E2 参数扫描 | 不同 (ε, a, b, I_ext) 下的稳定性分类 | 稳定/不稳定区域边界 |
| E3 数值验证 | Lean 证明结论 vs Python 数值仿真 | 一致性百分比 |
| E4 隐含假设挖掘 | 经典教科书证明 → Lean 形式化过程中暴露的隐含假设 | 假设数量和类型 |

**目标 Venue (按优先级)**:
1. **Journal of Mathematical Biology** (IF ~3) — 数学与生物学交叉的核心期刊
2. **PLOS Computational Biology** (IF ~4) — 计算生物学, 开放获取
3. **ITP / CPP** — 形式化方法视角 (若偏向工具方法论)
4. **Frontiers in Computational Neuroscience** (IF ~3) — 开放获取备选

**写作时间线**:
- 2026 Q3: NM1 完成，开始 NM2
- 2026 Q4: NM2 完成，收集实验数据 E1-E4
- 2026 Q4 末: 初稿完成
- 2027 Q1: 投稿

**预期影响**: 作为该交叉领域的**首篇论文**，即使发表在 IF ~3 的期刊，引用潜力也高于同 IF 的常规论文。

---

### 3.3 Track B Paper 2

**"Formal Safety Verification of Deep Brain Stimulation Parameters: A Lean 4 Framework"**

**研究问题**: DBS 刺激参数的安全性能否获得数学保证？

**核心贡献**:
1. DBS 刺激参数安全边界的形式化验证框架
2. Shannon 电荷密度准则 + 功率约束 + 阻抗约束的 Lean 编码
3. **治疗窗口存在性定理**: 首次从数学上证明满足安全+有效约束的参数存在
4. 从数学验证到临床参数推荐的转化路径

**临床意义**:
```
当前 DBS Programming 流程:
  患者 → 经验初始参数 → 试错调整 (数周-数月) → 最优参数

Track B Paper 2 提出的流程:
  患者生理参数 (Z, τ_m) → 形式化验证的安全域 → 域内搜索最优 → 数学保证的参数
                          ↑
                     本论文核心贡献
```

**论文结构**:
```
§1 Introduction
   - DBS 参数选择的临床挑战
   - 形式化验证在医疗器械安全中的先例 (航空/汽车)
   - 将形式化验证引入神经调控

§2 Mathematical Model
   §2.1 DBS 脉冲响应 I_DBS(t)
   §2.2 STN 神经元群体模型
   §2.3 安全约束体系 (Shannon, 功率, 阻抗)
   §2.4 治疗效果准则 (去同步化条件)

§3 Lean 4 Formalization
   §3.1 参数约束编码
   §3.2 安全域的形式化刻画
   §3.3 治疗窗口存在性证明
   §3.4 边界条件分析

§4 Clinical Translation
   §4.1 参数推荐算法 (安全域 → 候选集)
   §4.2 与现有 DBS 文献的对比
   §4.3 个性化参数的可行性

§5 Discussion
   §5.1 形式化验证 vs 数值仿真
   §5.2 FDA/CE 法规环境中的价值
   §5.3 局限性 (模型简化假设)
   §5.4 未来方向: 闭环DBS + 实时验证
```

**目标 Venue (按优先级)**:
1. **Brain Stimulation** (IF ~8) — 神经调控领域顶刊，直接受众
2. **Journal of Neural Engineering** (IF ~4) — 神经工程，方法论适配
3. **NeuroImage** (IF ~6) — 若包含仿真可视化
4. **Nature Biomedical Engineering** (IF ~28) — Dream target，需足够突破性结果

**写作时间线**:
- 2027 Q1: NM3 开始
- 2027 Q1-Q2: NM3 完成，实验数据
- 2027 Q2: 投稿

**预期影响**: DBS 社区目前完全没有形式化验证的概念。若成功发表在 Brain Stimulation，将：
- 引发 "verified neuromodulation" 新方向的讨论
- 为后续临床试验的安全论证提供新框架
- 支持 FDA 510(k) / De Novo 申报的数学安全性论证

---

### 3.4 Track B Paper 3

**"From Peano to Parkinson's: AI-Assisted Formal Verification Across Mathematics and Neuroscience"**

**研究问题**: AI 辅助形式化验证能否成为跨学科研究的通用方法论？

**核心贡献**:
1. 双轨制项目 (Track A 纯数学 + Track B 神经数学) 的完整方法论报告
2. 从"1+1=2" (L1-01) 到"DBS安全性" (NM3) 的能力迁移路径分析
3. 工具效果在纯数学 vs 神经数学上的对比 (共享基础 vs 领域特异)
4. AI (Claude Opus 4.6) 在跨学科形式化中的角色分析
5. 开放问题: 形式化验证能否成为计算神经科学的标准实践？

**论文结构**:
```
§1 Introduction
   - 形式化验证的学科壁垒
   - 双轨制研究设计

§2 Project Architecture
   §2.1 阶梯训练 L1-L5 / NM1-NM3
   §2.2 Gate 评审机制
   §2.3 累积式审核规范 (proof_standards.md)
   §2.4 AI 辅助管道 (CC + LAW 2)

§3 Track A: Pure Mathematics Formalization
   §3.1 L1-L2 成果概要 (89 定理)
   §3.2 关键发现: 自动化策略的隐含成本

§4 Track B: Neuromathematics Formalization
   §4.1 NM1-NM3 成果概要
   §4.2 Track B Paper 1 + Paper 2 核心结果引用

§5 Cross-Track Analysis
   §5.1 能力迁移: L2-04 不动点 → NM2 FHN 平衡点
   §5.2 工具复用率: Mathlib API 在两轨的重叠
   §5.3 AI 贡献率: Claude 在纯数学 vs 神经数学上的表现差异
   §5.4 证明构建模式: "API手册" vs "从零构造" 在两轨的表现

§6 Discussion
   §6.1 形式化验证作为跨学科方法论的可行性
   §6.2 "verified computational neuroscience" 路线图
   §6.3 局限性与诚实评估
```

**目标 Venue (按优先级)**:
1. **Nature Machine Intelligence** (IF ~25) — AI 跨学科旗舰
2. **Patterns** (Cell 子刊, IF ~7) — 数据科学方法论
3. **Frontiers in AI** — 开放获取备选
4. **Communications of the ACM** — 若偏向工程实践

**写作时间线**:
- 2027 Q3: 双轨数据汇总
- 2027 Q4: 投稿

**依赖**: Track B Paper 1 和 Paper 2 至少有一篇已投稿/发表

---

## 四、时间线 (2026 Q2 — 2027 Q4)

```
2026 Q2 (现在 — 6月)
├── G2 CONDITIONAL PASS ✅ (2026-03-11)
├── NM1 启动: 测度论/概率论基础
├── 补全 G2 附带条件:
│   ├── LeanCopilot + ReProver 集成
│   ├── spec.md 补全 (L2-02/03/04)
│   └── 首次 lake build 全量编译
└── Track A P2 (Benchmark) preprint 准备 (L2 数据已就绪)

2026 Q3 (7-9月)
├── NM1 完成 (3个核心定理)
├── NM2 启动: Picard-Lindelöf + Lyapunov
├── NM2 核心: FHN 模型平衡点分析
├── Track B Paper 1 实验 E1-E2 开始
└── (Track A 并行: L3-01 FTA 视资源情况)

2026 Q4 (10-12月)
├── NM2 完成: FHN 稳定性证明
├── Track B Paper 1 实验 E3-E4 完成
├── Track B Paper 1 初稿 ★
├── NM3 启动准备: DBS 模型文献调研
└── GN Gate 预评审 (NM1+NM2)

2027 Q1 (1-3月)
├── Track B Paper 1 投稿 → J Math Biol ★
├── NM3 进行: DBS 脉冲模型 + 安全约束
├── NM3 核心: 治疗窗口存在性定理
└── Track B Paper 2 数据收集开始

2027 Q2 (4-6月)
├── NM3 完成
├── GN Gate 评审
├── Track B Paper 2 投稿 → Brain Stimulation ★
└── Track B Paper 3 数据汇总开始

2027 Q3-Q4
├── Track B Paper 1 修稿 (若需 R&R)
├── Track B Paper 2 修稿 (若需 R&R)
├── Track B Paper 3 撰写 + 投稿 → Nature Machine Intelligence ★
└── Track B 扩展评估 (NM4?)
```

**关键里程碑**:

| 日期 | 里程碑 | 交付物 |
|------|--------|--------|
| 2026-06 | NM1 完成 | `NM1/MeasureTheory.lean` (0 sorry) |
| 2026-10 | NM2 完成 | `NM2/*.lean` (FHN稳定性证明) |
| 2026-12 | **TB Paper 1 初稿** | 手稿 + 补充材料 |
| 2027-01 | **TB Paper 1 投稿** | J Math Biol 投稿 |
| 2027-04 | NM3 完成 | `NM3/*.lean` (安全边界证明) |
| 2027-05 | **TB Paper 2 投稿** | Brain Stimulation 投稿 |
| 2027-10 | **TB Paper 3 投稿** | Nature Machine Intelligence 投稿 |

---

## 五、GN Gate 条件 (Track B 进阶评审)

| # | 条件 | 验证方法 | 状态 |
|---|------|---------|------|
| GN.1 | NM1-NM3 至少2个核心定理完成 | `lake build` + CI | PENDING |
| GN.2 | FHN 模型稳定性证明通过 | `lake build`, 0 sorry | PENDING |
| GN.3 | DBS 安全边界至少一个参数区间验证 | REVIEWER | PENDING |
| GN.4 | Track B Paper 1 或 Paper 2 preprint | arXiv 链接 | PENDING |
| GN.5 | 与至少一位神经科学家协作验证模型假设 | 协作记录 | PENDING |

---

## 六、风险矩阵与应对

| 风险 | 概率 | 影响 | 应对策略 |
|------|:---:|:---:|---------|
| **NM2 Mathlib ODE 库不足** | 中 | 高 | ① 自建缺失引理 (发表价值更高) ② 降低为半形式化 (陈述+关键步骤) ③ 改投 ITP 而非 J Math Biol |
| **FHN 参数空间形式化过于复杂** | 中 | 中 | ① 限定单一参数区域 ② 用 norm_num 具体数值验证 ③ 留为"框架+部分实例" |
| **DBS 模型过于特化** | 中 | 中 | ① 抽象为一般 ODE 参数约束验证 ② 论文改为"框架提出"而非完整验证 |
| **跨学科审稿人误解** | 低-中 | 高 | ① 准备"为什么形式化验证重要"补充材料 (给神经科学审稿人) ② 准备"Lean是什么"补充 (给CS审稿人) ③ 预投 arXiv 获取社区反馈 |
| **Track B Paper 1 被拒** | 中 | 中 | 备选: PLOS Comp Biol → Frontiers Comp Neuro → ITP/CPP (venue降级但不影响学术价值) |
| **NM3 治疗窗口定理过于理想化** | 高 | 低 | ① 明确标注简化假设 ② 论文定位为"概念验证"(proof of concept) ③ 后续工作引入更现实的模型 |
| **lake build 编译失败** | 中 | 高 | ① Mathlib 版本锁定 (commit hash) ② 季度升级窗口 ③ 退回可编译版本 |

---

## 七、与 Track A 的协同效益

### 7.1 共享资产

| 资产 | Track A 使用 | Track B 使用 |
|------|-------------|-------------|
| proof_standards.md (18+2条规则) | L3-L5 全部遵循 | NM1-NM3 全部遵循 |
| L2-04 不动点定理 | L3 Sylow (轨道不动点) | NM2 FHN (平衡点存在) |
| L2-03 归纳变体 | L3 FTA (唯一性) | NM2 Picard (迭代收敛) |
| Mathlib 实分析模块 | L3-01 FTA | NM1 测度论 |
| Fourier 分析 | L4-03 自守形式 | NM3 DBS 脉冲频谱 |
| worklogs/ 机制 | 全部任务 | 全部任务 |

### 7.2 互惠增益

```
Track B → Track A 的增益:
  - NM1 测度论训练 → L3-01 FTA 需要的实分析基础更扎实
  - NM2 ODE形式化经验 → L4-02 椭圆曲线上的微分方程
  - NM3 Fourier级数实战 → L4-03 模形式Fourier展开
  - Track B 论文产出 → 为 Track A 建立学术信誉

Track A → Track B 的增益:
  - L2 代数结构训练 → NM2/NM3 中的环/域操作更流畅
  - L2-04 群作用 → NM3 对称网络/去同步化
  - proof_standards.md → Track B 代码质量保证
  - 89个定理的实战经验 → 更高效的证明构建
```

### 7.3 论文交叉引用

```
Track B Paper 1 引用 → L2-04 (不动点理论基础)
Track B Paper 2 引用 → Track B Paper 1 (ODE稳定性)
Track B Paper 3 引用 → L1-L2全部 + NM1-NM3全部 + Track B Paper 1&2
Track A P2 (Benchmark) 引用 → Track B 作为应用领域扩展
Track A P3 (Method) 引用 → Track B 的人-AI协作数据
```

---

## 八、资源需求

| 资源 | 需求 | 当前状态 |
|------|------|---------|
| **计算环境** | Lean 4 + Mathlib4 编译 | 需 `lake build` 验证 |
| **AI 模型** | Claude Opus 4.6 (CC) | ✓ 可用 |
| **MCP 工具** | LeanCopilot + ReProver | 待集成 (G2附带条件) |
| **文献访问** | J Math Biol, Brain Stim 等 | Mayo 图书馆 |
| **协作者** | 神经科学家 (GN.5) | 需确认 |
| **时间** | ~12个月 (NM1启动→Paper 3投稿) | — |

---

## 附录 A: 已有 L2 资产与 Track B 的映射

| L2 资产 | 定理/文件 | Track B 复用点 |
|---------|----------|---------------|
| `euclid_core_lemma` | InfinitudePrimes.lean:209 | — (纯数论) |
| `prime_factorization_exists` | InductionVariants.lean:67 | NM2: 参数分解分析 (间接) |
| `euclidGcd` + `termination_by` | InductionVariants.lean:157 | NM2: Picard 迭代终止性模板 |
| `leaves_eq_nodes_plus_one` | InductionVariants.lean:238 | — (数据结构) |
| `ack_gt` + bivariate induction | InductionVariants.lean:318 | NM2: 双变量 ODE 系统归纳 |
| `discrete_ivt_sign` | BrouwerFPT.lean:100 | NM3: DBS 频率阈值的离散逼近 |
| `equivariant_preserves_fixed_points` | BrouwerFPT.lean | NM3: 等变网络不动点 |
| `equivariant_preserves_sync` | BrouwerFPT.lean | NM3: 对称→同步化条件 |
| `sync_reduces_to_scalar` | BrouwerFPT.lean | NM3: 高维→一维约化 |
| `mapA_inj_final` (ZMod单射) | QuadraticReciprocity.lean:206 | — (数论) |
| 全文件 `proof_standards.md` | 20条规则 | NM1-NM3 全部遵循 |

---

*v1.0: Track B 研究计划。论文编号 Track B Paper 1/2/3。Track B 优先推进。*
*下次更新: NM1 完成后 (预计 2026 Q2 末)*
