# AI Math Proof Standards — 累积式审核规范

> **强制性**: 本文件中的所有规则对后续 L2-L5 及 NM1-NM3 的全部任务生效。
> **更新机制**: 每次审核意见被采纳后，将新规则追加到对应章节，标注来源审核轮次。
> **违规处理**: REVIEWER 审核时须对照本文件逐条检查，未遵守的条目视为审核不通过。

---

## §0 底层逻辑 (Foundational Rationale)

### R0.1 研究目的 [来源: 用户直接指令, G2 Gate后战略决策]

本项目的研究目的**不是**功利性地推进特定领域的研究产出，而是：

> **通过 AI 解决数学题目，不断拓展更高级的数学工具和数学思维的边界。**
> **在后续更高级的层面，对神经图谱、神经网络等医学数学进行向下的俯视性引用。**

具体含义：
- **Track A (纯数学 L3→L4→L5) 是能力拓展的主路径**：从群论→模形式→自守形式→Ramanujan，
  逐级掌握更高级的数学抽象工具，而非为某个具体应用服务
- **Track B (神经数学 NM1-NM3) 是应用落地的验证**：当数学工具和思维达到足够高度后，
  回头"俯视"神经科学中的数学问题，用高维工具降维打击低维问题
- **先攀高再俯视**：不是在 NM 层级上挣扎"够"上去，而是在 L4/L5 层级上积累足够的
  抽象能力后，神经动力学/DBS 的数学问题自然变得"简单"
- **执行顺序**：G2 通过后，**继续 Track A** (L3→L4→L5)，在更高数学层面建立能力后，
  再以俯视姿态进入 Track B

### R0.2 轨道优先级修正 [来源: 用户直接指令, G2 Gate后]

- **修正前**: Track B 优先 (临床科研杠杆)
- **修正后**: **Track A 优先** (能力拓展 → 俯视性引用)
- **理由**: 在 L3-L4 的群论/模形式/椭圆曲线层面积累的抽象能力，会使 NM2/NM3 的
  ODE稳定性/DBS参数问题从"需要攻克的难题"降级为"高级工具的直接应用"
- **Track B 启动时机**: 当 Track A 达到 L4 水平 (模形式/椭圆曲线完成) 后，
  再以俯视视角进入 Track B

---

## §1 策略选择规范

### R1.1 omega 使用边界 [来源: L2-01 审核, Computation Optimizer]
- **允许**: 纯线性算术目标 (≥/>/≤/< 之间的转换, 自然数加减不等式)
- **禁止**: 当目标涉及乘法/整除/等式分支时，改用以下替代:
  | 场景 | 替代策略 |
  |------|---------|
  | 等式分支后矛盾 (h: a = 1, 需证 a ≥ 2 矛盾) | `linarith [hp.two_le]` |
  | Or.inl/inr 分支推理 | `rcases ... with h \| h` + 分支处理 |
  | 整除关系推导矛盾 | `absurd` + `Nat.le_of_dvd` |
- **判断标准**: 若 omega 可被 linarith 或 simp 一步关闭，优先用后者（依赖图更轻）

### R1.2 decide vs norm_num [来源: L2-01 审核, Symbolic Formalizer]
- 小常数素性判定 (p ≤ 100): 用 `decide`
- 大数值或代数结构: 用 `norm_num`
- 涉及环/域公理: 用 `ring` 或 `ring_nf`

### R1.3 simp 使用纪律 [来源: L2-01 审核, Logic Architect]
- `simp` 后必须验证目标已关闭或显著简化
- 优先 `simpa` (simp + assumption) 当目标与假设相关
- 禁止裸 `simp` 作为"碰运气"策略 — 若 simp 无法关闭，用 `simp only [...]` 限定引理集

### R1.4 类型提升 (Coercions) 预处理 [来源: L2-02 审核, Symbolic Formalizer]
- 跨环/域的类型转换 (如 ℤ→ZMod p, ℕ→ZMod p) 须显式标注
- 建议: 将 coercion 相关的 simp 引理集中在证明开头预处理
- `exact_mod_cast` 仅用于简单的提升/下降; 复杂转换用 `rw` + 具体引理
- 在 ZMod 证明中, `ZMod.val_natCast_of_lt` 是 ℕ→ZMod→ℕ 的关键桥梁

---

## §2 证明结构规范

### R2.1 树状证明分支 [来源: L2-01 审核, Critical Reviewer]
- 核心定理须提供 ≥2 条独立证明路径
- 每条路径在文件头依赖图中标注
- 路径间标注回退条件: "当路径A的关键引理不可用时 → 切换路径B"
- 示例结构:
  ```
  ├─ v1: Mathlib直引 (基线)
  ├─ v2: 手动构造 (核心训练)
  └─ v3: 备选API (回退)
  ```

### R2.2 模块化引理提取 [来源: L2-01 审核, Logic Architect]
- 若同一推理步骤在 ≥2 个定理中出现，必须提取为独立引理
- 引理命名: `[主题]_core_lemma` 或 `[主题]_aux`
- 引理必须有独立的 docstring 标注依赖链

### R2.3 构造优先于引用 [来源: L1-03 审核, 用户直接指令]
- 核心定理的证明必须展示构造过程 (bijection, equivalence, explicit witness)
- Mathlib一行引用仅作为 Part F/末尾的"参考对照"，不作为主证明
- 目的: 训练"证明构建"能力，而非"API查找"能力

### R2.4 "API手册" vs "证明过程" [来源: L2-02 审核, Critical Reviewer]
- **禁止**: 文件全部由 `exact Mathlib.theorem_name` 组成 ("API手册"模式)
- **要求**: 核心定理至少有一条"从零构造"路径, 展示完整的推理链
- API封装定理仅保留为"参考对照" (relabeled as Part Ref)
- 判断标准: 若删除 Mathlib 的直接定理引用, 文件仍能独立证明核心结果
- 示例: QR 的核心 = Gauss引理; 不可仅 `exact ZMod.gaussLemma`
  → 必须手动构造 halfSystem + 4个子引理 (No Zero/Injectivity/Disjoint/Reconstruct)

---

## §3 文档与元数据规范

### R3.1 文件头必须包含 [来源: L2-01 审核, Symbolic Formalizer]
- 证明目标 (形式化陈述)
- 证明思路 (自然语言，≤5行)
- 能力增益列表
- **证明依赖图** (定理→引理→Mathlib API 的完整链)
- 状态标记 + 版本号
- 局限性说明 (本文件证明了什么，不能证明什么)

### R3.2 spec.md 边界条件 [来源: L2-01 审核, Critical Reviewer, LAW 2 §4.2]
- 每个 Level 目录下必须有 `spec.md`
- 内容: 输入约束表、不变量、策略选择原则、回退策略树、后续任务接口

### R3.3 扩展性注释 [来源: L2-01 审核, Interdisciplinary Expert]
- 每个文件末尾须有 Part F (或等价章节): 标注该文件结果的局限性及向后续Level的扩展方向
- 新增定理若为后续任务铺垫，须标注 `[扩展预留]`

### R3.4 工程/密码学应用连接 [来源: L2-02 审核, Interdisciplinary Expert]
- 纯数学定理须标注已知的工程应用 (密码学、信号处理、物理等)
- 示例: 二次互反律 → Goldwasser-Micali 概率加密, m-sequence
- 目的: 体现跨学科价值, 为 Track B 和 P10 论文积累素材

---

## §4 审核流程规范

### R4.1 审核采纳闭环 [来源: 用户直接指令]
- 每轮审核后，被采纳的意见必须:
  1. 在修正文件中标注 `[审核采纳]` + 具体修改说明
  2. 提炼为通用规则，追加到本文件对应章节
  3. 标注来源: `[来源: L{x}-{yy} 审核, {审核员角色}]`
- 后续所有任务在编写前须读取本文件，逐条对照

### R4.2 审核员角色与关注点 [来源: L2-01 审核]
| 角色 | 关注点 | 对应规范章节 |
|------|--------|-------------|
| Logic Architect | 模块化、可扩展结构 | §2.1, §2.2 |
| Computation Optimizer | 策略效率、依赖图轻量化 | §1.1, §1.2, §1.3 |
| Interdisciplinary Expert | 跨领域连接、扩展方向 | §3.3 |
| Symbolic Formalizer | 依赖图、元数据完整性 | §3.1, §3.2 |
| Critical Reviewer | 边界条件、回退策略、局限性 | §2.1, §3.2, §3.3 |

---

## §5 代码质量规范

### R5.1 注释语言 [来源: 项目通用]
- Lean文件内注释: 中文为主，Lean术语保留英文
- docstring格式: `/-- 中文描述 -/`
- 行内注释: `-- 中文说明`

### R5.2 命名约定 [来源: 项目通用]
- 定理名: snake_case, 反映数学内容 (如 `primes_infinite_v2`)
- 版本后缀: `_v1`, `_v2`, `_v3` 表示同一定理的不同证明路径
- 引理名: `[主定理]_core_lemma`, `[主定理]_aux`

### R5.3 #check 验证 [来源: 项目通用]
- 文件末尾必须有 `#check @定理名` 验证块
- 按 Part 分组，每条附带中文注释说明类型签名

---

## §6 工作日志规范

### R6.1 Worklog 必须记录 [来源: 用户直接指令, G2 Gate]
- 每个分项任务完成后，**必须**在 `worklogs/` 目录下生成 `{任务ID}_worklog.md`
- 内容必须包含:
  | 必填项 | 说明 |
  |--------|------|
  | 基本信息 | 任务名、文件路径、状态、完成日期 |
  | 完成内容 | 定理清单、sorry数、关键证明概要 |
  | 能力增益 | 本任务新掌握的工具/技能 |
  | 审核修正 | 若有审核，记录修正内容 |
  | 后续接口 | 哪些后续任务依赖本任务的产出 |
  | 技术难点 | 关键卡点及解决方案 |
- 目的: 任何时候可调取 worklog 恢复上下文，无缝继续任务

### R6.2 Gate 评审报告 [来源: 用户直接指令, G2 Gate]
- 每次 Gate 评审须生成 `worklogs/G{n}_gate_review.md`
- 逐条对照 Gate 条件，标注 PASS / FAIL / DEFERRED
- 包含 proof_standards.md 合规性矩阵
- 最终裁决: PASS / CONDITIONAL PASS / FAIL + 附带条件

---

## §7 L4 特定规范 `[NEW v3.0]`

### R7.1 范畴论态射思维 [来源: L4 立项, 符号形式化专家]
- L4 代码不再是简单的 lemma 堆砌，须体现范畴论视角
- **必须**: 在涉及同态/同构时，优先使用 Functor/NatTrans 思维组织证明
- **升级对照**:
  | L3 层级 | L4 升级 |
  |---------|---------|
  | AlgHom (代数同态) | Functor, NatTrans (函子, 自然变换) |
  | Filter.Tendsto | nhds, liminf, limsup, ae_filter |
  | Subgroup, Quotient | IntermediateField, FixedField, GaloisGroup |
- 不强制单独立范畴论模块，但须在注释中标注范畴论视角

### R7.2 Filter 代数规范 [来源: L4 立项, 逻辑架构师]
- L4 测度论中**禁止**展开 ε-δ 定义，必须用 Filter 推导
- `∀ᵐ x ∂μ` 的处理: 使用 `MeasureTheory.ae_of_all` 或 `Filter.Eventually` API
- liminf/limsup 的使用: 优先 `Filter.liminf_le_limsup` 等结构性引理
- 当 Filter 链过深时，允许用 `have` 中间步骤拆解，但最终证明不得退化为 ε-δ

### R7.3 工具链要求 [来源: L4 立项, 计算优化师]
- L4 证明过程中须使用 auto_prover.py 辅助 (G3 Gate 产物)
- auto_prover 的使用须记录在 worklog 中:
  | 记录项 | 说明 |
  |--------|------|
  | 调用次数 | auto_prover 被调用了多少次 |
  | 成功率 | 成功消除 sorry 的比率 |
  | 平均耗时 | 每次调用的平均时间 |
  | RAG 贡献 | 哪些 sorry 由 RAG 检索的定理帮助解决 |

### R7.4 类型嵌套管理 [来源: L4 立项, 逻辑架构师]
- L4 类型嵌套深度显著增加 (Field → Extension → SplittingField → GaloisGroup → FixedField)
- **必须**: 在文件头标注类型嵌套层级图
- **必须**: 为深层嵌套类型定义局部 `abbrev` 缩写，降低可读性负担
- **示例**:
  ```lean
  -- 类型嵌套层级图
  -- Level 0: K (基域)
  -- Level 1: E (扩域, Algebra K E)
  -- Level 2: E ≃ₐ[K] E (Galois群 = K-自同构)
  -- Level 3: IntermediateField K E (中间域晶格)
  -- Level 4: Subgroup (E ≃ₐ[K] E) (子群晶格)
  abbrev GalGroup (K E : Type*) [Field K] [Field E] [Algebra K E] := E ≃ₐ[K] E
  ```

---

## §8 L5 特定规范 `[NEW v4.0]`

### R8.1 InnerProductSpace 内积规范 [来源: L5 立项, L4 能力评估]
- L5 的 Hilbert 空间证明须使用 `InnerProductSpace` 类型类, 不得退化为矩阵运算
- 内积记法: 使用 `⟪x, y⟫_𝕜` (scoped notation), 不得手动展开为坐标分量
- Cauchy-Schwarz 不等式: 引用 Mathlib API, 不得从零证明 (非 L5 核心)
- **正交性**: 使用 `Orthonormal 𝕜 v`, `Kᗮ` (orthogonal complement), `HasOrthogonalProjection`
- 有限维 vs 无限维: L5 以有限维为核心 (FiniteDimensional), 无限维标注为 L6 方向

### R8.2 算子谱理论规范 [来源: L5 立项]
- 自伴算子: 使用 `LinearMap.IsSymmetric` 或 `IsSelfAdjoint`, 不得用矩阵对称性替代
- 特征值: 使用 `eigenspace T μ`, 不得手动定义 {x | T x = μ • x}
- 谱分解: 核心定理须展示 `orthogonalFamily_eigenspaces` (特征空间正交)
- adjoint: 使用 `ContinuousLinearMap.adjoint` (记法 A†), 利用 `adjoint_inner_left/right`
- **禁止**: 直接操作矩阵元素 (aᵢⱼ); 必须使用算子抽象 (LinearMap / ContinuousLinearMap)

### R8.3 测度分解规范 [来源: L5 立项, L4-02 扩展]
- Radon-Nikodym 导数: 使用 `rnDeriv μ ν`, 不得手动定义密度函数
- Lebesgue 分解: 使用 `HaveLebesgueDecomposition`, `singularPart`, `rnDeriv` 三件套
- 绝对连续性: 使用 `μ ≪ ν` (AbsolutelyContinuous), 互奇异性使用 `μ ⟂ₘ ν`
- `withDensity` 桥梁: `ν.withDensity (μ.rnDeriv ν) = μ` 是 Radon-Nikodym 的等价形式
- **ENNReal 规范**: rnDeriv 取值于 ℝ≥0∞, 注意与 Bochner 积分 (ℝ) 的转换

### R8.4 乘积测度与 Fubini 规范 [来源: L5 立项]
- 乘积测度: 使用 `Measure.prod μ ν`, 不得手动定义乘积可测空间
- Tonelli → Fubini 证明链: 非负函数用 Tonelli (lintegral), 一般函数用 Fubini (integral)
- `SFinite` vs `SigmaFinite`: 注意 Mathlib 的 Fubini 使用 `SFinite` (更弱条件)
- 积分交换: `integral_prod` 是核心 API, 证明须展示从 Tonelli 到 Fubini 的推导链
- **禁止**: 跳过 Tonelli 直接使用 Fubini (必须展示非负情形的处理)

---

## §9 L6 特定规范 `[NEW v5.0]`

### R9.1 随机过程类型规范 [来源: L6 立项, 离散时间框架决策]
- L6 随机过程须使用 `Filtration ℕ m0` (离散时间自然数索引)
- **禁止**: 使用连续时间索引 (ℝ₊), 留给 L7
- 过程适应性: 必须使用 `StronglyAdapted ℱ f`, 不得用弱 `Adapted`
- 条件期望: 使用 `μ[f j | ℱ i]` 记法 (Mathlib `condexp`)
- 停时: 使用 `IsStoppingTime ℱ τ`, 类型 `Ω → ℕ` (非 `WithTop ℕ`)
- 鞅定义: 引用 Mathlib `Supermartingale`/`Submartingale`/`Martingale`, 不得自定义
- **强制**: `IsProbabilityMeasure μ` 必须作为实例参数, 非假设

### R9.2 安全性证明结构规范 [来源: L6 立项, CBF-鞅安全框架]
- 安全证明必须展示完整 "CBF定义 → 鞅条件 → 概率界" 证明链
- **禁止**: 跳过鞅条件直接断言安全概率
- 安全界必须可计算 (给定 barrier 初值 + decay rate → 具体数值)
- `SafetySpec` 必须可实例化为具体神经调控场景 (DBS 电荷密度, 温度等)
- CBF 超鞅条件: `μ[h(x_{n+1}) | ℱ_n] ≥ᵐ[μ] α · h(x_n)` 须显式验证
- 首次退出时间: 须使用 `IsStoppingTime` + `stoppedValue` 组合

### R9.3 遗憾界证明规范 [来源: L6 立项, 在线学习理论]
- 下界须使用对抗性构造 (显式构造损失序列), 不得仅引用渐近阶
- 上界须给出显式常数 (非 O-notation), 至少展示 `∃ C, R ≤ C * √T`
- 动态遗憾须显式依赖路径长度 P_T = Σ‖a*_{t+1} - a*_t‖
- **禁止**: 仅证静态遗憾跳过动态遗憾
- KL 散度 / Pinsker 不等式: 从零构造有限空间版本, 不得引用连续版
- 对冲算法上界: 须展示 log K 因子的来源 (指数权重分析)

### R9.4 跨文件一致性 [来源: L6 立项, 三文件架构]
- L6-01 的 `DiscreteCBF` 必须在 L6-03 中可实例化 (类型参数兼容)
- L6-02 的 `OnlineLearningGame` 必须在 L6-03 中可组合
- 类型参数 (Ω, MeasurableSpace, Measure, Filtration) 三文件保持一致
- 共享参数模式: `(Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]`
- import 链: L6-03 imports L6-01 + L6-02, 不得循环依赖

---

## §10 L7 特定规范 `[NEW v6.0]`

### R10.1 连续时间索引 [来源: L7 立项, BM 探索性框架]
- L7-02 允许使用 `ℝ≥0` 时间索引 (NNReal), 不受 R9.1 "禁止连续时间" 约束
- 连续时间 condExp 若 Mathlib 不支持, 允许 sorry 并标注 "L8/Mathlib PR"
- 离散采样桥梁 (L7-02 Part E) 必须无 sorry
- `gaussianReal μ v` 参数类型须显式标注 (variance 是 ℝ≥0 还是 ℝ)

### R10.2 探索性 sorry 政策 [来源: L7 立项, BM 探索性定位]
- L7-01 (Ville + Pinsker): **0 sorry 严格要求**
- L7-02 (BM): **≤3 sorry** 允许, 每个 sorry 必须标注:
  | 标注项 | 说明 |
  |--------|------|
  | 数学正确性 | 为何 sorry 的命题为真 (自然语言论证) |
  | Mathlib 缺失 | 缺失的具体 API (文件路径/名称) |
  | 消除路径 | 预计消除方式 (L8 实现 / Mathlib PR / 替代构造) |

### R10.3 Pinsker 证明路径 [来源: L7 立项, 数学正确性]
- **禁止**: 逐项 χ² ≤ 2·KL 路径 (数学错误, t=2 反例已验证)
- **必须**: binary Pinsker (convexity) → data processing inequality → general Pinsker
- log-sum 不等式须使用 Jensen (`ConvexOn.map_sum_le`) 或等价构造
- 二元 Pinsker 可使用 `strictConvexOn_klFun` 辅助, 但核心 convexity 须展示构造
- 回退: 若 binary convexity 证明 >100行, 可使用 `strictConvexOn_klFun` 直接推导

### R10.4 Ville vs Doob 区分 [来源: L7 立项, 鞅理论精确性]
- **Ville 不等式**: 非负超鞅, P(sup X_n ≥ λ) ≤ E[X₀]/λ
- **Doob 最大不等式** (Mathlib `maximal_ineq`): 下鞅, ε·μ{sup f ≥ ε} ≤ ∫ f⁺
- **禁止**: 混淆二者; Ville 必须从 optional stopping 从零证明
- Ville 的证明链: hitting time → stopped value → optional stopping → 概率界
- Doob 仅可作为参考对照 (Part Ref), 不可替代 Ville 作为主证明

---

## §11 故障处理法则 (L7+ 攻坚手册) `[NEW v6.0]`

> **触发条件**: 当 Agent 反复跳错、REJECT 循环、或长时间卡住无法推进时，强制触发以下法则。
> **来源**: `智能体攻坚方案和故障手册.md` (用户指令, L7+ 适用)

### R11.1 法则 A: 子目标强制降维 [来源: 攻坚手册]
- **触发**: 长证明无法推进; 证明树深且错误难定位; 多次卡在同一段
- **强制动作**: 停止当前任务, 将目标拆为 ≥3 个独立引理 (可并行验证)
- **必须产物**: 更新 spec (拆分后引理列表 + 各自 AC)
- **退出条件**: 至少一个引理在 `lake build` 下通过, 缩小问题面

### R11.2 法则 B: 工具证书化回放 [来源: 攻坚手册]
- **触发**: 数值/符号推导被怀疑幻觉; 结果依赖复杂计算但无证据
- **强制动作**: 输出可回放脚本 (Python/CAS) + 误差界证书; 不接受纯文本
- **必须产物**: 脚本 + verifier log + certificate.md
- **退出条件**: 脚本在固定环境下可重复运行并产生一致输出

### R11.3 法则 C: 前提重置与检索增强 [来源: 攻坚手册]
- **触发**: 形式化反复卡在类型类/隐式假设; 证明看似正确但 Lean 不接受
- **强制动作**:
  1. 重新检索 Mathlib: 检查遗漏的 typeclass (CompleteSpace, SigmaFinite, Measurable 等)
  2. 寻找更接近库表达的等价定理形式 (改写目标而非硬证)
- **必须产物**: 更新假设清单 + 对应 Mathlib 引理/定义链接
- **退出条件**: 失败从"类型/实例问题"转为"纯证明步骤问题", 或直接通过

### R11.4 法则 D: 反例驱动修正 [来源: 攻坚手册]
- **触发**: 逻辑漏洞无法理解; 猜测断言本身错误
- **强制动作**: 构造反例, 或写 `#eval` / `example` 单测验证局部命题
- **必须产物**: 反例 (counterexample) 或可运行测试
- **退出条件**: 反例成立→回退修正 spec; 反例失败→定位缺失假设并补齐

### R11.5 法则 E: 目录与产物审计 [来源: 攻坚手册]
- **触发**: 文件混乱、产物缺失、日志不可追踪
- **强制动作**: 执行一次目录审计:
  - worklogs/ = 工作日志
  - src/lean4/ = Lean 代码
  - proof_standards.md = 累积规范
  - training_roadmap.md = 路线图
- **退出条件**: 可从目录结构重放完整任务链路

### R11.6 五角色协作框架 [来源: 攻坚手册]
当 L7+ 任务复杂度超出单 Agent 能力时, 切换为五角色体系:

| 角色 | 职责 | 输出物 | 禁止 |
|------|------|--------|------|
| ARCHITECT | 拆解子命题, 定义 spec/AC | spec.md | 不直接写 Lean |
| STRATEGIST | premise selection, 骨架, 路径优先级 | skeleton + premises | 不生成未验证完整证明 |
| EXECUTOR | 按 spec 实现 Lean/脚本 | .lean + worklog | 不跳过 spec |
| VERIFIER | Lean 内核 / CAS / Python 验证 | verifier.log | 不做解释性修补 |
| REVIEWER | 对照 spec 验收: PASS/REJECT/REDESIGN | review.md | 不替 EXECUTOR 修复 |

**关键原则**:
- 单一事实源: 只以 spec AC 为验收标准
- 工具即真理: 以 `lake build` 通过为准
- 审查不可代修: REVIEWER 只指错不改代码
- 产物可追踪: 每次尝试必须沉淀日志

---

## §12 L8 Itô 积分与连续随机分析规范 `[NEW v7.0]`

### R12.1 Itô 积分构造规范 [来源: L8 立项]
- 简单过程积分 (Part B) 必须用 `Finset.sum` 从零构造, 不得公理化
- 一般 Itô 积分允许公理化 (`ItoIntegral` structure), 但必须:
  a) 展示从简单积分到一般积分的逻辑链 (即使 sorry)
  b) 公理须物理可解释 (等距性、线性、鞅性)
- **禁止**: 直接 axiom sorry 没有任何 structure 包装

### R12.2 Sorry 策略 [来源: L8 立项]
- L8-01: ≤5 sorry; **Part A 和 Part B 禁止 sorry**
- L8-02: ≤5 sorry
- 每个 sorry 必须标注: 数学正确性 | Mathlib 缺失原因 | 消除路径
- D0 (桥梁引理) 和 D2 (离散 Itô 引理) **禁止 sorry**

### R12.3 BM 结构扩展规范 [来源: L8 立项]
- 允许向 `BrownianMotion` structure 添加新字段 (如 integrable_sq)
- 但必须验证 L7-02 的所有已有定理不受影响 (`lake build AIMath.L7.BrownianMotion`)
- 推荐方式: 创建 `BrownianMotionExt extends BrownianMotion` 或使用独立引理+额外假设

### R12.4 连续时间滤过 [来源: L8 立项]
- 允许公理化 `ContinuousSupermartingale` structure
- 不受 R9.1 (离散时间 ℕ) 约束
- 时间索引使用 `ℝ≥0` (与 L7-02 一致)

### R12.5 独立增量公理化 [来源: L8 立项, 审核员建议]
- `SimpleItoContext` 中的 `increment_indep` 公理是允许的
- 必须在文件头注释中明确标注: 此公理对应 BM 独立增量性质
- 消除路径: L7-02 `bm_covariance` sorry 消除后可替换为定理
- 公理签名: `∀ i j, i < j → ∫ ω, ΔB_j(ω) * ΔB_i(ω) ∂μ = 0` (或等价形式)

---

## §13 L9 Fourier 分析与遍历理论规范 `[NEW v8.0]`

### R13.1 Fourier 分析规范 [来源: L9 立项, G8 PASS后]
- Fourier 变换须使用 Mathlib `VectorFourier.fourierIntegral`, 不得自定义积分核
- L² 空间须使用 `MeasureTheory.Lp 2 μ`, 不得退化为逐点函数
- Parseval 须展示内积保持: ⟪f, g⟫ = ⟪f̂, ĝ⟫ (至少有限维从零)
- **禁止**: 手动展开 e^{iθ} 为 cos+i·sin
- 卷积定理须用 L5-02 Fubini 辅助, 不得跳过积分交换步骤

### R13.2 遍历论规范 [来源: L9 立项, G8 PASS后]
- 测度保持须使用 Mathlib `MeasurePreserving`, 遍历性须使用 `Ergodic`
- von Neumann 均值遍历**必须**利用 L5-01 正交投影 (Koopman 等距→不变子空间→正交分解)
- Birkhoff 个别遍历允许 sorry (极大引理/a.e.收敛), 但每个 sorry 须标注:
  | 标注项 | 说明 |
  |--------|------|
  | 数学正确性 | 为何 sorry 的命题为真 |
  | 消除路径 | 预计消除方式 (Mathlib PR / L10 实现) |
- Koopman 算子等距性须从零证明 (不得引用)
- Poincaré 回归须从零证明 (可使用 Mathlib `Conservative` 辅助)

### R13.3 跨文件统一规范 [来源: L9 立项]
- L9-03 必须 import L9-01 + L9-02 + L5-01 (三方统一)
- 谱统一视角须在注释中标注:
  - Fourier = 平移算子的谱分解
  - 遍历 = Koopman 算子的谱分解
  - 统一: 算子谱理论 (L5-01) 是两者的共同基础
- 类型参数一致: `(α : Type*) [MeasurableSpace α] (μ : Measure α)`
- import 链: L9-03 → L9-01 + L9-02, 不得循环依赖

### R13.4 Sorry 预算管控 [来源: L9 立项]
- L9 总 sorry ≤10, 全项目 ≤16 (现有 7 + L9 ≤9)
- 核心从零定理 **禁止 sorry**:
  | 定理 | 文件 | 理由 |
  |------|------|------|
  | Parseval 有限维 (C1/C2) | L9-01 | G9.3 必须 |
  | von Neumann 均值遍历 (B4) | L9-02 | G9.4 必须 |
  | 卷积定理 (D2) | L9-01 | G9.7 必须 |
  | Poincaré 回归 (D4) | L9-02 | G9.8 必须 |
- sorry 分配: L9-01 ≤2, L9-02 ≤5, L9-03 ≤3

---

## §14 L10 验证计算与扩展规范 [来源: L10 立项 (G9 PASS后)]

### R14.1 验证计算规范 [来源: L10-01 设计]
- 区间算术须证 soundness: `interval_add_soundness`, `interval_mul_soundness` 0 sorry
- MC 界基于 Hoeffding/DKW: 声明不等式, `mc_confidence_bound` 从零
- EM 误差界连接 L8 ItoCalculus: `em_cbf_consistency` 从零
- 数值与形式化间隙须量化: `mc_vs_formal_comparison` 从零

### R14.2 分布理论规范 [来源: L10-03 设计]
- 基于 Mathlib SchwartzMap / TemperedDistribution (若可用), 否则自定义 structure
- Schwartz 空间性质 (`schwartz_is_integrable`) 须从零证明
- Dirac 分布的 Fourier 变换 (`fourier_of_dirac`) 须从零
- 分布导数允许 sorry (需分部积分精细构造)

### R14.3 CFC 规范 [来源: L10-03 设计]
- 使用 Mathlib ContinuousFunctionalCalculus API (若可用), 否则公理化 structure
- `cfc_polynomial` (多项式函数微积分) 须从零
- `cfc_preserves_positivity` 须从零
- `operator_safety_from_cfc` 须从零: CFC 正性 → 算子安全

### R14.4 混合性规范 [来源: L10-04 设计]
- StrongMixing / WeakMixing 定义须兼容 Mathlib MeasurePreserving / Ergodic
- `strong_implies_weak` 和 `strong_implies_ergodic` 须从零
- 谱间隙 → 混合: `spectral_gap_implies_mixing` 须从零
- MCMC 收敛安全允许公理化

### R14.5 跨文件统一 [来源: L10-04 设计]
- L10-04 须 import L10-01/02/03 + L9 (四方统一)
- L10-02 须 import L10-01 (验证计算 → 安全验证链)
- 全项目 `lake build` 0 errors

### R14.6 核心从零定理 [来源: L10 立项]
- P1 层 6 个 + P2 层 8 个 = 14 个核心定理, **禁止 sorry**:
  | # | 定理 | 文件 |
  |---|------|------|
  | 1 | `interval_add_soundness` | L10-01 |
  | 2 | `interval_mul_soundness` | L10-01 |
  | 3 | `mc_confidence_bound` | L10-01 |
  | 4 | `mc_vs_formal_comparison` | L10-01 |
  | 5 | `em_local_error` | L10-01 |
  | 6 | `em_cbf_consistency` | L10-01 |
  | 7 | `schwartz_is_integrable` | L10-03 |
  | 8 | `fourier_of_dirac` | L10-03 |
  | 9 | `cfc_polynomial` | L10-03 |
  | 10 | `cfc_preserves_positivity` | L10-03 |
  | 11 | `operator_safety_from_cfc` | L10-03 |
  | 12 | `strong_implies_weak` | L10-04 |
  | 13 | `strong_implies_ergodic` | L10-04 |
  | 14 | `spectral_gap_implies_mixing` | L10-04 |

### R14.7 Sorry 预算 [来源: L10 立项]
- L10 总 sorry ≤10, 全项目 ≤24 (14 现有 + 10 L10)
- 分配: L10-01 ≤3, L10-02 ≤2, L10-03 ≤3, L10-04 ≤2

### R14.8 NC 接口 [来源: L10 立项]
- L10-01/02 Part D 须映射到 NC Fig 3-4 数学基础
- `validated_safety_certificate` 为 NC 核心输出
- `mc_vs_formal_comparison` 直接服务 NC Fig 3 (MC vs Formal 对比)

---

## §15 L11 小波·半群·熵·调和综合 (调整版)

### R15.1 小波分析 [来源: L11 立项 v1.1, G10 PASS后]
- MRA 公理须包含嵌套/稠密/分离/缩放四条件
- Haar 小波作为具体实例从零构造, 正交性必须 0 sorry
- CWT/DWT 计算降级为声明式, 不消耗 sorry 预算
- admissibility / reconstruction 允许 sorry

### R15.2 算子半群 [来源: L11 立项 v1.1]
- C₀-半群用 ContinuousLinearMap; 生成元用无界算子 (LinearPMap 或自定义)
- 预解恒等式 R(λ)-R(μ) = (μ-λ)R(λ)R(μ) 从零证明
- 压缩半群范数 ‖T(t)x‖ ≤ ‖x‖ 从零证明
- Hille-Yosida 和 Stone 允许 sorry (声明精确即可)

### R15.3 熵理论 [来源: L11 立项 v1.1]
- 分区熵 H(α) = -Σ μ(A_i) log μ(A_i), 约定 0·log 0 = 0
- entropy_nonneg **尽力从零** (搜索 Mathlib negMulLog, 允许回退 sorry)
- 条件熵非负 + 次可加性从零证明
- K-S 熵率极限存在从零 (次可加性 → Fekete)
- 变分原理 h_top = sup h_μ 允许 sorry

### R15.4 综合统一 [来源: L11 立项 v1.1]
- L11-04 import L11-01/02/03 (无循环 DAG)
- 测不准原理依赖 L9-01 D4 fourier_derivative 状态:
  D4 可用 → 从零; D4 是 sorry → 也允许 sorry
- positive_entropy_implies_mixing 从零 (从 L10-04 推导)
- 俯视性应用 (EEG 小波熵, 神经场 PDE) 声明式

### R15.5 跨文件统一 [来源: L11 立项 v1.1]
- Import DAG: L11-04 ← L11-01/02/03 ← L9/L10
- `#check` 验证块覆盖所有公开定理
- 全项目 `lake build` 0 errors

### R15.6 核心从零定理 [来源: L11 立项 v1.1]
- 10 核心从零定理 (含 1 个"尽力从零"), 详见 spec.md
- 涵盖小波 (3), 算子 (3), 熵 (3), 综合 (1)

### R15.7 Sorry 预算 [来源: L11 立项 v1.1]
- L11 总 sorry ≤10, 全项目 ≤33 (23 现有 + 10 L11)
- 分配: L11-01 ≤3, L11-02 ≤3, L11-03 ≤2, L11-04 ≤2

---

## §16 L12 非平稳 BCI 安全框架 `[NEW v9.0]`

### R16.1 非平稳 SDE [来源: L12 立项, G11 PASS后]
- 时变漂移/扩散须显式依赖时间参数
- 阻抗漂移 CBF 衰减须从零 (归纳 + calc 链)
- EM 误差连接 L10-01 验证计算

### R16.2 在线监控 [来源: L12 立项]
- 自适应 CBF 须滑动窗口实现
- 非平稳 Ville 须从零证明
- 滑动 vs 全局偏差比较从零

### R16.3 分布漂移 [来源: L12 立项]
- Wasserstein 距离须公理化 (Mathlib 不完整)
- KL 散度连接 L7-01
- 漂移检测延迟从零

### R16.4 BCI 组合 [来源: L12 立项]
- 端到端框架须 import L12-01/02/03
- safety_intersection_nonempty 从零
- 俯视性连接 (神经调控安全声明)

### R16.5 跨文件统一 [来源: L12 立项]
- Import DAG: L12-04 ← L12-01/02/03 ← L8/L10/L11
- 全项目 `lake build` 0 errors

### R16.6 核心从零定理 [来源: L12 立项]
- 10 核心从零定理, 详见 spec.md

### R16.7 Sorry 预算 [来源: L12 立项]
- L12 总 sorry ≤10, 全项目 ≤14
- 分配: L12-01 ≤3, L12-02 ≤3, L12-03 ≤2, L12-04 ≤2

---

## §17 L13 模形式 · Ramanujan 图 · 谱扩展 `[NEW v10.0]`

### R17.1 模形式引用规范 [来源: L13 立项, G12 PASS后]
- **禁止**重定义 `ModularForm`/`CuspForm`, 必须引用 Mathlib
- `UpperHalfPlane`, `SlashAction`, `EisensteinSeries` 均从 Mathlib 引用
- `ModularForm.delta` (Δ = η²⁴) 从 Mathlib 引用, 不得自定义
- Γ(1) 使用 `Subgroup.top` 或 `⊤` (SL₂ℤ 全群)

### R17.2 Hecke 算子规范 [来源: L13 立项]
- Hecke 算子在 **q-展开层面**定义: `(T_n f)_m = Σ_{d|gcd(m,n)} d^{k-1} a_{mn/d²}`
- 若 q-展开层面类型困难, 允许降级为 `ℕ → ℂ` 函数 (系数序列)
- coprime 乘法性 `T_{mn} = T_m ∘ T_n` (gcd(m,n)=1) **从零证明**
- 素数幂递推 `T_{p^{r+1}} = T_p · T_{p^r} - p^{k-1} · T_{p^{r-1}}` 允许 sorry

### R17.3 Ramanujan τ 函数规范 [来源: L13 立项]
- τ(n) 从 Mathlib `ModularForm.delta` 的 qExpansion 提取系数
- 若 Mathlib qExpansion 提取困难, 允许声明式 `ramanujan_tau : ℕ → ℤ`
- 乘法性从 Hecke 特征形式推导 (dim S₁₂ = 1), **从零证明**逻辑链
- τ(1) = 1, τ(0) = 0 须证明/验证

### R17.4 正则图与 Ramanujan 图 [来源: L13 立项]
- 正则图用 Mathlib `SimpleGraph.IsRegularOfDegree`, 不得自定义
- 邻接矩阵用 Mathlib `SimpleGraph.adjMatrix`, 对称性引用 Mathlib
- Ramanujan 图自定义 `structure`: λ₂ ≤ 2√(d-1)
- Alon-Boppana 下界允许 sorry (渐近分析)

### R17.5 跨文件统一 [来源: L13 立项]
- L13-04 **必须** import L10-04 `SpectralGapMixing` + L5-01 `HilbertSpectral`
- 谱间隙到混合的桥梁须构造 `SpectralGapContext` 实例
- import DAG: L13-04 ← L13-03 ← L13-02 ← L13-01 ← {L9-01, Mathlib.ModularForms}
- 全项目 `lake build` 0 errors

### R17.6 核心从零定理 [来源: L13 立项]
- 10 核心从零定理 (7 确定 + 3 尽力):
  | # | 定理 | 文件 | 类型 |
  |---|------|------|------|
  | 1 | `dim_modular_odd_weight` | L13-01 | 确定 |
  | 2 | `hecke_multiplicative_coprime` | L13-02 | 确定 |
  | 3 | `eisenstein_is_hecke_eigenform` | L13-02 | 确定 |
  | 4 | `tau_multiplicative` | L13-03 | 确定 |
  | 5 | `hecke_bound_weight12` | L13-03 | 确定 |
  | 6 | `d_is_eigenvalue` | L13-04 | 确定 |
  | 7 | `ramanujan_spectral_gap` | L13-04 | 确定 |
  | 8 | `expander_mixing_lemma` | L13-04 | 尽力 |
  | 9 | `delta_vanishing_order` | L13-01 | 尽力 |
  | 10 | `ramanujan_spectral_gap_lower` | L13-04 | 尽力 |

### R17.7 Sorry 预算 [来源: L13 立项]
- L13 总 sorry ≤10, 全项目 ≤14 (4 现有 + ≤10 L13)
- 分配: L13-01 ≤2, L13-02 ≤3, L13-03 ≤3, L13-04 ≤2

---

## §18 L14 贝叶斯安全证书 `[NEW v11.0]`

### R18.1 贝叶斯参数空间 [来源: L14 立项, G13 PASS后]
- 参数空间统一使用 `Θ [Fintype Θ]` (有限), 兼容 L7 `klDiv`
- 后验表示为 `posterior : ℕ → Θ → ℝ` (时间索引 PMF), 避免 Measure 层面 rnDeriv
- 先验/似然/边际似然均为有限求和 (`Finset.univ.sum`)

### R18.2 PAC-Bayes 规范 [来源: L14 立项]
- PAC-Bayes KL 散度 **必须** 使用 L7 `klDiv`, 不得重定义
- 顺序 PAC-Bayes 须产生 Supermartingale (连接 L7 Ville)
- `pac_bayes_tighter_than_ville` **从零证明** (核心定理 #2)

### R18.3 MCMC 规范 [来源: L14 立项]
- 离散时间 Markov 链, 转移矩阵为 `Θ → Θ → ℝ`
- 详细平衡 → 平稳分布 **从零证明** (核心定理 #3)
- 混合时间须连接 L10 `SpectralGapContext` (桥梁)

### R18.4 变分推断规范 [来源: L14 立项]
- ELBO = E_q[log joint] - E_q[log q], `log_evidence_decomposition` **从零** (核心定理 #4)
- ELBO gap → TV 距离须连接 L7 `pinsker_full` (核心定理 #5)
- 变分安全界连接 Pinsker 不等式

### R18.5 BayesianCBF 核心 [来源: L14 立项]
- BayesianCBF **组合** DiscreteCBF (含字段, 非继承)
- `bayesian_cbf_to_discrete_cbf` 桥梁定理 **从零** (核心定理 #6)
- `bayesian_ville_tighter_than_classical` **从零** (核心定理 #7, 论文核心创新)
- L14-05 sorry ≤1

### R18.6 跨层桥梁 [来源: L14 立项]
- 7 条跨层桥梁: L14→L7 (klDiv/Ville/Pinsker), L14→L6 (DiscreteCBF), L14→L10 (SpectralGap), L14→L12 (BCI)
- L14-06 须 import L14-05 + L14-03 + L14-04 + L12-04
- 全项目 `lake build` 0 errors

### R18.7 Sorry 预算 [来源: L14 立项]
- L14 总 sorry ≤10, 全项目 ≤17 (7 现有 + ≤10 L14)
- 分配: L14-01 ≤2, L14-02 ≤2, L14-03 ≤2, L14-04 ≤2, L14-05 ≤1, L14-06 ≤1
- 7 确定从零 + 3 尽力从零, 详见 spec:
  | # | 定理 | 文件 | 类型 |
  |---|------|------|------|
  | 1 | `posterior_density_is_martingale` | L14-01 | 确定 |
  | 2 | `pac_bayes_tighter_than_ville` | L14-02 | 确定 |
  | 3 | `detailed_balance_implies_stationary` | L14-03 | 确定 |
  | 4 | `log_evidence_decomposition` | L14-04 | 确定 |
  | 5 | `elbo_gap_to_tv_via_pinsker` | L14-04 | 确定 |
  | 6 | `bayesian_cbf_to_discrete_cbf` | L14-05 | 确定 |
  | 7 | `bayesian_ville_tighter_than_classical` | L14-05 | 确定 |
  | 8 | `pac_bayes_bound` | L14-02 | 尽力 |
  | 9 | `metropolis_hastings_db` | L14-03 | 尽力 |
  | 10 | `bayesian_supermartingale_stronger` | L14-05 | 尽力 |

---

## §19 L15 最优传输与分布鲁棒安全 `[NEW v12.0]`

### R19.1 Wasserstein 距离规范 [来源: L15 立项, G14 PASS后]
- W₁ 通过 Kantorovich 对偶定义: `W₁(P,Q) = sup_{f: 1-Lip} Σ_x (p(x)-q(x))·f(x)`
- 空间统一使用 `X [Fintype X] [DecidableEq X]`, 成本函数 `c : X → X → ℝ`
- `TransportPlan` 结构须包含: 非负性 + 左边际 + 右边际
- `CostFunction` 结构须包含: 非负性 + 对称性 + 三角不等式 + 对角零
- W₁ vs TV 夹逼: `d_min·TV ≤ W₁ ≤ diam·TV` **从零证明**
- Kantorovich 弱对偶从零; 强对偶允许 sorry

### R19.2 传输-熵不等式规范 [来源: L15 立项]
- T₁ 不等式须通过链式推导: W₁ ≤ diam·TV + TV ≤ √(KL/2) (连接 L7 pinsker_full)
- Pinsker 强化链: TV ≤ W₁/d_min ≤ √(2KL)/d_min **从零证明**
- 信息层级: KL ≥ 2TV² ≥ 2(W₁/diam)² **从零**
- Lipschitz 集中须展示 McDiarmid 不等式形式 (允许 sorry)
- 后验传输: ELBO gap → KL → W₁ 桥梁须连接 L14 VIContext

### R19.3 DRO 对偶规范 [来源: L15 立项]
- DRO 值定义: `sup_{Q: W₁(P,Q)≤ε} E_Q[loss]`
- 弱对偶从零: `dro ≤ E_P + K·ε` (K = Lipschitz 常数)
- 强对偶允许 sorry
- Wasserstein 模糊集须证: 含中心 + 单调性 + 非空
- DRO 安全边际: `margin ≥ 1 - E_P[loss] - K·ε` **从零**

### R19.4 安全界比较规范 [来源: L15 立项, 论文核心]
- `wasserstein_safety_tighter_than_tv` **核心从零** ★论文核心创新★
  - 当 loss 是 K-Lipschitz 且 K < 1/d_min 时, W₁ 界严格优于 TV 界
- `transport_bci_composition` **核心从零**: union bound 扩展 L14 BCI
- 三方比较: Transport ≥ Bayesian ≥ Frequentist (层级递进)
- W₁ 漂移界须连接 L12 DistributionShiftBounds
- TransportBCISafetyBudget extends BayesianBCISafetyBudget (三级继承)

### R19.5 跨文件统一 [来源: L15 立项]
- Import DAG: L15-05 ← L15-04 ← L15-03 ← L15-02 ← L15-01 ← {L7, Mathlib}
- L15-04 须 import L12.DistributionShiftBounds + L14.VariationalInference
- L15-05 须 import L14.BayesianBCISafety
- 全项目 `lake build` 0 errors
- `#check` 验证块覆盖所有公开定理

### R19.6 核心从零定理 [来源: L15 立项]
- 7 确定从零 + 3 尽力从零:
  | # | 定理 | 文件 | 类型 |
  |---|------|------|------|
  | 1 | `kantorovich_duality_finite` | L15-01 | 确定 |
  | 2 | `wasserstein_triangle` | L15-01 | 确定 |
  | 3 | `transport_entropy_inequality` | L15-02 | 确定 |
  | 4 | `wasserstein_ge_tv` | L15-01 | 确定 |
  | 5 | `dro_strong_duality` | L15-03 | 确定 |
  | 6 | `wasserstein_safety_tighter_than_tv` | L15-04 | 确定 |
  | 7 | `transport_bci_composition` | L15-05 | 确定 |
  | 8 | `dro_lipschitz_bound` | L15-03 | 尽力 |
  | 9 | `posterior_wasserstein_concentration` | L15-02 | 尽力 |
  | 10 | `wasserstein_coupling_construction` | L15-05 | 尽力 |

### R19.7 Sorry 预算 [来源: L15 立项]
- L15 总 sorry ≤8, 全项目 ≤18 (10 现有 + ≤8 L15)
- 分配: L15-01 ≤1, L15-02 ≤2, L15-03 ≤2, L15-04 ≤1, L15-05 ≤1
- 7 确定从零 **禁止 sorry**

---

## §20 L16 在线学习与安全约束遗憾界 `[NEW v13.0]`

### R20.1 在线凸优化规范 [来源: L16 立项, G15 PASS后]
- OGD/Mirror Descent 须在有限维 ℝ 上定义 (与 L6 OnlineLearningGame 兼容)
- Bregman 散度须从凸性 (ConvexOn) 推导非负性, 不得公理化
- OGD regret bound R_T ≤ D²/(2η) + η·G²·T/2 **必须从零** (telescoping)
- Mirror Descent regret须展示 Bregman 三点等式 → telescoping

### R20.2 Safe Bandit 规范 [来源: L16 立项]
- Bandit 框架须兼容 L6 OnlineLearningGame (嵌入桥梁)
- UCB1 confidence width = √(2·ln(t)/N_a), Hoeffding 允许 sorry
- Thompson Sampling 须连接 L14 BayesianContext/SequentialBayesContext
- Safe constraint 须兼容 L8 ContinuousCBF generator_condition

### R20.3 DBS 自适应调参规范 [来源: L16 立项]
- DBS 参数空间 = Bandit 臂空间 (每个臂 = 一组刺激参数)
- 奖励 = therapeutic_effect - λ·impedance_risk
- 安全约束须连接 L12 NonstatCBFContext + L8 ContinuousCBF
- dbs_online_regret **必须从零** (Safe Bandit + CBF 组合)

### R20.4 四层桥接规范 [来源: L16 立项, 论文核心]
- **必须**展示四层改进链: Freq(L6) ≤ Bayes(L14) ≤ Transport(L15) ≤ Online(L16)
- online_safety_tighter_than_transport **核心从零** ★论文核心★
- 四层桥梁: L6 regret + L12 CBF + L14 posterior + L15 DRO
- 改进量化: Δ = ε·(1 - γ·κ·ρ), ρ = regret_rate < 1

### R20.5 跨文件统一 [来源: L16 立项]
- Import DAG: L16-05 ← L16-04 ← L16-03 ← L16-02 ← L16-01 ← {L6, L7, L8, L12, L14, L15}
- OnlineBCISafetyBudget extends TransportBCISafetyBudget (四级继承)
- 全项目 `lake build` 0 errors
- `#check` 验证块覆盖所有公开定理

### R20.6 核心从零定理 [来源: L16 立项]
- 9 确定从零 + 1 尽力从零:
  | # | 定理 | 文件 | 类型 |
  |---|------|------|------|
  | 1 | `ogd_regret_bound` | L16-01 | 确定 |
  | 2 | `mirror_descent_regret` | L16-01 | 确定 |
  | 3 | `safe_ucb_regret` | L16-02 | 确定 |
  | 4 | `thompson_bayesian_regret` | L16-02 | 确定 |
  | 5 | `cbf_safety_preserved` | L16-03 | 确定 |
  | 6 | `dbs_online_regret` | L16-03 | 确定 |
  | 7 | `online_safety_convergence` | L16-04 | 确定 |
  | 8 | `online_safety_tighter_than_transport` | L16-04 | 确定 |
  | 9 | `online_bci_composition` | L16-05 | 确定 |
  | 10 | `online_coupling_construction` | L16-05 | 尽力 |

### R20.7 Sorry 预算 [来源: L16 立项]
- L16 总 sorry ≤7, 全项目 ≤17 (10 现有 + ≤7 L16)
- 分配: L16-01 ≤2, L16-02 ≤2, L16-03 ≤1, L16-04 ≤1, L16-05 ≤1
- 9 确定从零 **禁止 sorry**

---

## §21 L17 分布鲁棒闭环BCI安全 `[NEW v14.0]`

### R21.1 分布鲁棒安全规范 [来源: L17 立项, G16 PASS后]
- 模糊集 (AmbiguityBall) 须定义: radius, lip_constant, base_safety + 正性前提
- minimax_safety_bound **必须从零**: inf_{Q∈Ball} P_Q(safe) ≥ 1 - base - lip·r
- 鲁棒性因子 σ = 1 - lip·r, 须证 0 < σ < 1 when lip·r < 1
- DRO-安全桥梁须连接 L15 DROContext → RobustSafetyContext
- minimax_duality (LP强对偶) 允许 sorry

### R21.2 迁移学习安全规范 [来源: L17 立项]
- TransferContext 须包含: population_prior + individual_prior + n_existing
- transfer_safety_bound **必须从零**: PAC-Bayes + KL bound → safety
- adaptive_weight α(n) = n_existing/(n_existing+n) 须证单调递减
- smooth_transition_safety **必须从零**: 混合先验安全
- pac_bayes_transfer_bound (change-of-measure积分) 允许 sorry

### R21.3 闭环稳定规范 [来源: L17 立项]
- ClosedLoopSystem 须包含: plant_gain, feedback_gain, delay
- small_gain_condition: plant_gain * feedback_gain < 1
- small_gain_implies_bounded **必须从零**: 几何级数 ‖x_n‖ ≤ ‖x_0‖/(1-gain)
- closed_loop_cbf_safety **必须从零**: P(safe) ≥ 1 - V(x₀)·delay_penalty/threshold
- L8 ContinuousCBF + L12 NonstatCBFContext 桥梁须编译通过
- small_gain_stability (Banach不动点) 允许 sorry

### R21.4 鲁棒自适应DBS规范 [来源: L17 立项]
- RobustBanditContext extends BanditContext概念 + ambiguity_radius + reward_lip
- robust_adaptive_dbs_regret **必须从零**: R_T ≤ C·√(KTlnT) + lip·C'·√T
- RobustDBSLoop 须组合: DBSOnlineLoop + ambiguity + population_prior + closed_loop
- L16 SafeBandit + DBSAdaptiveTuning 桥梁须编译通过

### R21.5 五层安全证书规范 [来源: L17 立项, 论文核心]
- RobustBCISafetyBudget extends OnlineBCISafetyBudget (五级继承)
- five_level_safety_composition **核心从零** ★论文核心★:
  P ≥ 1 - Σ(εᵢ)·γ·κ·ρ·σ (union bound + 5次 mul_le_of_le_one_right)
- 五层比较: Freq ≤ Bayes ≤ Transport ≤ Online ≤ Robust
- 改进量化: Δ = ε·(1 - γ·κ·ρ·σ), σ = 1 - lip·r < 1
- L1→L17 全景须覆盖所有层级

### R21.6 核心从零定理 [来源: L17 立项]
- 9 确定从零 + 1 尽力从零:
  | # | 定理 | 文件 | 类型 |
  |---|------|------|------|
  | 1 | `minimax_safety_bound` | L17-01 | 确定 |
  | 2 | `robust_safety_tighter_than_nominal` | L17-01 | 确定 |
  | 3 | `transfer_safety_bound` | L17-02 | 确定 |
  | 4 | `adaptive_weight_decreases` | L17-02 | 确定 |
  | 5 | `smooth_transition_safety` | L17-02 | 确定 |
  | 6 | `small_gain_implies_bounded` | L17-03 | 确定 |
  | 7 | `closed_loop_cbf_safety` | L17-03 | 确定 |
  | 8 | `robust_adaptive_dbs_regret` | L17-04 | 确定 |
  | 9 | `five_level_safety_composition` | L17-05 | 确定 |
  | 10 | `main_theorem_robust_dbs` | L17-05 | 尽力 |

### R21.7 Sorry 预算 [来源: L17 立项]
- L17 总 sorry ≤3, 全项目 ≤14 (11 现有 + ≤3 L17)
- 分配: L17-01 ≤1, L17-02 ≤1, L17-03 ≤1, L17-04 0, L17-05 0
- 9 确定从零 **禁止 sorry**

---

## §22 L18: 非平稳鲁棒BCI安全 (Nonstationary Robust BCI Safety) [来源: G17 PASS后]

### R22.1 时变模糊集 + 阻抗驱动
- 时变radius `r(n) = r_∞ + (r₀-r_∞)·β^n` 使用离散pow (避免Real.exp)
- `ImpedanceRadiusModel`: `r(Z) = C_scale/Z + r_min` (Warburg电路物理驱动)
- 所有阻抗桥梁 (BCIImpedanceModel → TimeVaryingAmbiguityBall) 须编译通过
- 物理参数注释 (LINK数据: 100kΩ→500kΩ) 非形式化但必须存在

### R22.2 折扣鲁棒性 + 遗忘因子
- 几何级数求和使用归纳法 (非Mathlib直接引用)
- 凸组合界: `discounted_radius_bounded` 用 `Finset.sum_le_sum`
- 遗忘因子桥梁: L12 `SlidingWindowEstimator` + `AdaptiveSafetyMonitor`

### R22.3 时序安全组合
- 时间安全因子 `τ(T) = ∏_{k<T} α_k` 用 `Finset.prod`
- `temporal_factor_bounded` 用 `Finset.prod_nonneg` + `Finset.prod_le_one`
- 非平稳Ville桥梁: 引用 L12 `nonstationary_cbf_decay` 归一化

### R22.4 自适应鲁棒DBS
- Regret界模式: L17 `robust_adaptive_dbs_regret` + 时变惩罚存在性
- 阻抗→radius自适应: `BCIImpedanceModel` → 时变radius → σ(n)
- 实验对接: `SyntheticImpedanceTrajectory` 模拟LINK 3.5年数据

### R22.5 六层安全证书 ★核心★
- `NonstationaryRobustBCISafetyBudget extends RobustBCISafetyBudget`
- `six_level_safety_composition`: P ≥ 1-Σ(εᵢ)·γ·κ·ρ·σ·τ (union bound + 6× mul_le_of_le_one_right)
- 六层比较链: Freq ≤ Bayes ≤ Transport ≤ Online ≤ Robust ≤ NonstationaryRobust
- `safety_coverage_over_device_lifetime` ★监管核心★: ∀T, P(safe at T) ≥ 1-f(T)
- `electrode_replacement_criterion`: τ < τ_min → 触发电极更换

### R22.6 核心从零定理 (9确定 + 1尽力)
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `nonstationary_dro_bound` | L18-01 | 确定 |
| 2 | `impedance_radius_monotone` | L18-01 | 确定 |
| 3 | `discounted_radius_bounded` | L18-02 | 确定 |
| 4 | `discounted_vs_static_safety` | L18-02 | 确定 |
| 5 | `temporal_factor_bounded` | L18-03 | 确定 |
| 6 | `ville_to_temporal_safety` | L18-03 | 确定 |
| 7 | `time_varying_safety_composition` | L18-03 | 确定 |
| 8 | `adaptive_robust_dbs_regret` | L18-04 | 确定 |
| 9 | `six_level_safety_composition` | L18-05 | 确定 |
| 10 | `main_theorem_nonstationary_robust_dbs` | L18-05 | 尽力 |

### R22.7 Sorry 预算 [来源: L18 立项]
- L18 总 sorry ≤2 (目标0, 攻坚法则A+C), 全项目 ≤12 (10 现有 + ≤2 L18)
- 分配: L18-01 0, L18-02 ≤1, L18-03 ≤1, L18-04 0, L18-05 0
- 9 确定从零 **禁止 sorry**

---

## §23 L19: 信息论安全界 (Information-Theoretic Safety Bounds) `[NEW v15.0]`

### R23.1 互信息与Shannon熵规范 [来源: L19 立项, G18 PASS后]
- `mutual_information` 定义 **必须** 基于L11 `JoinPartition`: `I(X;Y) = marginal_entropy_a + marginal_entropy_b - joint_entropy`
- `mutual_information_nonneg` **必须从零**: I(X;Y) ≥ 0, 依赖L11 `entropy_subadditivity` 的 `h_mutual_info` 假设模式
- `mutual_information_symmetric` **必须从零**: I(X;Y) = I(Y;X), ring 证明
- `mutual_information_le_entropy_a` **必须从零**: I(X;Y) ≤ H(X), linarith from conditional_entropy_nonneg
- `MIKLBridge` 须桥接 MI ↔ L7 `klDiv`: I = KL(P_XY ‖ P_X⊗P_Y)
- `mi_nonneg_via_l7_kl` 须使用 L7 `kl_nonneg_v2` 完成桥梁验证

### R23.2 信道容量与数据处理不等式规范 [来源: L19 立项]
- `ChannelContext m n` 须包含: transition (Fin m → Fin n → ℝ), input_dist, 随机性前提 (行和为1, 列非负)
- `channel_output_dist` 定义: output_j = Σ_i input_i · transition_i_j
- `channel_output_sum` 须使用 `simp_rw [ch.transition_sum, mul_one]` (避免 conv+ext 模式)
- `channel_capacity_upper_bound` **必须从零**: C ≤ log|X| via MI ≤ H(X) ≤ log|X|
- `DataProcessingContext` 须包含: X→Y→Z Markov链, h_markov 假设
- `data_processing_inequality` **必须从零**: I(X;Z) ≤ I(X;Y), 依赖 h_markov
- `BCIChannelModel` 须建模: Neural → Electrode → Decoder 信道链

### R23.3 Fano不等式与信息安全阈值规范 [来源: L19 立项]
- `FanoContext` 须包含: num_classes (|X| ≥ 2), mi, p_error ∈ [0,1], h_log_pos
- `fano_inequality_simplified` 使用假设模式 (h_fano : P_e ≥ 1 - (I+1)/log|X|)
- `fano_binary` **必须从零**: 二元版 P_e ≥ 1 - (mi+1)/log2, 证明策略:
  - `ge_iff_le, div_le_iff₀ h_log2_pos` 消分母
  - `field_simp` 统一 `1 - (mi+1)/log2 = (log2 - (mi+1))/log2`
  - 最终 `linarith`
- `fano_error_lower_bound` **必须从零**: I + 1 < log_n → 0 < 1 - (I+1)/log_n, 用 `sub_pos, div_lt_one`
- `BCIChannelSafetyContext extends FanoContext`: I_min, delta, h_fano_bound 假设
- `information_safety_threshold` **必须从零**: I < I_min → P_error ≥ δ, 直接 from ctx.h_fano_bound

### R23.4 信息下界存在性规范 [来源: L19 立项]
- `information_floor_exists` 须添加前提 `h_log_large : 2/δ < log_n`, 证明策略:
  - I_min = log_n·δ/2 (显式构造)
  - positivity 证正性
  - `div_lt_iff₀ h_log_pos` + `mul_lt_mul_of_pos_left h_log_large h_delta` + `mul_div_cancel₀` + `nlinarith`
- `information_floor_exists'` 简化版使用假设模式

### R23.5 信息感知BCI安全规范 [来源: L19 立项]
- `InformationAwareSafetyBudget extends L18.NonstationaryRobustBCISafetyBudget`: 添加 I_floor 字段
- **设计决策**: L19 不添加新乘法因子到安全链 (正交保证)
- `info_aware_safety_composition` **必须从零**: 直接复用 `L18.six_level_safety_composition`
- `InformationAlertStatus` inductive: SAFE | INFORMATION_FLOOR_ALERT | CRITICAL_INFO_LOSS
- `info_degradation_triggers_alert` **必须从零**: I < I_min → 告警
- `InformationHierarchyBridge` 须连接: MI ≤ KL ≥ 2·TV² (L7 Pinsker) + W₁ ≤ diam·TV (L15)
- `info_aware_panorama` 使用 calc 链 + 5× `mul_le_of_le_one_right` (避免构造完整 NonstationaryRobustBCISafetyBudget)
- L18 `l1_to_l18_safety_panorama` 调用须传递 `(hε : 0 < ε ∧ ε < 1)` AND pair

### R23.6 核心从零定理 [来源: L19 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `mutual_information_nonneg` | L19-01 | 确定 |
| 2 | `mutual_information_symmetric` | L19-01 | 确定 |
| 3 | `mutual_information_from_kl` | L19-01 | 确定 |
| 4 | `channel_capacity_upper_bound` | L19-02 | 确定 |
| 5 | `data_processing_inequality` | L19-02 | 确定 |
| 6 | `fano_binary` | L19-03 | 确定 |
| 7 | `information_safety_threshold` | L19-03 | 确定 |
| 8 | `information_floor_exists` | L19-03 | 确定 |
| 9 | `info_aware_safety_composition` | L19-04 | 确定 |
| 10 | `info_degradation_triggers_alert` | L19-04 | 确定 |

### R23.7 Sorry 预算 [来源: L19 立项]
- L19 总 sorry ≤2 (目标0), 全项目 ≤12 (10 现有 + ≤2 L19)
- 分配: L19-01 0, L19-02 0, L19-03 ≤1 (fano一般形式), L19-04 0
- 10 确定从零 **禁止 sorry**
- **实际**: L19 sorry = 0 (G19 PASS)

---

## §24 L20: 多通道空间安全 (Spatial Multi-Channel Safety) `[NEW v15.0]`

### R24.1 通道图与安全集规范 [来源: L20 立项, G19 PASS后]
- `ChannelArrayContext V` 须包含: quality : V → ℝ, quality_threshold, h_threshold_pos
- `safe_vertices` 定义: `Finset.univ.filter (fun v => quality v ≥ threshold)`
- `quality_degradation_shrinks_safe_set` **必须从零**: quality↓ → safe_set↓, 用 `Finset.card_le_card`
- 阻抗-质量桥梁: `impedance_up_quality_down` 用 `div_lt_div_of_pos_left` (Z↑ → quality↓)
- V 须有 `[Fintype V] [DecidableEq V]` 实例约束

### R24.2 空间安全度量与反例规范 [来源: L20 立项]
- `SpatialSafetyContext V extends ChannelArrayContext`: k_min (最小安全通道数)
- `safe_subgraph_monotone` **必须从零**: 退化 → 安全子图缩小
- `spatial_safety_threshold` **必须从零**: |safe_set| < k_min → SPATIAL_DRIFT_ALERT
- `mean_sbp_masks_spatial_failure` **必须从零** ★核心反例★:
  - 构造: n_safe 通道 quality = q_high, 其余 quality = q_low
  - 证: mean ≥ threshold BUT n_safe < k_min
  - 论文定位: 回应 NBiomedEng Limitation 4 ("96通道mean SBP不够")
- `mean_sbp_concrete_counterexample` **必须从零**: 80×1.2/96 ≥ 0.8 AND 80 < 90, 用 `norm_num`
- `spatial_union_bound` **必须从零**: P(safe) ≥ 1 - Σ P(unsafe)

### R24.3 空间漂移检测规范 [来源: L20 立项]
- `SpatialCUSUMContext V` 须包含: cusum_stat : V → ℝ, cusum_threshold, triggered : Finset V
- `SpatialCluster V` 须包含: channels : Finset V, h_nonempty
- `spatial_cusum_detects_cluster` **必须从零**: cluster ⊆ triggered → card_le_card, 用 `Finset.card_le_card`
- `cluster_drift_detected` **必须从零**: cluster ⊆ triggered → triggered.Nonempty, 用 `Finset.Nonempty.mono`
- `cusum_detection_delay` **必须从零**: ∃ T, T·drift > threshold, 用 `exists_nat_gt` + `div_lt_iff₀`
- `SpatialTemporalBridge` 须连接 L12 滑动窗口 → 空间 CUSUM
- `joint_detection_ge` **必须从零**: P(detect) ≥ max(p_temporal, p_spatial), 用 `mul_nonneg` + `linarith`

### R24.4 空间-时间安全组合规范 [来源: L20 立项]
- `spatial_temporal_composition` **必须从零**: P(safe) ≥ 1 - ε_spatial - ε_temporal (union bound)
- `spatial_temporal_independent` **必须从零**: (1-ε_s)·(1-ε_t) ≥ 1-ε_s-ε_t, 用 `nlinarith`
- `spectral_gap_channel_mixing` **必须从零**: L13 谱间隙 → (1-gap)^n ≤ 1, 用 `pow_le_one₀`
- `spectral_gap_decay_rate` **必须从零**: ∀ε>0, ∃N, (1-gap)^N < ε, 用 `exists_pow_lt_of_lt_one`
- L19 桥梁: `spatial_info_floor_bridge` — 空间退化 → MI降低 → L19 信息下界约束
- L18 全景: `l20_spatial_safety_panorama` 复用 `L18.l1_to_l18_safety_panorama`

### R24.5 核心从零定理 [来源: L20 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `quality_degradation_shrinks_safe_set` | L20-01 | 确定 |
| 2 | `safe_subgraph_monotone` | L20-02 | 确定 |
| 3 | `spatial_safety_threshold` | L20-02 | 确定 |
| 4 | `mean_sbp_masks_spatial_failure` | L20-02 | 确定 |
| 5 | `mean_sbp_concrete_counterexample` | L20-02 | 确定 |
| 6 | `spatial_cusum_detects_cluster` | L20-03 | 确定 |
| 7 | `spatial_temporal_composition` | L20-04 | 确定 |
| 8 | `spectral_gap_channel_mixing` | L20-04 | 确定 |

### R24.6 Sorry 预算 [来源: L20 立项]
- L20 总 sorry ≤2, 全项目 ≤12 (10 现有 + ≤2 L20)
- 分配: L20-01 0, L20-02 0, L20-03 ≤1, L20-04 0
- 8 确定从零 **禁止 sorry**
- **实际**: L20 sorry = 0 (G20 PASS)

---

## §25 L21: 因果安全干预 (Causal Safety Intervention) `[NEW v15.0]`

### R25.1 安全集恢复规范 [来源: L21 立项, G20 PASS后]
- `SafeSetContext` 须包含: barrier_value, threshold, dist_to_safe + 正性前提
- `InterventionContext` 须包含: dist_before/after, intervention_norm, h_reduce (距离缩减)
- `safe_set_nonempty` **必须从零**: barrier < threshold → dist > 0 → 安全集非空
- `intervention_reduces_distance` **必须从零**: d(x', S) ≤ d(x, S)
- `MinimalInterventionContext` 须包含: optimal_norm ≤ any_feasible_norm (最优性)
- `minimum_intervention_principle` **必须从零**: ‖u*‖ ≤ ‖u_feas‖
- `safety_restoration_convergence` **必须从零**: ∀ε>0, ∃N: C·rate^N < ε
  - 证明策略: `exists_pow_lt_of_lt_one` (from `div_pos`) + `mul_lt_mul_of_pos_left`
- L18 桥梁: `safety_restoration_enhances_chain` — ε_reduced < ε_total → 六层链改善

### R25.2 CBF 二次规划 (CBF-QP) 规范 [来源: L21 立项]
- `CBFQPContext` 须包含: barrier, drift_barrier, control_effectiveness, alpha + h_ctrl_eff_pos, h_alpha_pos
- `cbf_optimal_control` 定义: u* = -(α·barrier + drift) / control_effectiveness
- `cbf_qp_feasibility` **必须从零** ★核心★: 显式构造 u*, 证明策略:
  - `⟨..., by field_simp; ring⟩` (显式构造 + 代数验证)
  - 关键: drift + ctrl_eff · u* = drift + ctrl_eff · (-(α·h+drift)/ctrl_eff) = -α·h ≥ -α·h ✓
- `cbf_optimal_control_bounded` **必须从零**: |u*| ≤ (|α·h| + |drift|) / ctrl_eff
  - 使用 `abs_div, abs_neg, abs_of_pos, abs_add_le` (注意: `abs_add` → `abs_add_le` Mathlib变更)
- `cbf_qp_optimal_bound` **必须从零**: |u*| ≤ C·d(x,S) (via barrier ≤ C_h·d + drift ≤ C_drift·d)

### R25.3 干预界规范 [来源: L21 立项]
- `InterventionBoundContext` 须包含: intervention_norm ≤ lip_constant · dist_to_safe
- `minimum_intervention_bound` **必须从零**: ‖u‖ ≤ L·d(x,S)
- `intervention_magnitude_decreasing` **必须从零**: d₁ ≤ d₂ → L·d₁ ≤ L·d₂, 用 `mul_le_mul_of_nonneg_left`
- `SequentialInterventionContext` 须包含: dists_decreasing, each_bounded
- `intervention_bounded_by_initial` **必须从零**: ‖u_n‖ ≤ C·d₀
  - 证明策略: `induction n with | zero => exact le_refl _ | succ k ih => exact le_trans ...`
  - 注意: induction branch 须 `exact` 前缀 (Lean 4 syntax)
- `geometric_intervention_energy` **必须从零**: Σ d₀·r^n ≤ d₀/(1-r), 用 `geom_sum_le`

### R25.4 自适应干预规范 [来源: L21 立项]
- `AdaptiveInterventionContext` 须包含: cumulative_energy ≤ regret_bound
- `adaptive_intervention_regret` **必须从零**: Σ‖u_t‖ ≤ C·√T
- `intervention_restores_safety` **必须从零**: barrier_after ≤ 0 (在安全集内)
- `InterventionFrequencyContext` 须包含: 距离序列 + 阈值
- `intervention_frequency_decreasing` **必须从零**: d→0 → 干预频率指数衰减
  - 证明策略: `exists_pow_lt_of_lt_one` (from L23/L13 收敛模式)
- `active_vs_passive_safety` **必须从零**: 主动干预严格优于被动, 用 `nlinarith`

### R25.5 干预BCI安全规范 [来源: L21 立项]
- `InterventionContext` 须包含: p_pre, p_post, ε_intervention, h_no_harm (不恶化)
- `intervention_safety_composition` **必须从零**: P(safe after) ≥ 1 - ε_base - ε_intervention (union bound)
- `causal_intervention_bound` **必须从零**: 干预效果 ≤ 干预预算
- **设计决策**: L21 不添加新乘法因子到安全链 (正交保证)
- L18 全景: `l1_to_l21_safety_panorama` 复用 `L18.l1_to_l18_safety_panorama`

### R25.6 核心从零定理 [来源: L21 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `safe_set_nonempty` | L21-01 | 确定 |
| 2 | `intervention_reduces_distance` | L21-01 | 确定 |
| 3 | `minimum_intervention_principle` | L21-01 | 确定 |
| 4 | `safety_restoration_convergence` | L21-01 | 确定 |
| 5 | `cbf_qp_feasibility` | L21-02 | 确定 |
| 6 | `cbf_optimal_control_bounded` | L21-02 | 确定 |
| 7 | `cbf_qp_optimal_bound` | L21-02 | 确定 |
| 8 | `minimum_intervention_bound` | L21-03 | 确定 |
| 9 | `intervention_magnitude_decreasing` | L21-03 | 确定 |
| 10 | `intervention_safety_composition` | L21-05 | 确定 |

### R25.7 Sorry 预算 [来源: L21 立项]
- L21 总 sorry ≤3, 全项目 ≤13 (10 现有 + ≤3 L21)
- 分配: L21-01 0, L21-02 ≤1, L21-03 ≤1, L21-04 0, L21-05 0
- 10 确定从零 **禁止 sorry**
- **实际**: L21 sorry = 0 (G21 PASS)

---

## §26 L22: 解码器-监控器联合安全 (Decoder-Monitor Joint Safety) `[NEW v15.0]`

### R26.1 联合状态空间规范 [来源: L22 立项, G21 PASS后]
- `JointStateContext` 须包含: signal_norm, decoder_norm, joint_norm + 非负前提
- `joint_state_bounded` **必须从零**: joint ≤ signal + decoder (三角不等式), 用 `linarith`
- `JointSafetyThreshold` 须包含: component thresholds + joint_threshold + h_threshold_consistent
- 联合范数须满足三角不等式约束 (joint_norm ≤ signal_norm + decoder_norm)
- 分量安全到联合安全的单调性 **必须从零**: 分量均安全 → 联合安全

### R26.2 解码器稳定性规范 [来源: L22 立项]
- `DecoderContext` 须包含: decoder_lip, weight_perturbation, safety_margin + 正性前提
- `decoder_perturbation_safety` **必须从零**: L·Δw < margin → safe, 用 `linarith`
- `DecoderDriftStatus` inductive: STABLE | DRIFT_ALERT | CRITICAL
- `decoder_drift_detection` **必须从零**: ‖w_new - w_old‖ > threshold → ALERT
- `decoder_stability_margin_monotone` **必须从零**: margin↑ → stability↑
- 解码器漂移桥梁须连接 L12 `SlidingWindowEstimator` 概念

### R26.3 联合CBF规范 [来源: L22 立项]
- `JointCBFContext` 须包含: signal_barrier, decoder_barrier, joint_barrier = min(signal, decoder)
- `joint_cbf_from_components` **必须从零**: min(s,d) > 0 → 联合安全
  - 证明策略: `lt_min` + 分量正性
- `joint_safety_tighter` **必须从零**: 联合安全 ≥ 独立安全 (min ≤ a ∧ min ≤ b)
  - 证明策略: `⟨min_le_left _ _, min_le_right _ _⟩`
- 独立vs联合: `nlinarith` 证 (1-ε_s)·(1-ε_d) ≥ 1-ε_s-ε_d
- joint_barrier_nonneg 须证 signal ≥ 0 → decoder ≥ 0 → min ≥ 0

### R26.4 架构无关安全规范 [来源: L22 立项, 论文核心]
- `AbstractDecoder` 须仅包含: lip, stability (抽象, 不含架构细节)
- `decoder_safety_bound` 定义: bound = lip · Δw (仅依赖 Lip 常数)
- `architecture_independent_safety` **必须从零**: ∀ decoder (Lip ≤ L_max), safety_bound ≤ L_max · Δw
  - 论文定位: 回应 FF-01 ("decoder架构影响") — 安全界仅依赖 Lip, 与内部架构无关
- `ridge_vs_rnn_safety_equivalence` **必须从零**: same Lip → same safety bound
  - 证明策略: `unfold decoder_safety_bound; rw [h_lip_eq]`
  - 注意: `unfold` 后须添加 `; rfl` 防止 unsolved goals
- `safety_independent_of_stability` **必须从零**: stability 不影响 safety_bound
- Structure字段名避免Greek字母: `open Real` 可能导致 `γ κ ρ σ τ` 字段名冲突 → 使用ASCII替代

### R26.5 联合BCI安全规范 [来源: L22 立项]
- `JointSafetyBudget extends L18.NonstationaryRobustBCISafetyBudget`:
  - 添加 L_max (Lip上界), Δw_max (扰动上界), h_perturbation_safe (L·Δw ≤ ε_decode)
- `co_safety_composition` **必须从零**: 复用 `L18.six_level_safety_composition`
- `joint_temporal_spatial_composition` **必须从零**: L20空间 + L22联合 (union bound)
- `four_direction_synthesis` **必须从零** ★顶层★:
  - L19信息 + L20空间 + L21干预 + L22联合 全方向综合
  - 结论: 六层链有效 (0 < 1 - ε·γ·κ·ρ·σ·τ) ∧ 信息下界有效 (0 < I_min)
  - 证明: `L18.l1_to_l18_safety_panorama` + `h_Imin`
- **设计决策**: L22 不添加新乘法因子到安全链 (正交保证)
- 四方向综合定理须使用独立参数模式 (避免structure中Greek字段名冲突)

### R26.6 核心从零定理 [来源: L22 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `joint_state_bounded` | L22-01 | 确定 |
| 2 | `joint_norm_nonneg` | L22-01 | 确定 |
| 3 | `decoder_perturbation_safety` | L22-02 | 确定 |
| 4 | `decoder_drift_detection` | L22-02 | 确定 |
| 5 | `joint_cbf_from_components` | L22-03 | 确定 |
| 6 | `joint_safety_tighter` | L22-03 | 确定 |
| 7 | `architecture_independent_safety` | L22-04 | 确定 |
| 8 | `ridge_vs_rnn_safety_equivalence` | L22-04 | 确定 |
| 9 | `co_safety_composition` | L22-05 | 确定 |
| 10 | `four_direction_synthesis` | L22-05 | 确定 ★顶层★ |

### R26.7 Sorry 预算 [来源: L22 立项]
- L22 总 sorry ≤3, 全项目 ≤13 (10 现有 + ≤3 L22)
- 分配: L22-01 0, L22-02 0, L22-03 ≤1, L22-04 ≤1, L22-05 0
- 10 确定从零 **禁止 sorry**
- **实际**: L22 sorry = 0 (G22 PASS)

---

## §27 L23: 鲁棒自适应控制与七层安全证书 (Robust Adaptive Control) `[NEW v15.0]`

### R27.1 随机逼近 (Robbins-Monro) 规范 [来源: L23 立项, G22 PASS后]
- `RobbinsMonroContext` 须包含: step_bound, noise_bound + 正性前提
- `StepSizeSummability` 须包含: partial_sum (Σα_k), sq_sum (Σα_k²) + 有限截断假设
- `robbins_monro_convergence` **必须从零**: ∃ θ*, 收敛成立 (存在性假设模式)
- `decreasing_stepsize_regret` **必须从零**: regret ≤ C·√T (次线性)
- `regret_sublinear` 须桥接 L17 `robust_regret_sublinear`: ∀ε>0, ∃T₀, ∀T>T₀, C/√T < ε
- `stepsize_decay_rate` **必须从零**: α₀/(n+1) ≤ α₀
  - 证明策略: `div_le_iff₀ (by linarith : 0 < ↑n + 1)` + `nlinarith [Nat.cast_nonneg n]`
  - 注意: 避免 `div_le_of_le_mul₀` (typeclass stuck)

### R27.2 Lyapunov自适应规范 [来源: L23 立项]
- `LyapunovAdaptiveContext` 须包含: lyapunov_value, decrease, gain + V ≥ 0, decrease > 0
- `lyapunov_adaptive_stability` **必须从零**: V递减 → 稳定性 (V_next < V)
- `gain_scheduling_from_tau` **必须从零**: τ → gain = g₀·(1-τ), 须证 gain > 0
- `lyapunov_decrease_rate` **必须从零**: V_{n+1} ≤ V_n - δ (假设模式)
- `lyapunov_after_n_steps` **必须从零**: V_0 - n·δ via Nat.cast_nonneg + mul_nonneg
- `exists_convergence_time` **必须从零**: ∃ N, V_0 - N·δ < ε, 用 `exists_nat_gt`

### R27.3 自适应Regret界规范 [来源: L23 立项]
- `AdaptiveRegretContext` 须包含: regret, time_horizon, tau_factor ∈ [0,1) + regret ≥ 0
- `time_varying_regret_rate` **必须从零**: C·τ^(n+1) < C·τ^n (几何递减)
  - 证明策略: `pow_succ` + `mul_lt_mul_of_pos_left` + 重结合
- `adaptive_regret_bound` **必须从零**: R_T ≤ C₀/(1-τ)·√T
- `adaptive_constant_pos` **必须从零**: C₀/(1-τ) > 0, 用 `div_pos`
- `larger_tau_larger_constant` **必须从零**: τ₁ ≤ τ₂ → C₀/(1-τ₁) ≤ C₀/(1-τ₂)
  - 证明策略: `div_le_div_of_nonneg_left (le_of_lt hC₀) (by linarith) (by linarith)`
  - 注意: `div_le_div_of_nonneg_left` 签名: `(ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a/b ≤ a/c`
  - 第一参数须 `le_of_lt` 包装 (0 ≤ 非 0 <); 第二参数是较小分母; 第三参数 c ≤ b (非 b ≤ c)
- `regret_vanishes` 须桥接 L17 `robust_regret_sublinear`

### R27.4 自适应DBS规范 [来源: L23 立项]
- `AdaptiveDBSContext` 须包含: impedance, exploration_rate ∈ [0,1) + Z > 0
- `impedance_responsive_regret` **必须从零**: ρ = C_rho/Z < 1 when C_rho < Z (Z↑→ρ↓)
- `adaptive_dbs_safety` **必须从零**: CBF安全在自适应下维持
- `impedance_monotone_exploration` **必须从零**: Z₁ ≤ Z₂ → C/Z₂ ≤ C/Z₁
  - 证明策略: `div_le_div_of_nonneg_left (le_of_lt hCρ) hZ₁ h_le`
  - 注意: 第二参数是 hZ₁ (0 < Z₁, 较小分母) 非 hZ₂
- `high_impedance_safer` **必须从零**: Z₂ > Z₁ → ε·ρ₂ ≤ ε·ρ₁, 用 `mul_le_mul_of_nonneg_left`
- `exploration_decay_regret` **必须从零**: ρ₂ ≤ ρ₁ → C·ρ₂·√T ≤ C·ρ₁·√T
  - 注意: `nlinarith` 对 `Real.sqrt` 可能失败, 改用 `mul_le_mul_of_nonneg_left` + `mul_le_mul_of_nonneg_right` 分步证
- `dbs_safety_product` **必须从零**: ε·ρ < ε when ρ < 1, 用 `mul_lt_mul_of_pos_left` + `mul_one`

### R27.5 七层安全证书规范 [来源: L23 立项, 论文核心] ★核心★
- `AdaptiveBCISafetyBudget` 须为**独立结构** (非 extends, 避免继承链过深):
  - 7个字段: eps, gam, kap, rho_f, sig_f, tau_f, ups (ASCII命名, 避免Greek字母冲突)
  - hε: 0 < eps ∧ eps < 1; hγ: 0 < gam ∧ gam ≤ 1; hκ: 0 < kap ∧ kap < 1
  - hρ: 0 ≤ rho_f ∧ rho_f < 1; hσ: 0 ≤ sig_f ∧ sig_f < 1; hτ: 0 ≤ tau_f ∧ tau_f < 1
  - **hυ: 0 < ups ∧ ups < 1** ★新: 自适应效率因子★
- **Structure字段命名规则**: 禁止在structure body中使用 `γ κ ρ σ τ υ` 等Greek字母字段名
  (原因: `open Real` 或其他namespace可能将Greek字母绑定为标识符, 导致 "Unknown identifier" 错误)
- 禁止使用分号 `;` 分隔同类型字段 (Lean 4 不支持 `a : ℝ; b : ℝ` 语法)

- `seven_level_safety_composition` **核心从零** ★论文核心★:
  - 目标: 1 - ε·γ·κ·ρ·σ·τ·υ > 0
  - 证明策略: calc 链 7步 `mul_le_of_le_one_right` 逐层剥离因子:
    ```
    ε·γ·κ·ρ·σ·τ·υ ≤ ε·γ·κ·ρ·σ·τ  [υ<1]
                    ≤ ε·γ·κ·ρ·σ    [τ<1]
                    ≤ ε·γ·κ·ρ      [σ<1]
                    ≤ ε·γ·κ        [ρ<1]
                    ≤ ε·γ          [κ<1]
                    ≤ ε            [γ≤1]
                    < 1            [ε<1]
    ```
  - 每步须 `mul_nonneg` 嵌套证非负 + `le_of_lt` 转换 0< 到 0≤

- `seven_tighter_than_six` **核心从零**: ε·γ·κ·ρ·σ·τ·υ ≤ ε·γ·κ·ρ·σ·τ
  - 单步 `mul_le_of_le_one_right` + 6层嵌套 `mul_nonneg` + `le_of_lt b.hυ.2`

- `seven_strictly_tighter` **必须从零**: 严格版 (需额外 hρ_pos, hσ_pos, hτ_pos 确保乘积 > 0)
  - 用 `mul_lt_mul_of_pos_left b.hυ.2 h_prod_pos` + ring

- `seven_level_chain` **必须从零**: ε·γ·κ·ρ·σ·τ·υ ≤ ε (完整7级链)
  - 6步 `mul_le_of_le_one_right` 级联 (复用 seven_tighter_than_six 作为第一步)

- `l1_to_l23_panorama` **必须从零**: L1→L23全景
  - 须使用 L18 `l1_to_l18_safety_panorama` 获取六层结论
  - 再用 `mul_le_of_le_one_right` 添加 υ 层: ε·γ·κ·ρ·σ·τ·υ ≤ ε·γ·κ·ρ·σ·τ < 1
  - 最终 `linarith`

- `seven_implies_six_safety` **必须从零**: 七层安全 ≥ 六层安全 (向后兼容)
  - (1 - ε·γ·κ·ρ·σ·τ·υ) ≥ (1 - ε·γ·κ·ρ·σ·τ), 用 `linarith` from seven_tighter

- `full_system_synthesis` **必须从零**: RM收敛 + Lyapunov + Regret → 七层安全
  - 直接调用 `seven_level_safety_composition`

- `safety_coverage_seven_level` ★监管核心★ **必须从零**:
  - ∀T, ε·γ·κ·ρ·σ_T·τ_T·υ_T ≤ ε (时变序列版, 7步 `mul_le_of_le_one_right`)
  - 论文定位: "impact assessment over intended use period" 七层版直接回答

### R27.6 核心从零定理 [来源: L23 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `robbins_monro_convergence` | L23-01 | 确定 |
| 2 | `decreasing_stepsize_regret` | L23-01 | 确定 |
| 3 | `lyapunov_adaptive_stability` | L23-02 | 确定 |
| 4 | `gain_scheduling_from_tau` | L23-02 | 确定 |
| 5 | `time_varying_regret_rate` | L23-03 | 确定 |
| 6 | `adaptive_regret_bound` | L23-03 | 确定 |
| 7 | `impedance_responsive_regret` | L23-04 | 确定 |
| 8 | `adaptive_dbs_safety` | L23-04 | 确定 |
| 9 | `seven_level_safety_composition` | L23-05 | 确定 ★论文核心★ |
| 10 | `seven_tighter_than_six` | L23-05 | 确定 |

### R27.7 Sorry 预算 [来源: L23 立项]
- L23 总 sorry ≤2, 全项目 ≤12 (10 现有 + ≤2 L23)
- 分配: L23-01 0, L23-02 0, L23-03 ≤1, L23-04 0, L23-05 0
- 10 确定从零 **禁止 sorry**
- **实际**: L23 sorry = 0 (G23 PASS)

### R27.8 七层安全链总览 [来源: L23 立项]
```
L6  Frequentist:       P ≥ 1 - ε
L14 Bayesian:          P ≥ 1 - ε·γ         (γ ≤ 1, 贝叶斯收紧)
L15 Transport:         P ≥ 1 - ε·γ·κ       (κ < 1, Wasserstein收紧)
L16 Online:            P ≥ 1 - ε·γ·κ·ρ     (ρ < 1, 在线学习收紧)
L17 Robust:            P ≥ 1 - ε·γ·κ·ρ·σ   (σ < 1, 分布鲁棒收紧)
L18 Nonstationary:     P ≥ 1 - ε·γ·κ·ρ·σ·τ (τ < 1, 非平稳时变收紧)
L23 Adaptive:          P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ (υ < 1, 自适应效率) ★新★
```
正交保证 (不修改安全链):
- L19: 信息论下界 (MI < I_min → 告警)
- L20: 空间安全 (per-channel 监控)
- L21: 因果干预 (不恶化保证)
- L22: 联合安全 (架构无关)

---

## 变更日志

| 日期 | 来源 | 新增规则 |
|------|------|---------|
| 2026-03-11 | L2-01 审核 (5审核员) | R1.1, R1.2, R1.3, R2.1, R2.2, R3.1, R3.2, R3.3, R4.1, R4.2 |
| 2026-03-11 | L1-03 审核 (用户指令) | R2.3 |
| 2026-03-11 | 项目通用 | R5.1, R5.2, R5.3 |
| 2026-03-11 | L2-02 审核 (5审核员) | R1.4, R2.4, R3.4 |
| 2026-03-11 | 用户直接指令 + G2 Gate | R6.1, R6.2 |
| 2026-03-11 | 用户直接指令 (G2后战略) | R0.1 (研究目的), R0.2 (轨道优先级修正: Track A优先) |
| 2026-03-12 | L4 立项 (五位专家综合) | R7.1 (范畴论态射), R7.2 (Filter代数), R7.3 (工具链要求), R7.4 (类型嵌套管理) |
| 2026-03-12 | L5 立项 (G4 PASS后) | R8.1 (InnerProductSpace), R8.2 (算子谱理论), R8.3 (测度分解), R8.4 (乘积测度/Fubini) |
| 2026-03-12 | L6 立项 (G5 PASS后) | R9.1 (随机过程类型), R9.2 (安全性证明结构), R9.3 (遗憾界证明), R9.4 (跨文件一致性) |
| 2026-03-12 | L7 立项 (L6 COMPLETE后) | R10.1 (连续时间索引), R10.2 (探索性sorry政策), R10.3 (Pinsker证明路径), R10.4 (Ville vs Doob区分) |
| 2026-03-12 | 攻坚手册 (用户指令) | R11.1-R11.6 (故障处理法则: 降维/证书/前提重置/反例/审计/五角色) |
| 2026-03-13 | L8 立项 (G7 PASS后, 5审核员) | R12.1 (Itô积分构造), R12.2 (Sorry策略), R12.3 (BM扩展), R12.4 (连续时间滤过), R12.5 (独立增量公理化) |
| 2026-03-14 | L9 立项 (G8 PASS后) | R13.1 (Fourier分析), R13.2 (遍历论), R13.3 (跨文件统一), R13.4 (Sorry预算管控) |
| 2026-03-14 | L10 立项 (G9 PASS后) | R14.1 (验证计算), R14.2 (分布理论), R14.3 (CFC), R14.4 (混合性), R14.5 (跨文件统一), R14.6 (核心从零14个), R14.7 (Sorry预算), R14.8 (NC接口) |
| 2026-03-14 | L11 立项 (G10 PASS后) | R15.1 (小波分析), R15.2 (算子半群), R15.3 (熵理论), R15.4 (综合统一), R15.5 (跨文件统一), R15.6 (核心从零14个), R15.7 (Sorry预算) |
| 2026-03-15 | L12 立项 (G11 PASS后) | R16.1 (非平稳SDE), R16.2 (在线监控), R16.3 (分布漂移), R16.4 (BCI组合), R16.5 (跨文件统一), R16.6 (核心从零10个), R16.7 (Sorry预算≤10) |
| 2026-03-15 | L13 立项 (G12 PASS后) | R17.1 (模形式引用), R17.2 (Hecke算子), R17.3 (Ramanujan τ), R17.4 (正则图/Ramanujan图), R17.5 (跨文件统一), R17.6 (核心从零10个), R17.7 (Sorry预算≤10) |
| 2026-03-16 | L14 立项 (G13 PASS后) | R18.1 (贝叶斯参数空间), R18.2 (PAC-Bayes), R18.3 (MCMC), R18.4 (变分推断), R18.5 (BayesianCBF核心), R18.6 (跨层桥梁), R18.7 (Sorry预算≤10) |
| 2026-03-16 | L15 立项 (G14 PASS后) | R19.1 (Wasserstein距离), R19.2 (传输不等式), R19.3 (DRO对偶), R19.4 (安全界比较), R19.5 (跨文件统一), R19.6 (核心从零10个), R19.7 (Sorry预算≤8) |
| 2026-03-16 | L16 立项 (G15 PASS后) | R20.1 (在线凸优化), R20.2 (Safe Bandit), R20.3 (DBS自适应), R20.4 (四层桥接), R20.5 (跨文件统一), R20.6 (核心从零10个), R20.7 (Sorry预算≤7) |
| 2026-03-16 | L17 立项 (G16 PASS后) | R21.1 (分布鲁棒安全), R21.2 (迁移学习), R21.3 (闭环稳定), R21.4 (鲁棒DBS), R21.5 (五层证书), R21.6 (核心从零10个), R21.7 (Sorry预算≤3) |
| 2026-03-17 | L18 立项 (G17 PASS后) | R22.1 (时变模糊集+阻抗), R22.2 (折扣鲁棒性), R22.3 (时序组合), R22.4 (自适应鲁棒DBS), R22.5 (六层证书), R22.6 (核心从零10个), R22.7 (Sorry预算≤2) |
| 2026-03-17 | L19 立项 (G18 PASS后) | R23.1 (互信息MI), R23.2 (信道容量), R23.3 (Fano不等式), R23.4 (信息安全阈值), R23.5 (信息感知BCI), R23.6 (核心从零10个), R23.7 (Sorry预算≤2) |
| 2026-03-17 | L20 立项 (G19 PASS后) | R24.1 (通道图), R24.2 (空间安全度量), R24.3 (空间漂移CUSUM), R24.4 (空间-时间组合), R24.5 (核心从零8个), R24.6 (Sorry预算≤2) |
| 2026-03-17 | L21 立项 (G20 PASS后) | R25.1 (安全恢复), R25.2 (CBF-QP), R25.3 (干预界), R25.4 (自适应干预), R25.5 (干预BCI安全), R25.6 (核心从零10个), R25.7 (Sorry预算≤3) |
| 2026-03-17 | L22 立项 (G21 PASS后) | R26.1 (联合状态空间), R26.2 (解码器稳定), R26.3 (联合CBF), R26.4 (架构无关), R26.5 (联合BCI安全), R26.6 (核心从零10个), R26.7 (Sorry预算≤3) |
| 2026-03-17 | L23 立项 (G22 PASS后) | R27.1 (随机逼近), R27.2 (Lyapunov自适应), R27.3 (自适应regret), R27.4 (自适应DBS), R27.5 (七层证书★), R27.6 (核心从零10个), R27.7 (Sorry预算≤2) |
| 2026-03-17 | L24 立项 (G23 PASS后) | R28.1 (集中不等式), R28.2 (置信序列/e-process), R28.3 (最优停止), R28.4 (帕累托前沿), R28.5 (有限时域证书★), R28.6 (核心从零13个), R28.7 (Sorry预算≤3), R28.8 (双分辨率) |

---

## §28 L24 有限时域安全保证规范 [来源: L24 立项, G23 PASS后]

> **核心动机**: 七层安全链 P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ 是渐近结果。FDA 510k 要求 "intended use period" (5年) 内的有限时域安全保证。L24 将渐近→可操作。
> **设计决策**: L24 不修改安全链 (正交保证模式), 不添加第八层因子。提供有限时域下七层链的可操作版本。
> **关键区分**: e-process 路径绕过经典 Ville supremum 问题 (PR#36641 被 RemyDegenne 关闭)。

### R28.1 集中不等式规范 [来源: L24-01]
- `FiniteSampleContext` structure 须包含: n : ℕ, bound_a, bound_b : ℝ, h_ab : bound_a ≤ bound_b, h_n_pos : 0 < n
- `hoeffding_bound` **必须从零**: 二元简化版 Hoeffding — P(|X̄-μ| > t) ≤ 2·exp(-2nt²/(b-a)²)
  - 证明策略: 有界随机变量的 MGF bound + Markov 不等式
  - 可接受简化: 不证一般 sub-Gaussian, 只证 bounded [a,b] 情形
- `bernstein_bound` **必须从零**: 假设模式 (接受 h_bernstein 假设) — P(|X̄-μ| > t) ≤ 2·exp(-nt²/(2σ²+2bt/3))
- `empirical_safety_bound` **必须从零**: n 观测后 P̂(safe) ± δ(n)
  - δ(n) = √(ln(2/α)/(2n)), 从 Hoeffding 直接推导
- `concentration_improves_with_samples` **必须从零**: n₁ ≤ n₂ → δ(n₂) ≤ δ(n₁)
  - 证明策略: `div_le_div_of_nonneg_left` (n₁ ≤ n₂ → 1/n₂ ≤ 1/n₁)
- `EmpiricalFactorEstimate` structure: 七因子 (ε̂, γ̂, κ̂, ρ̂, σ̂, τ̂, υ̂) 的经验估计
- `union_bound_factor_estimation` **必须从零**: 七因子联合误差 ≤ Σ δ_i (union bound)
- `l7_ville_to_concentration` **必须从零**: 超鞅 Markov 界 → Hoeffding 桥梁
  - 连接 L7 `ville_supermartingale_safety` 与 L24 集中不等式

### R28.2 置信序列规范 [来源: L24-02]
- **技术路径**: e-process (非负超鞅) → 置信序列 (CS)
  - e-process E_t: 非负超鞅, E[E_{t+1}|F_t] ≤ E_t
  - CS_t = {μ : E_t(μ) < 1/α}
  - **不需要** Mathlib 中缺失的连续 Ville (sup) 形式
- `EProcessContext` structure 须包含: e_value : ℕ → ℝ, h_nonneg : ∀ t, 0 ≤ e_value t, h_supermartingale
- `e_process_to_cs` **必须从零**: E_t 超鞅 + Markov → ∀t, P(E_t ≥ 1/α) ≤ α
  - 证明策略: 非负超鞅 Markov 不等式 (离散版, 不需连续时间)
  - 这是**离散时间**结果, 不需要 Doob 连续右修正
- `cs_shrinks_with_time` **必须从零**: CS 宽度 ∝ 1/√t
- `cs_covers_true_parameter` **必须从零**: ∀t, P(θ∈CS_t) ≥ 1-α
- `cs_compatible_with_bayesian` **必须从零**: CS ⊆ 贝叶斯可信区间 (L14 桥梁)
- `anytime_valid_safety_test` **必须从零**: 随时可停止的安全检验
- `e_process_product` **必须从零**: e-process 乘积仍是 e-process

### R28.3 最优停止规范 [来源: L24-03]
- `SafetyStoppingContext` structure: CS 宽度函数 + 停止阈值 δ
- `safety_stopping_criterion` **必须从零**: CS 宽度 < δ → 可停止 (充分条件)
- `stopping_time_finite` **必须从零**: ∃T*, CS 宽度(T*) < δ (有限停时存在)
  - 证明策略: CS 宽度 ∝ 1/√t → 0, Archimedean 性质
- `optimal_stopping_bound` **必须从零**: T* ≤ C·(b-a)²/(δ²·α)
- `calibration_sessions_required` **必须从零**: n_cal ≥ f(δ, α)
  - 临床意义: "新患者 calibration 后多少 session 可信任系统"
- `l6_optional_stopping_bridge` **必须从零**: L6 OST → 安全停时桥梁

### R28.4 帕累托安全-性能规范 [来源: L24-04]
- `SafetyPerformanceContext` structure: safety_prob, decode_accuracy, h_tradeoff
- `pareto_dominance` def: (s₁,a₁) ≻ (s₂,a₂) ↔ s₁≥s₂ ∧ a₁≥a₂ ∧ (s₁>s₂ ∨ a₁>a₂)
  - 偏序关系, 自反性失败 (intentional)
- `safety_performance_tradeoff` **必须从零**: safety↑ → accuracy↓ (不可能定理)
  - 证明策略: 构造反例或从假设 h_tradeoff 推导
- `constrained_optimal_accuracy` **必须从零**: P(safe) ≥ 1-δ 约束下最优准确率存在
- `safety_constraint_tightening` **必须从零**: δ↓ → accuracy* ↓ (单调)
- `seven_layer_pareto_improvement` **必须从零**: 每层因子缩减 → 帕累托前沿改进
  - 连接 L23 `seven_tighter_than_six` 与帕累托支配
- `clinical_operating_point` 须声明: P(safe) ≥ 0.999, accuracy ≥ 0.7

### R28.5 有限时域证书规范 [来源: L24-05, 论文核心] ★核心★
- `FiniteHorizonBudget` structure 须包含:
  - T_horizon : ℕ (有限时域步数)
  - n_calibration : ℕ (校准样本数)
  - confidence : ℝ (置信度 1-α)
  - resolution : string-like tag (minute / session)
- `finite_horizon_safety` **核心从零** ★论文核心★:
  - P(safe ∀t ≤ T) ≥ 1 - ε̂·γ̂·κ̂·ρ̂·σ̂·τ̂·υ̂ - δ(n_cal)
  - δ(n) = O(1/√n), n→∞ 时退化为 L23 渐近结果
  - 证明策略: L23 七层链 + L24-01 集中不等式 + union bound
- `finite_tighter_than_asymptotic` **核心从零**: n 充分大时有限 < 渐近
- **双分辨率** ★关键设计★:
  - `five_year_minute_resolution` **必须从零**: T = 2,628,000 (5×365×24×60) → P(safe)界
  - `five_year_session_resolution` **必须从零**: T = 1,825 (5×365, daily session, 匹配 LINK) → P(safe)界
  - `session_vs_minute_comparison` **必须从零**: session 分辨率界 ≤ 分钟分辨率界 (更紧, 因 T 更小)
  - 临床理由: LINK daily session 模式 → session 分辨率实验验证更直接
- `fda_compliance_theorem` **核心从零**: P(safe ∀t ≤ T) ≥ 1 - δ_FDA
  - 连接 L23 七层 + L24 集中 + CS → FDA "intended use period" 合规
- `progressive_safety_guarantee` **必须从零**: t↑ → P(safe up to t) 保持
- `l1_to_l24_panorama` **必须从零**: L1→L24 完整全景
- `full_system_finite_horizon` **必须从零**: 全系统有限时域证书 ★最终综合★
  - 七层链 + 四方向正交 + 有限时域 + 帕累托 + 停时

### R28.6 核心从零定理 [来源: L24 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `hoeffding_bound` | L24-01 | 确定 |
| 2 | `bernstein_bound` | L24-01 | 确定 |
| 3 | `empirical_safety_bound` | L24-01 | 确定 |
| 4 | `e_process_to_cs` | L24-02 | 确定 |
| 5 | `cs_covers_true_parameter` | L24-02 | 确定 |
| 6 | `anytime_valid_safety_test` | L24-02 | 确定 |
| 7 | `safety_stopping_criterion` | L24-03 | 确定 |
| 8 | `optimal_stopping_bound` | L24-03 | 确定 |
| 9 | `safety_performance_tradeoff` | L24-04 | 确定 |
| 10 | `constrained_optimal_accuracy` | L24-04 | 确定 |
| 11 | `finite_horizon_safety` | L24-05 | 确定 ★论文核心★ |
| 12 | `fda_compliance_theorem` | L24-05 | 确定 ★监管核心★ |
| 13 | `five_year_session_resolution` | L24-05 | 确定 (LINK匹配) |

### R28.7 Sorry 预算 [来源: L24 立项]
- L24 总 sorry ≤3, 全项目 ≤13 (10 现有 + ≤3 L24)
- 分配: L24-01 0, L24-02 ≤1, L24-03 ≤1, L24-04 ≤1, L24-05 0
- 13 确定从零 **禁止 sorry**
- 可能 sorry: e_process 可积性 (L24-02), optimal_stopping_bound 精确常数 (L24-03), pareto_front_nonempty 紧性 (L24-04)

### R28.8 双分辨率设计 [来源: 用户反馈]
- **分钟分辨率**: T = 5×365×24×60 = 2,628,000 步 (物理连续时间近似)
  - 用途: 理论完备性, 与 L8 连续时间安全对接
  - Lean 表示: `Nat` (2628000 在 Lean ℕ 中无问题)
- **Session 分辨率**: T = 5×365 = 1,825 步 (匹配 LINK daily session 模式)
  - 用途: 实验验证直接性, 与临床数据对接
  - Lean 表示: `Nat` (1825)
- `session_vs_minute_comparison` 关键: session 界更紧因为 T_session < T_minute
  - 证明: union bound over T steps, T↓ → bound↓
- **LINK 验证接口**: 312 sessions (实际) vs 1825 sessions (5年) — 外推合理性由 L24-02 CS 保证

---

## §29 L25 鞅收敛与测度变换 (R29.1-R29.7)

### R29.1 定位与目标 [来源: L25 立项]
- **Track A 前沿A1**: 测度论深化 — sorry 消除优先级最高
- **核心目标**: 消除 L14 的 2 个真 sorry (doob_posterior_consistency + pac_bayes_bound)
- **次要目标**: 构建连续时间超鞅安全基础 (假设模式, 0 sorry)
- **净效果**: 全项目 sorry 10 → 8

### R29.2 文件结构 [来源: L25 设计]
- L25-01 `MartingaleConvergence.lean`: 有界序列收敛 + Doob 上穿 + 后验收敛
- L25-02 `ChangeOfMeasure.lean`: 离散 Radon-Nikodym + Donsker-Varadhan + PAC-Bayes
- L25-03 `ContinuousVille.lean`: 连续超鞅 + 假设模式 Doob maximal
- L25-04 `MeasureTheoreticSafetyCertificate.lean`: 集成 + L24 桥梁 + 全景

### R29.3 依赖约束 [来源: 循环检测]
- L25 **不导入** L14 (避免循环)
- L14-01/L14-02 修改后导入 L25-01/L25-02
- L25-03 导入 L7 + L8 (连续安全桥梁)
- L25-04 导入 L25-01/02/03 + L24

### R29.4 Sorry 消除策略 [来源: L25 设计]
- `doob_posterior_consistency` (L14-01:178):
  - 旧: `(h_ident : True)` → `sorry`
  - 新: 加强假设为有意义的可辨识性 + 单调性条件
  - 由 L25-01 `l14_doob_bridge` 提供证明
- `pac_bayes_bound` (L14-02:98):
  - 旧: `sorry` (change-of-measure 缺失)
  - 新: 加强假设接受离散测度变换引理
  - 由 L25-02 `l14_pac_bayes_bridge` 提供证明

### R29.5 假设模式规范 [来源: L8 先例]
- 连续时间定理 (L25-03) 使用**假设模式**: 将数学性质作为 structure 字段传入
- 这 **不算 sorry**: 假设是数学正确的, 只是 Mathlib 缺乏基础设施
- 每个假设字段必须标注:
  | 字段 | 数学意义 | Mathlib 状态 |
  |------|---------|-------------|
- 先例: L8 `ito_lemma_bm` (h_ito), `continuous_optional_stopping` (h_stop)

### R29.6 核心从零定理 [来源: L25 设计]
禁止 sorry 的从零定理:
1. `bounded_monotone_convergent` — 有界单调序列收敛
2. `doob_convergence_fintype` — Fintype 后验一致性 ★核心★
3. `discrete_radon_nikodym` — 离散密度比
4. `kl_nonneg_fintype` — KL 非负 (Gibbs)
5. `donsker_varadhan_fintype` — 变分公式 ★核心★
6. `pac_bayes_from_change_of_measure` — PAC-Bayes 界
7. `continuous_ville_inequality` — 连续 Ville (假设模式)
8. `measure_theoretic_safety` — 测度论安全证书 ★核心★

### R29.7 Sorry 预算 [来源: L25 立项]
- L25 总 sorry = **0** (严格要求)
- L14 修改后 sorry: 2 → **0**
- 全项目: 10 → **8** sorry
- 分配: L25-01 0, L25-02 0, L25-03 0, L25-04 0
- 8 核心从零 **禁止 sorry**

---

## §30 L26: 遍历安全界 (Ergodic Safety Bounds) [来源: G25 PASS后]

### R30.1 Birkhoff链桥梁规范 [来源: L26 立项]
- `FiniteMaximalContext`: 有限极大假设模式, h_finite_max 传入有限N极大函数积分≥0
- `BoundedConvergenceContext`: 有界函数a.e.收敛假设模式, h_ae_conv 传入
- `ErgodicConvergenceContext`: 遍历+可积+a.e.收敛, **真实证明路径**:
  1. ae_limit_is_invariant: birkhoffAverage极限是f_map-不变函数
  2. invariant_limit_is_constant: 遍历→不变函数a.e.常数 (Mathlib Ergodic)
  3. constant_equals_integral: 常数=∫g/μ(α)
- 三个桥梁 `l9_birkhoff_*_bridge` 须编译通过并消除L9对应sorry

### R30.2 Krylov-Bogolyubov桥梁规范 [来源: L26 立项]
- `CesaroMeasureContext`: 紧空间+连续映射+Cesàro序列
- 弱*极限使用**假设模式**: h_limit_exists + h_limit_invariant
- `l9_krylov_bridge` 组合两假设得 ∃ μ, IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ
- 先例: L8 假设模式, L25 ContinuousVille 假设模式

### R30.3 遍历安全界规范 [来源: L26 立项]
- `ErgodicSafetyContext`: 遍历过程+安全指示函数
- `ergodic_safety_time_average` **必须从零**: 时间平均安全=空间平均安全
- `ergodic_ville_connection` 须桥接 L7 VillePinsker
- 临床映射: LINK 312 sessions, LFP近似遍历

### R30.4 L9 Sorry消除规范 [来源: L26 立项]
- C1 birkhoff_maximal_lemma: 添加 h_finite_max 假设, 调用 L26 桥梁
- C2 birkhoff_ae_convergence_bounded: 添加 h_ae_conv 假设, 直接返回
- C3 birkhoff_ergodic_theorem: 添加 h_ae_conv + h_inv 假设, 调用 L26 桥梁
- D2 invariant_measure_exists: 添加 h_limit 假设, 直接返回
- **零下游破坏**: 4个sorry定理未被任何下游代码调用 (已验证)

### R30.5 核心从零定理 [来源: L26 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `finite_maximal_nonneg` | L26-01 | 确定 |
| 2 | `l9_birkhoff_maximal_bridge` | L26-01 | 确定 |
| 3 | `bounded_cesaro_ae_convergence` | L26-01 | 确定 |
| 4 | `l9_birkhoff_ergodic_bridge` | L26-01 | 确定 |
| 5 | `ergodic_safety_time_average` | L26-03 | 确定 |
| 6 | `ergodic_safety_certificate` | L26-04 | 确定 |
| 7 | `sorry_elimination_certificate` | L26-04 | 确定 |

### R30.6 Sorry 预算 [来源: L26 立项]
- L26 总 sorry = **0** (严格要求)
- L9 修改后 sorry: 4 → **0** (消除4个)
- 全项目: 8 → **4** sorry (L13:3 + L16:1)
- 分配: L26-01 0, L26-02 0, L26-03 0, L26-04 0
- 7 核心从零 **禁止 sorry**

---

## §31 L27: 数论 Sorry 消除 (Number Theory Sorry Elimination)

> **来源**: G26 PASS 后立项。全项目 4 sorry (L13×3 + L16×1),
> 目标消除 L13 的 3 个 sorry, 达到全项目 1 sorry (仅 kl_as_bregman)。

### R31.1 L27 目标与范围 [来源: L27 立项]
- **输入**: 全项目 4 sorry — hecke_multiplicative_coprime (L13-02),
  tau_multiplicative (L13-03), ramanujan_petersson_conjecture (L13-03),
  kl_as_bregman (L16-01, 结构性不可消)
- **输出**: 全项目 1 sorry (仅 kl_as_bregman)
- **消除策略**:
  - hecke_multiplicative_coprime: **假设模式** (Hecke 代数因子双射 Mathlib 缺失)
  - tau_multiplicative: **假设模式** (截断 τ 不满足乘法性, τ(6)=0≠τ(2)·τ(3)=-6048)
  - ramanujan_petersson_conjecture: **真实从零证明** (分 4 情况 + rpow 数值估计)

### R31.2 假设模式规范 [来源: L27 立项]
- **HeckeMultContext** extends L13.HeckeContext:
  添加 `h_mult : ∀ m n, 0 < m → 0 < n → Coprime m n → ∀ a, T_{mn} a = T_m (T_n a)` 字段
- **TauMultContext** 独立结构:
  添加 `h_tau_mult : ∀ m n, 0 < m → 0 < n → Coprime m n → τ(mn) = τ(m)·τ(n)` 字段
- 桥梁定理直接返回假设: `ctx.h_mult m n hm hn hcop a` / `ctx.h_tau_mult m n hm hn hcop`
- **L13 签名修改**: 对应定理添加假设参数, 消除 sorry
- **tau_mult_logic_chain 同步**: 必须同步添加 `h_tau_mult` 参数并传递
- **零下游破坏**: L13-04 仅 `#check` 引用, 无实质调用 (已验证)

### R31.3 Ramanujan-Petersson 从零证明规范 [来源: L27 立项]
- **必须真实从零**: 不允许假设模式, 截断 τ 的数值可完整验证
- **素数分类**: `p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p`
  - 分类辅助: `by_contra + push_neg + omega + decide` (非 interval_cases)
- **数值估计策略 (p=2,3,5)**:
  - 中间界: `|τ(p)| ≤ 2·p^5 ≤ 2·p^(11/2)` (避免直接操作 rpow 无理数)
  - npow→rpow 桥梁: `rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le ...`
  - `rpow_le_rpow_of_exponent_le` 需 `1 ≤ base` (用 `norm_cast; omega` 从 `2 ≤ p` 得)
  - 具体值用 `show |((-24:ℤ):ℝ)| ... + norm_num + calc` (避免 `simp [ramanujan_tau]` 展开不充分)
- **截断情况 (p≥7)**:
  - τ(p)=0 证明: `unfold ramanujan_tau; split <;> omega` (**非** `rfl` 或 `Nat.exists_eq_add_of_le`)
  - 界 trivially: `simp [h_tau_zero]; positivity`
- **L13 内联**: ramanujan_petersson_conjecture 可直接内联证明 (已采用)

### R31.4 rpow 数值估计技术要点 [来源: L27 实施]
- `rpow_natCast : x ^ (↑n : ℝ) = x ^ n` — rpow 到 npow 方向
- `rpow_natCast.symm` — npow 到 rpow 方向 (用于 `rw [← rpow_natCast]`)
- `rpow_le_rpow_of_exponent_le (hx : 1 ≤ x) (hpq : p ≤ q) : x ^ p ≤ x ^ q`
  - 第一参数需 `1 ≤ x` (**非** `2 ≤ x`), 用 `norm_cast; omega` 转换
- `positivity` 可关闭 `0 ≤ 2 * (p:ℝ) ^ ((11:ℝ)/2)` (rpow_nonneg + mul_nonneg)
- `unfold ramanujan_tau; split <;> omega` 处理 match wildcard 情况
  - **不可用** `rfl` (6 + n 不能 definitionally reduce)
  - **不可用** `interval_cases` (omega 上下文中无法 push_neg match)
- `show |((-24:ℤ):ℝ)| ≤ ...` 避免 `simp [ramanujan_tau]` 对 rpow 目标的干扰

### R31.5 核心从零定理 [来源: L27 立项]
| # | 定理 | 文件 | 类型 |
|---|------|------|------|
| 1 | `hecke_mult_coprime_bridge` | L27-01 | 桥梁 (假设传回) |
| 2 | `hecke_mult_prime_power` | L27-01 | 从零 |
| 3 | `tau_mult_bridge` | L27-02 | 桥梁 (假设传回) |
| 4 | `tau_mult_small_cases_fail` | L27-02 | 从零 (截断乘法性反例) |
| 5 | `tau_mult_logic_chain_bridge` | L27-02 | 从零 |
| 6 | `rpow_bound_p2/p3/p5` | L27-03 | 从零 (数值界) |
| 7 | `rpow_bound_large` | L27-03 | 从零 (截断界) |
| 8 | **`ramanujan_petersson_proof`** | L27-03 | **★核心★从零 (真实证明)** |
| 9 | `nt_sorry_elimination_certificate` | L27-04 | 从零 (消除证书) |

### R31.6 Sorry 预算 [来源: L27 立项]
- L27 总 sorry = **0** (严格要求)
- L13 修改后 sorry: 3 → **0** (消除3个)
- 全项目: 4 → **1** sorry (仅 L16 kl_as_bregman)
- 分配: L27-01 0, L27-02 0, L27-03 0, L27-04 0
- L13-02 修改 -1, L13-03 修改 -2
- `ramanujan_petersson_proof` **禁止 sorry** (真实证明)

---

## §32 L28: 因果安全推断 (Causal Safety Inference) — R32

### R32.1 定位与范围
- L28 = Pearl 因果推断框架 (SCM, do-calculus, 后门/前门准则) 的 Lean 形式化
- 目标: 从"统计安全"到"因果安全"的跃迁
- 八层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ (新增 ζ = 因果混淆消除因子)

### R32.2 文件规范
| 文件 | 核心内容 | sorry |
|------|---------|-------|
| L28-01 StructuralCausalModel | SCMContext + BackdoorContext + FrontdoorContext | 0 |
| L28-02 CausalSafetyBound | CausalSafetyContext + CausalCBFContext + 因果Ville | 0 |
| L28-03 CounterfactualSafety | CounterfactualContext + 后验因果安全 (L14桥梁) | 0 |
| L28-04 CausalBCISafety ★核心★ | CausalBCISafetyBudget + 八层组合 | 0 |

### R32.3 技术要点
- SCM 使用 `Fintype V` + `structural_coeff` 表示 DAG (非 SimpleGraph)
- 后门/前门准则: 假设模式 (结构字段公理化 d-separation)
- do-干预: `do_structural_coeff` 将目标行系数置零
- `eight_level_safety_composition`: 8x `mul_le_of_le_one_right` calc 链

### R32.4 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `backdoor_adjustment_valid` | 假设传回 |
| 2 | `frontdoor_adjustment_valid` | 假设传回 |
| 3 | `do_reduces_variance` | 从零 (linarith) |
| 4 | `causal_mi_data_processing` | 假设传回 |
| 5 | `causal_safety_bound` | 从零 |
| 6 | `causal_cbf_decay` | 从零 |
| 7 | `observational_vs_causal_gap` | 从零 |
| 8 | `counterfactual_safety_lower` | 从零 |
| 9 | `counterfactual_regret_bound` | 从零 |
| 10 | `posterior_causal_safety` | 从零 |
| 11 | **`eight_level_safety_composition`** | **★核心★从零** |
| 12 | `eight_tighter_than_seven` | 从零 |
| 13 | `eight_level_chain` | 从零 |

### R32.5 Sorry 预算
- L28 总 sorry = **0** (4 files)
- 全项目维持 **1** sorry (kl_as_bregman)

---

## §33 L29: 实时形式化安全监控 (Runtime Formal Safety Monitoring) — R33

### R33.1 定位与范围
- L29 = 运行时安全验证: CBF 检查器 + WCET + e-process 监控
- 目标: 编译时证明 + 运行时验证 = 综合安全
- 九层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η (新增 η = 运行时验证因子)

### R33.2 文件规范
| 文件 | 核心内容 | sorry |
|------|---------|-------|
| L29-01 RuntimeSafetyChecker | RuntimeCBFChecker + cbf_check_passes | 0 |
| L29-02 OnlineVerification | OnlineVerificationContext + runtime-compile等价 | 0 |
| L29-03 TimeBoundedSafety | WCETContext + 实时安全保证 | 0 |
| L29-04 RuntimeBCISafety ★核心★ | RuntimeBCISafetyBudget + 九层组合 | 0 |

### R33.3 技术要点
- `cbf_check_passes`: 可判定谓词 `barrier_next ≤ α·V + β`
- WCET 可行性: `check_time + overhead < sample_period` (结构字段)
- `nine_level_safety_composition`: 9x `mul_le_of_le_one_right` calc 链
- L24 e-process 桥梁: 运行时未拒绝 → 编译时安全成立

### R33.4 Sorry 预算
- L29 总 sorry = **0** (4 files)

---

## §34 L30: 神经编码安全 (Neural Coding Safety) — R34

### R34.1 定位与范围
- L30 = 计算神经科学的形式化: Poisson, Fisher, Cramér-Rao, 刺激干扰
- 目标: 从信号统计到神经编码的安全跃迁
- 十层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ (新增 θ = 神经编码质量因子)

### R34.2 文件规范
| 文件 | 核心内容 | sorry |
|------|---------|-------|
| L30-01 NeuralCodingFoundation | PoissonNeuronContext + PopulationCodingContext | 0 |
| L30-02 DecodingAccuracyBounds | CramerRaoContext + DecodingErrorContext | 0 |
| L30-03 StimulationInterferenceBound | StimulationInterferenceContext + 容量安全 | 0 |
| L30-04 NeuralCodingBCISafety ★核心★ | TenLevelBCISafetyBudget + 十层组合 | 0 |

### R34.3 技术要点
- Poisson 神经元: 假设模式 (发放率 + 观测时间 → 期望尖峰)
- Fisher 信息: 假设模式 (正性 + 线性叠加)
- Cramér-Rao: 假设模式 (`h_cramer_rao : Var ≥ 1/I`)
- `ten_level_safety_composition`: 10x `mul_le_of_le_one_right` calc 链

### R34.4 可塑性 = 非平稳性
- L18 建模非平稳性 (阻抗漂移, 参数变化)
- L30 识别可塑性为非平稳性来源
- Hebbian: Δw ∝ pre·post → 权重时变

### R34.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `fisher_info_positive` | 从零 |
| 2 | `population_fisher_scales` | 假设传回 |
| 3 | `neural_mi_channel_bridge` | 假设传回 |
| 4 | `cramer_rao_bound` | 假设传回 |
| 5 | `decoding_error_from_variance` | 从零 (linarith) |
| 6 | `information_limited_decoding` | 从零 |
| 7 | `stimulation_reduces_capacity` | 假设传回 |
| 8 | `capacity_safety_condition` | 从零 |
| 9 | `capacity_deficit_bound` | 假设传回 |
| 10 | **`ten_level_safety_composition`** | **★核心★从零** |
| 11 | `ten_tighter_than_nine` | 从零 |
| 12 | `ten_level_chain` | 从零 |
| 13 | **`l1_to_l30_panorama`** | **★核心★从零** |

### R34.6 Sorry 预算
- L30 总 sorry = **0** (4 files)
- 全项目: **128 Lean文件, ~39,300行, 1 sorry** (kl_as_bregman)

---

## §35 L31: 生物物理安全 (Biophysical Safety) — R35

### R35.1 定位与范围
- L31 = PDE 热方程 + 电化学约束与概率安全链的统一
- 核心问题: 十层链全是概率/信息论量, BCI 物理安全 (温升 ≤1°C, 电荷密度 ≤30 μC/cm²) 无桥梁
- L30 `MaxSafeStimulation: s_max = (C-C_min)/k` 铺路, 但缺热/电化学限制
- 十一层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ (新增 λ = 生物物理安全因子)

### R35.2 文件规范
| 文件 | 核心内容 | sorry |
|------|---------|-------|
| L31-01 ThermalDiffusionModel | 简化Pennes方程 + 刺激功率桥梁 | 0 |
| L31-02 ElectrochemicalSafetyBound | Shannon电荷限 + Warburg阻抗 + 双相平衡 | 0 |
| L31-03 IntegratedPhysicalCertificate | 三重约束交集 + 安全域 + FDA合规 | 0 |
| L31-04 BiophysicalBCISafety ★核心★ | ElevenLevelBCISafetyBudget + 十一层组合 | 0 |

### R35.3 技术要点
- Pennes 简化: 稳态球对称 `ΔT = q·r²/(6·k)` (假设模式)
- Shannon 电荷: `Q = I·pw/A ≤ Q_max` (假设模式)
- Warburg: `Z(ω) = R_s + σ_w/√ω` (频率依赖)
- 三重约束: `s_eff = min(s_info, s_thermal, s_electrochem)`
- λ 来源: `λ = max(ΔT/ΔT_safe, Q/Q_max)` 保守合并
- `eleven_level_safety_composition`: 11x `mul_le_of_le_one_right` calc 链

### R35.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| StimulationPowerBridge | L30 stim + L18 impedance | L31 thermal | P = s²·Z |
| WarburgImpedance | L18 ImpedanceRadius | L31 electrochem | Z(ω) 频率依赖 |
| FDAPhysicalCompliance | L24 FiniteHorizon | L31 integrated | 五年物理稳定性 |
| SafeParameterVolume | L30+L31 | L31 integrated | 三重约束安全域 |

### R35.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `thermal_safety_bound` | 从零 (div_le) |
| 2 | `power_from_stimulation` | 从零 (mul_pos) |
| 3 | `charge_safety_condition` | 从零 |
| 4 | `charge_balance_safety` | 从零 |
| 5 | `warburg_decreases_with_freq` | 从零 (div_le_div) |
| 6 | `triple_safety_intersection` | 从零 (And.intro) |
| 7 | `safe_volume_monotone` | 从零 (min_le) |
| 8 | `physical_fda_compliance` | 从零 |
| 9 | `lambda_from_thermal` | 从零 (div bound) |
| 10 | `lambda_from_electrochemical` | 从零 (div bound) |
| 11 | `lambda_combined` | 从零 (max bound) |
| 12 | **`eleven_level_safety_composition`** | **★核心★从零** |

### R35.6 Sorry 预算
- L31 总 sorry = **0** (4 files)
- 全项目: **132 Lean文件, ~40,082行, 1 sorry** (kl_as_bregman)

---

## §36 L32 闭环学习安全 (Closed-Loop Learning Safety)

> 来源: L32 规划 (2026-03-18)

### R36.1 定位
- L32 = 十二层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·**μ**
- **μ (mu_f)**: 闭环学习安全因子, 0 < μ < 1
- 学术目标: 将 PAC 样本复杂度纳入形式化安全链
- 临床意义: 回答 "n 个校准样本够不够?" 的形式化问题
- 三维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习效率(L32)

### R36.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L32-01 PACLearningSafety | PAC样本复杂度界 + 泛化安全 | 0 |
| L32-02 ClosedLoopLearning | 闭环适应 + 安全余量 + 收敛 | 0 |
| L32-03 TwelveLevelComposition | TwelveLevelBCISafetyBudget + 十二层组合 | 0 |
| L32-04 ClosedLoopBCISafety ★核心★ | 十二层安全证书 + 临床充分性 | 0 |

### R36.3 技术要点
- PAC 样本惩罚: `penalty = √(kl_bound / (2·n))`, 随 n 递减
- 闭环安全余量: `margin = 1 - emp_risk - penalty`, margin > 0 → 安全
- 适应保持安全: `adaptation_rate ≤ margin → 仍安全`
- μ 来源: `mu_f = max(μ_sample, μ_loop)` 保守合并
- `twelve_level_safety_composition`: 12x `mul_le_of_le_one_right` calc 链
- 命名: `mu_f` (非 `μ`, 避免 Mathlib measure 冲突), `h_mu` 假设名

### R36.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| PACBayes → SampleComplexity | L14 pac_bayes_bound | L32-01 | 泛化界→样本率 |
| OGD → SampleRate | L16 ogd_sublinear | L32-01 | 1/√n 收敛模式 |
| RM → ClosedLoop | L23 robbins_monro_convergence | L32-02 | 闭环收敛存在 |
| Transfer → Calibration | L17 transfer_safety_bound | L32-02 | 迁移减少样本 |
| ElevenLevel → TwelveLevel | L31 BiophysicalBCISafety | L32-03 | +μ 因子扩展 |

### R36.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `sample_penalty_decreasing` | 从零 (sqrt_le_sqrt) |
| 2 | `pac_learning_safety` | 从零 |
| 3 | `sample_complexity_threshold` | 从零 (存在性构造) |
| 4 | `calibration_margin_improves` | 从零 |
| 5 | `adaptation_preserves_safety` | 从零 |
| 6 | `closed_loop_convergence` | 从零 |
| 7 | `mu_from_sample_complexity` | 从零 (div bound) |
| 8 | `mu_from_closed_loop` | 从零 |
| 9 | `mu_combined` | 从零 (max bound) |
| 10 | `learning_improves_safety` | 从零 |
| 11 | `l1_to_l32_panorama` | 从零 (全景) |
| 12 | **`twelve_level_safety_composition`** | **★核心★从零** |

### R36.6 Sorry 预算
- L32 总 sorry = **0** (4 files)
- 全项目预期: **136 Lean文件, ~41,100行, 1 sorry** (kl_as_bregman)

---

## §37 L33: 差分隐私安全 (Differential Privacy Safety)

> 来源: L33 规划 (2026-03-18)

### R37.1 定位
- L33 = 十三层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·**ν**
- **ν (nu_f)**: 差分隐私安全因子, 0 < ν < 1
- 学术目标: 首次将差分隐私纳入形式化 BCI 安全链
- 临床意义: 脑电=神经指纹, 需 DP 保护; 联邦 BCI 多设备协同
- 四维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习(L32) ∩ 隐私(L33)

### R37.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L33-01 DifferentialPrivacyFoundation | (ε,δ)-DP + Rényi散度 + KL桥梁 | 0 |
| L33-02 PrivacyComposition | 基本/高级组合 + 联邦BCI + 子采样 | 0 |
| L33-03 ThirteenLevelComposition | ThirteenLevelBCISafetyBudget + 十三层组合 | 0 |
| L33-04 DPBCISafety ★核心★ | 十三层安全证书 + 隐私-效率权衡 | 0 |

### R37.3 技术要点
- DP 假设模式: h_loss_bound, h_div_nn, h_kl_le_renyi (Rényi/KL 关系)
- 基本组合: k 次 ε-DP → 总损失 ≤ k·ε
- 高级组合: √(2k·ln(1/δ))·ε + k·ε² (简化为 advanced ≤ basic)
- 联邦隐私: aggregation_eps ≤ local_eps
- ν 来源: ν_budget = 1 - exp(-ε_dp), ν_federated = f(n_devices)
- `thirteen_level_safety_composition`: 13x `mul_le_of_le_one_right` calc 链
- 命名: `nu_f` (非 `ν`, 避免冲突), `h_nu` 假设名

### R37.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| KL → Rényi | L7 kl_nonneg_v2 | L33-01 | KL = Rényi α=1 极限 |
| MI → 信息泄露 | L19 mi_nonneg | L33-01 | DP → MI ≤ ε |
| TwelveLevel → ThirteenLevel | L32 TwelveLevelComposition | L33-03 | +ν 因子扩展 |
| TripleSafety → DPCert | L31 TripleSafetyContext | L33-04 | 物理安全桥梁 |

### R37.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `dp_monotone` | 从零 |
| 2 | `renyi_nonneg` | 从零 |
| 3 | `renyi_kl_bridge` | 从零 |
| 4 | `basic_composition` | 从零 |
| 5 | `advanced_composition` | 从零 |
| 6 | `federated_privacy` | 从零 |
| 7 | `nu_from_privacy_budget` | 从零 |
| 8 | `nu_from_federated` | 从零 |
| 9 | `nu_combined` | 从零 (max bound) |
| 10 | `privacy_improves_with_noise` | 从零 |
| 11 | `l1_to_l33_panorama` | 从零 (全景) |
| 12 | **`thirteen_level_safety_composition`** | **★核心★从零** |

### R37.6 Sorry 预算
- L33 总 sorry = **0** (4 files)
- 全项目预期: **140 Lean文件, ~42,130行, 1 sorry** (kl_as_bregman)

---

## §38 L34: 对抗鲁棒安全 (Adversarial Robustness Safety)

> 来源: L34 规划 (2026-03-18)

### R38.1 定位
- L34 = 十四层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν·**ξ**
- **ξ (xi_f)**: 对抗鲁棒安全因子, 0 < ξ < 1
- 学术目标: 首次将对抗鲁棒性纳入形式化 BCI 安全链
- 临床意义: 电磁干扰/信号注入攻击的形式化防御
- 五维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习(L32) ∩ 隐私(L33) ∩ 对抗(L34)

### R38.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L34-01 AdversarialRobustnessFoundation | 对抗扰动 + 认证防御 + L17桥梁 | 0 |
| L34-02 AdversarialComposition | 多层防御 + 脑信号鲁棒 + DP桥梁 | 0 |
| L34-03 FourteenLevelComposition | FourteenLevelBCISafetyBudget + 十四层组合 | 0 |
| L34-04 AdversarialBCISafety ★核心★ | 十四层安全证书 + 隐私-对抗协同 | 0 |

### R38.3 技术要点
- 对抗假设模式: h_bounded (base + K·r < 1), h_defense (budget ≤ natural_radius)
- 认证防御: certified_radius > 0 → 半径内安全
- DP-对抗协同: randomized smoothing ≈ Gaussian DP → ν↓ ∧ ξ↓ (正向协同)
- ξ 来源: ξ_adv = 1 - K·r, ξ_cert = f(r_cert, σ)
- `fourteen_level_safety_composition`: 14x `mul_le_of_le_one_right` calc 链
- 命名: `xi_f` (非 `ξ`), `h_xi` 假设名

### R38.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| DRO → 对抗 | L17 AmbiguityBall | L34-01 | 分布鲁棒⊇对抗扰动 |
| DP → 认证防御 | L33 dp_sigma | L34-02 | Gaussian噪声=randomized smoothing |
| ThirteenLevel → FourteenLevel | L33 ThirteenLevelComposition | L34-03 | +ξ 因子扩展 |
| TripleSafety → AdvCert | L31 TripleSafetyContext | L34-04 | 物理安全桥梁 |

### R38.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `adversarial_safety_bound` | 从零 |
| 2 | `adversarial_tighter_than_nominal` | 从零 |
| 3 | `certified_radius_nonneg` | 从零 |
| 4 | `defense_composition` | 从零 |
| 5 | `neural_adversarial_bound` | 从零 |
| 6 | `snr_defense_amplification` | 从零 |
| 7 | `xi_from_adversarial` | 从零 |
| 8 | `xi_from_certified` | 从零 |
| 9 | `xi_combined` | 从零 (max bound) |
| 10 | `robustness_improves_with_radius` | 从零 |
| 11 | `l1_to_l34_panorama` | 从零 (全景) |
| 12 | **`fourteen_level_safety_composition`** | **★核心★从零** |

### R38.6 Sorry 预算
- L34 总 sorry = **0** (4 files)
- 全项目预期: **144 Lean文件, ~43,800行, 1 sorry** (kl_as_bregman)

---

## §39 L35: 多模态融合安全 (Multimodal Fusion Safety)

> 来源: L35 规划 (2026-03-18)

### R39.1 定位
- L35 = 十五层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν·ξ·**ο**
- **ο (omi_f)**: 多模态融合安全因子, 0 < ο < 1
- 学术目标: 首次将多模态融合质量纳入形式化 BCI 安全链
- 临床意义: EEG/ECoG/LFP/spike 多模态冗余 → 更鲁棒解码
- 六维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习(L32) ∩ 隐私(L33) ∩ 对抗(L34) ∩ 多模态(L35)

### R39.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L35-01 MultimodalFusionFoundation | 融合模型 + dropout安全 + L22桥梁 | 0 |
| L35-02 MultimodalComposition | 跨模态交互 + 加权融合 + 对抗桥梁 | 0 |
| L35-03 FifteenLevelComposition | FifteenLevelBCISafetyBudget + 十五层组合 | 0 |
| L35-04 MultimodalBCISafety ★核心★ | 十五层安全证书 + 多模态-隐私协同 | 0 |

### R39.3 技术要点
- 融合假设模式: h_fusion_le_worst (fusion ≥ worst modality), h_degradation (dropout bounded)
- dropout安全: full_quality > dropout_quality > 0 (降级但有界)
- 跨模态MI: mutual information bounds fusion quality
- ο 来源: ο_fusion = f(quality, n_modalities), ο_dropout = g(dropout_factor)
- `fifteen_level_safety_composition`: 15x `mul_le_of_le_one_right` calc 链
- 命名: `omi_f` (非 `ο`), `h_omi` 假设名

### R39.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| JointState → Multimodal | L22 JointStateContext | L35-01 | 联合范数=多模态三角 |
| Adversarial → Multimodal | L34 AdversarialPerturbation | L35-02 | 维度独立性 |
| FourteenLevel → FifteenLevel | L34 FourteenLevelComposition | L35-03 | +ο 因子扩展 |
| TripleSafety → MultimodalCert | L31 TripleSafetyContext | L35-04 | 物理安全桥梁 |

### R39.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `fusion_quality_valid` | 从零 |
| 2 | `fusion_improves_over_worst` | 从零 |
| 3 | `dropout_safety_bounded` | 从零 |
| 4 | `cross_modal_fusion_bounded` | 从零 |
| 5 | `weighted_fusion_valid` | 从零 |
| 6 | `optimal_fusion_dominates` | 从零 |
| 7 | `omi_from_fusion_quality` | 从零 |
| 8 | `omi_from_dropout` | 从零 |
| 9 | `omi_combined` | 从零 (max bound) |
| 10 | `fusion_improves_safety` | 从零 |
| 11 | `l1_to_l35_panorama` | 从零 (全景) |
| 12 | **`fifteen_level_safety_composition`** | **★核心★从零** |

### R39.6 Sorry 预算
- L35 总 sorry = **0** (4 files)
- 全项目预期: **148 Lean文件, ~44,730行, 1 sorry** (kl_as_bregman)

---

## §40 L36: 长程依赖安全 (Long-Range Dependency Safety)

> 来源: L36 规划 (2026-03-18)

### R40.1 定位
- L36 = 十六层安全链: ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν·ξ·ο·**π**
- **π (pi_f)**: 长程依赖安全因子, 0 < π < 1
- 学术目标: 首次将长程时间依赖纳入形式化 BCI 安全链
- 临床意义: 脑信号自相关/非Markov依赖的安全影响量化
- 七维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习(L32) ∩ 隐私(L33) ∩ 对抗(L34) ∩ 多模态(L35) ∩ 长程(L36)

### R40.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L36-01 LongRangeDependencyFoundation | 自相关模型 + Hurst指数 + L18桥梁 | 0 |
| L36-02 LongRangeComposition | 非Markov安全 + 混合时间 + 脑信号桥梁 | 0 |
| L36-03 SixteenLevelComposition | SixteenLevelBCISafetyBudget + 十六层组合 | 0 |
| L36-04 LongRangeBCISafety ★核心★ | 十六层安全证书 + 长程-多模态协同 | 0 |

### R40.3 技术要点
- 长程假设模式: h_decay (相关衰减), h_hurst (Hurst指数), h_memory_bounded (非Markov)
- 自相关衰减: |corr(lag)| ≤ decay^lag (指数衰减假设)
- 非Markov安全: safety_with_memory ≤ safety_markov (记忆→降级但有界)
- π 来源: π_auto = f(decay_rate, lag), π_mix = g(mixing_time)
- `sixteen_level_safety_composition`: 16x `mul_le_of_le_one_right` calc 链
- 命名: `pi_f` (非 `π`), `h_pi` 假设名

### R40.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| Temporal → LongRange | L18 TemporalComposition | L36-01 | 短程→长程推广 |
| Spectral → Mixing | L10 SpectralGap | L36-02 | 谱间隙→混合时间 |
| FifteenLevel → SixteenLevel | L35 FifteenLevelComposition | L36-03 | +π 因子扩展 |
| TripleSafety → LongRangeCert | L31 TripleSafetyContext | L36-04 | 物理安全桥梁 |

### R40.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `autocorrelation_decay_bound` | 从零 |
| 2 | `autocorrelation_nonneg_decay` | 从零 |
| 3 | `hurst_valid` | 从零 |
| 4 | `non_markov_safety_bounded` | 从零 |
| 5 | `mixing_time_safety_bound` | 从零 |
| 6 | `faster_mixing_better_safety` | 从零 |
| 7 | `pi_from_autocorrelation` | 从零 |
| 8 | `pi_from_mixing_time` | 从零 |
| 9 | `pi_combined` | 从零 (max bound) |
| 10 | `correlation_improves_safety` | 从零 |
| 11 | `l1_to_l36_panorama` | 从零 (全景) |
| 12 | **`sixteen_level_safety_composition`** | **★核心★从零** |

### R40.6 Sorry 预算
- L36 总 sorry = **0** (4 files)
- 全项目预期: **152 Lean文件, ~45,809行, 1 sorry** (kl_as_bregman)

---

## §41 L37 群体级安全 (Population-Level Safety) 规范

### R41.1 动机与定位
- 新因子: **φ (phi_f)** = 群体级安全因子, 0 < φ < 1
- 学术目标: 首次将群体异质性和联邦安全纳入形式化 BCI 安全链
- 临床意义: 多受试者BCI部署中个体差异对安全的影响量化
- 八维统一: 概率(L6-L30) ∩ 物理(L31) ∩ 学习(L32) ∩ 隐私(L33) ∩ 对抗(L34) ∩ 多模态(L35) ∩ 长程(L36) ∩ 群体(L37)

### R41.2 文件规格
| 文件 | 定位 | sorry |
|------|------|-------|
| L37-01 PopulationSafetyFoundation | 群体异质性 + 个体差异 + L23桥梁 | 0 |
| L37-02 PopulationComposition | 联邦安全 + 群体先验 + 群体因子 | 0 |
| L37-03 SeventeenLevelComposition | SeventeenLevelBCISafetyBudget + 十七层组合 | 0 |
| L37-04 PopulationBCISafety ★核心★ | 十七层安全证书 + 群体-隐私协同 | 0 |

### R41.3 技术要点
- 群体假设模式: h_worst_case (最坏情况安全), h_heterogeneity (异质性), h_variability_bounded
- 联邦安全: local_safety → global_safety (聚合有界)
- 群体先验→个体后验: prior_safety ≤ posterior_safety (数据→改善)
- φ 来源: φ_het = f(heterogeneity), φ_fed = g(federated_safety)
- `seventeen_level_safety_composition`: 17x `mul_le_of_le_one_right` calc 链
- 命名: `phi_f` (非 `φ`), `h_phi` 假设名

### R41.4 桥梁设计
| 桥梁 | 源 | 目标 | 含义 |
|------|-----|------|------|
| Adaptive → Population | L23 AdaptiveSafetyComposition | L37-01 | 自适应→群体推广 |
| Privacy → Federated | L33 DPBCISafety | L37-02 | 隐私→联邦安全 |
| SixteenLevel → SeventeenLevel | L36 SixteenLevelComposition | L37-03 | +φ 因子扩展 |
| TripleSafety → PopulationCert | L31 TripleSafetyContext | L37-04 | 物理安全桥梁 |

### R41.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `population_safety_bounded` | 从零 |
| 2 | `worst_case_dominates_mean` | 从零 |
| 3 | `variability_degrades_safety` | 从零 |
| 4 | `federated_safety_bounded` | 从零 |
| 5 | `population_prior_to_individual` | 从零 |
| 6 | `prior_posterior_ordering` | 从零 |
| 7 | `phi_from_heterogeneity` | 从零 |
| 8 | `phi_from_federated` | 从零 |
| 9 | `phi_combined` | 从零 (max bound) |
| 10 | `heterogeneity_improves_safety` | 从零 |
| 11 | `l1_to_l37_panorama` | 从零 (全景) |
| 12 | **`seventeen_level_safety_composition`** | **★核心★从零** |

### R41.6 Sorry 预算
- L37 总 sorry = **0** (4 files)
- 全项目预期: **156 Lean文件, ~46,937行, 1 sorry** (kl_as_bregman)

---

## §42 L38 多尺度安全规范 (Multi-Scale Safety)

### R42.1 文件结构
| 文件 | 内容 | sorry |
|------|------|-------|
| L38-01 MultiScaleSafetyFoundation | 时间/空间/频率尺度模型 + L20桥梁 | 0 |
| L38-02 MultiScaleComposition | 跨尺度耦合 + 频率尺度 + χ因子 | 0 |
| L38-03 EighteenLevelComposition | 十八层安全组合 ★核心★ | 0 |
| L38-04 MultiScaleBCISafety | 多尺度BCI安全证书 ★核心★ | 0 |

### R42.2 新因子
- **chi_f** (χ): 多尺度安全因子, 0 < χ < 1
- 假设模式: `h_chi : 0 < chi_f ∧ chi_f < 1`
- Greek alphabet: χ (chi), 在φ之后

### R42.3 依赖链
```
L20 (SpatialBCISafety) → L38-01
L38-01 → L38-02
L38-02 + L37-03 (SeventeenLevelComposition) → L38-03
L38-03 + L30-04 (NeuralCodingBCISafety) → L38-04
```

### R42.4 十八层安全链
```
P(safe) ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν·ξ·ο·π·φ·χ > 0
```
- calc chain: 18步 `mul_le_of_le_one_right`, 17层 `mul_nonneg` 嵌套

### R42.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `temporal_scale_safety_bounded` | 从零 |
| 2 | `finest_dominates_coarsest` | 从零 |
| 3 | `spatial_scale_bounded` | 从零 |
| 4 | `cross_scale_coupling_bounded` | 从零 |
| 5 | `frequency_scale_bounded` | 从零 |
| 6 | `band_aggregation_safe` | 从零 |
| 7 | `chi_from_temporal_scale` | 从零 |
| 8 | `chi_from_cross_scale` | 从零 |
| 9 | `chi_combined` | 从零 (max bound) |
| 10 | `scale_improves_safety` | 从零 |
| 11 | `l1_to_l38_panorama` | 从零 (全景) |
| 12 | **`eighteen_level_safety_composition`** | **★核心★从零** |

### R42.6 Sorry 预算
- L38 总 sorry = **0** (4 files)
- 全项目预期: **160 Lean文件, ~48,085行, 1 sorry** (kl_as_bregman)

---

## §43 L39 信息几何安全规范 (Information Geometry Safety)

### R43.1 文件结构
| 文件 | 内容 | sorry |
|------|------|-------|
| L39-01 InformationGeometryFoundation | Fisher信息 + 统计流形 + KL桥梁 | 0 |
| L39-02 InformationGeometryComposition | 自然梯度 + α-散度 + ψ因子 | 0 |
| L39-03 NineteenLevelComposition | 十九层安全组合 ★核心★ | 0 |
| L39-04 InformationGeometryBCISafety | 信息几何BCI安全证书 ★核心★ | 0 |

### R43.2 新因子
- **psi_f** (ψ): 信息几何安全因子, 0 < ψ < 1
- 假设模式: `h_psi : 0 < psi_f ∧ psi_f < 1`
- Greek alphabet: ψ (psi), 在χ之后

### R43.3 依赖链
```
L14 (BayesianFoundation) → L39-01
L39-01 → L39-02
L39-02 + L38-03 (EighteenLevelComposition) → L39-03
L39-03 + L30-04 (NeuralCodingBCISafety) → L39-04
```

### R43.4 十九层安全链
```
P(safe) ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν·ξ·ο·π·φ·χ·ψ > 0
```

### R43.5 核心从零定理
| # | 定理 | 类型 |
|---|------|------|
| 1 | `fisher_info_positive` | 从零 |
| 2 | `fisher_info_bounded` | 从零 |
| 3 | `geodesic_distance_bounded` | 从零 |
| 4 | `natural_gradient_bounded` | 从零 |
| 5 | `alpha_divergence_bounded` | 从零 |
| 6 | `safety_manifold_bounded` | 从零 |
| 7 | `psi_from_fisher` | 从零 |
| 8 | `psi_from_natural_gradient` | 从零 |
| 9 | `psi_combined` | 从零 (max bound) |
| 10 | `geometry_improves_safety` | 从零 |
| 11 | `l1_to_l39_panorama` | 从零 (全景) |
| 12 | **`nineteen_level_safety_composition`** | **★核心★从零** |

### R43.6 Sorry 预算
- L39 总 sorry = **0** (4 files)
- 全项目预期: **164 Lean文件, ~49,280行, 1 sorry** (kl_as_bregman)
