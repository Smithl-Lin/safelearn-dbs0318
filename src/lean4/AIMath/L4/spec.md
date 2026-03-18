# L4 Spec — 研究级证明层 (Research-Level Proofs)

> **框架**: LAW 2 | **前置**: G3 Gate PASS (工程准入)
> **底层逻辑 [R0.1]**: 拓展数学工具和思维边界; 伽罗瓦+测度论是纯数学基石
> **范畴论思维 [R7.1]**: L4 代码须体现范畴论视角 (Functor/NatTrans 思维)
> **工具链 [R7.3]**: 须使用 auto_prover.py 辅助证明搜索

---

## L4-01: 伽罗瓦理论基本定理 (Fundamental Theorem of Galois Theory)

### 证明路径: 反序晶格同构

> **核心思想**: Galois 扩张 E/K 中, 中间域晶格与 Gal(E/K) 的子群晶格之间存在反序双射
> **从零构造重点**: Part B (自同构群与固定域) + Part C (正规+可分=Galois) + Part D (基本定理)

### 目标定理声明

```lean
/-- 伽罗瓦基本定理: 中间域 ↔ 子群 的反序对应 -/
theorem galois_correspondence (K E : Type*) [Field K] [Field E]
    [Algebra K E] [IsGalois K E] [FiniteDimensional K E] :
    OrderIso (IntermediateField K E)ᵒᵈ (Subgroup (E ≃ₐ[K] E))
```

### 类型嵌套层级图 [R7.4]

```
Level 0: K : Type* [Field K]                    -- 基域
Level 1: E : Type* [Field E] [Algebra K E]      -- 扩域
Level 2: E ≃ₐ[K] E                              -- K-自同构 (Galois群元素)
Level 3: Subgroup (E ≃ₐ[K] E)                   -- Galois群的子群
Level 4: IntermediateField K E                   -- 中间域
Level 5: OrderIso (IntermediateField K E)ᵒᵈ      -- 反序同构
         (Subgroup (E ≃ₐ[K] E))
```

### 证明结构 (6 Parts)

#### Part A: 域扩张基础 (Mathlib 引用层)
| 定理 | 内容 | Mathlib API |
|------|------|-------------|
| A1 | Field Extension 定义 | `Algebra`, `IsScalarTower` |
| A2 | Splitting Field 存在性 | `Polynomial.SplittingField` |
| A3 | 有限维判定 | `FiniteDimensional`, `finrank` |
| A4 | 代数扩张 | `Algebra.IsAlgebraic` |

#### Part B: 自同构群与固定域 (从零组装)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| B1 | `Aut(E/K)` 群结构 | 从零: AlgEquiv 构成群 |
| B2 | `FixedField` 定义与基本性质 | 从零: σ(x)=x 的子域 |
| B3 | `K ≤ FixedField(Aut(E/K))` | 从零: K 元素被所有自同构固定 |
| B4 | `FixedField(Aut(E/K)) ≤ K` (Galois 扩张下) | 核心引理, 从零构造 |

#### Part C: 正规+可分=Galois (从零构造核心引理)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| C1 | 正规扩张: 不可约多项式全分裂 | 组装 `Normal` |
| C2 | 可分扩张: 不可约多项式无重根 | 组装 `IsSeparable` |
| C3 | Galois = 正规 + 可分 | 从零: `IsGalois` 拆解与重组 |
| C4 | `|Gal(E/K)| = [E:K]` | 核心等式, 从零构造 |

#### Part D: 基本定理 (核心证明)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| D1 | Φ: IntermediateField → Subgroup (取固定子群) | 从零定义 |
| D2 | Ψ: Subgroup → IntermediateField (取固定域) | 从零定义 |
| D3 | Φ ∘ Ψ = id (子群 → 固定域 → 固定子群 = 原子群) | 核心证明 |
| D4 | Ψ ∘ Φ = id (中间域 → 固定子群 → 固定域 = 原中间域) | 核心证明 |
| D5 | 反序性 (Antitone): L₁ ≤ L₂ ↔ Φ(L₂) ≤ Φ(L₁) | 从零构造 |
| D6 | `galois_correspondence`: OrderIso 最终组装 | 组装 D1-D5 |

#### Part E: 例子与应用
| 定理 | 内容 |
|------|------|
| E1 | Q(√2)/Q: Gal = ℤ/2ℤ, 无非平凡中间域 |
| E2 | 分裂域 of x³-2: Gal = S₃, 中间域晶格 |
| E3 | 有限域 F_{p^n}/F_p: Gal = ℤ/nℤ (Frobenius 生成) |

#### Part F: 扩展注释 + 跨学科映射 [R3.3/R3.4]
- **L5 方向**: 伽罗瓦表示 → 模形式 → Langlands 纲领
- **密码学**: 有限域伽罗瓦扩张 → 基于格/多项式环的后量子密码 (NTRU, Kyber)
- **物理**: 对称性破缺 ← 伽罗瓦群的子群链
- **编码理论**: BCH码、Reed-Solomon码 ← 有限域扩张 + 最小多项式

### 关键 Mathlib API (需探索)

| API | 用途 | 预计模块 |
|-----|------|---------|
| `IntermediateField K E` | 中间域类型 | `FieldTheory.IntermediateField` |
| `IntermediateField.fixedField` | 子群 → 固定域 | `FieldTheory.Fixed` |
| `IntermediateField.fixingSubgroup` | 中间域 → 固定子群 | `FieldTheory.Fixed` |
| `IsGalois K E` | Galois 扩张判定 | `FieldTheory.Galois` |
| `IsGalois.galoisCorrespondence` | 可能已有! 需确认 | `FieldTheory.Galois` |
| `Polynomial.SplittingField` | 分裂域构造 | `FieldTheory.SplittingField` |
| `AlgEquiv K E` / `E ≃ₐ[K] E` | K-代数自同构 | `Algebra.Algebra.Basic` |
| `Normal K E` | 正规扩张 | `FieldTheory.Normal` |
| `IsSeparable K E` | 可分扩张 | `FieldTheory.Separable` |
| `FiniteDimensional.finrank K E` | 扩张次数 | `LinearAlgebra.Dimension` |

### 输入约束表

| 参数 | 约束 | 边界值 |
|------|------|--------|
| `K, E : Type*` | `[Field K] [Field E]` | 平凡扩张 K=E: Gal=1, 唯一中间域 |
| `[Algebra K E]` | K → E 的环同态 | 必须是域上的代数 |
| `[IsGalois K E]` | Normal + Separable | 非 Galois 扩张不满足前提 |
| `[FiniteDimensional K E]` | `finrank K E < ∞` | 无限扩张需不同框架 |

### 不变量

- `|Gal(E/K)| = [E:K] = finrank K E` (Galois 扩张的核心等式)
- IntermediateField 构成 complete lattice (有 ⊥=K, ⊤=E)
- Subgroup 构成 complete lattice (有 ⊥={1}, ⊤=Gal(E/K))
- 反序双射保持晶格结构: L₁ ∧ L₂ ↔ Φ(L₁) ∨ Φ(L₂)

### 策略选择原则

| 场景 | 推荐策略 | 避免 | 理由 |
|------|---------|------|------|
| AlgEquiv 合成 | `AlgEquiv.trans`, `AlgEquiv.symm` | 手动构造 | Mathlib 已有丰富的 AlgEquiv API |
| 中间域包含关系 | `IntermediateField.le_def` + `intro/exact` | `simp` | 避免意外展开 |
| 有限维线性代数 | `FiniteDimensional` instance 搜索 | 手动证明有限维 | Lean type class 自动推断 |
| 子群格操作 | `Subgroup.closure`, `Subgroup.normalCore` | 元素级推理 | 晶格操作更抽象 |
| 阶数计算 | `Subgroup.card_eq_finrank_fixedField_mul_card` | 手动计数 | Mathlib 可能有等式 |
| Galois 群元素 | `AlgEquiv.restrictNormal`, `AlgEquiv.liftNormal` | 直接构造映射 | Mathlib normal lift 更安全 |

### 回退策略树

```
galois_correspondence
├─ 路径1 (核心): 从零构造反序双射
│   ├─ Part B: Aut(E/K) + FixedField (从零组装)
│   ├─ Part C: Normal + Separable → |Gal|=[E:K] (从零)
│   └─ Part D: Φ/Ψ 互逆 + 反序性 (核心)
│       └─ 回退: D3/D4 卡死 → 检查 Mathlib 是否有 fixedField_fixingSubgroup 等
│
├─ 路径2 (参考): Mathlib API
│   └─ IsGalois.galoisCorrespondence (若存在, 仅作 Part Ref 对照)
│   └─ 回退条件: 路径1全部卡死 → 记录卡点, 保留 Part Ref
│
└─ 路径3 (备选): 有限群+有限维空间的组合论证
    └─ 用有限集双射代替晶格同构
    └─ 回退条件: OrderIso 构造过于复杂 → 降级为 Equiv + 分别证明保序
```

### 验收标准

| # | 标准 | 违反后果 |
|---|------|---------|
| AC-1 | **0 sorry** | REJECT |
| AC-2 | **Part B/C 从零构造**: 不得仅引用 `IsGalois.galoisCorrespondence` | REJECT |
| AC-3 | **Part D 核心证明**: Φ/Ψ 互逆必须展示完整推理链 | REJECT |
| AC-4 | **类型嵌套管理 [R7.4]**: 文件头有层级图, 深层类型有 abbrev | REJECT |
| AC-5 | **≥ 3 具体例子** (Part E) | REJECT |
| AC-6 | **跨学科映射 [R3.4]**: 密码学 + 编码理论 + 物理 | REJECT |
| AC-7 | **lake build 0 errors, 0 warnings** | REJECT |

### 难点预警 (逻辑架构师)

1. **IntermediateField 晶格操作**: Lean 中 `IntermediateField` 的 `≤` 和 `⊔`/`⊓` 可能不够 decidable
2. **反序性编码**: `Antitone` 在 Lean 中的表达需要 `OrderDual` 或 `OrderIso ... ᵒᵈ ...`
3. **|Gal|=[E:K] 等式**: 需要 `Fintype` 实例 for `E ≃ₐ[K] E`, 可能需要 `IsGalois.fintypeAutAlgEquiv`
4. **Frobenius 自同构**: 有限域例子需要 `CharP`, `GaloisField` API

### 与后续任务接口

| 后续任务 | 复用内容 |
|---------|---------|
| L4-02 测度论 | 无直接依赖 (可并行) |
| L4-03 模形式 | 伽罗瓦表示 → 模形式的 Hecke 特征值 |
| L4-04 椭圆曲线 | Galois 作用于 E[n] 扭点 → Tate 模 |
| L5 Ramanujan | Langlands 纲领: 伽罗瓦表示 ↔ 自守形式 |
| NM2 ODE | 间接: 对称群 → 等变微分方程 |

---

## L4-02: 勒贝格测度与积分论 (Lebesgue Measure & Integration)

### 证明路径: 单调收敛 → Fatou → DCT 证明链

> **核心思想**: 构建从测度到积分的完整链条, 以 DCT 为顶点定理
> **从零构造重点**: Part B (外测度→Carathéodory) + Part C (简单函数逼近) + Part D (三定理链)
> **Filter 究极 [R7.2]**: 全程使用 Filter 推导, 禁止 ε-δ

### 目标定理声明

```lean
/-- 控制收敛定理 (Dominated Convergence Theorem) -/
theorem dominated_convergence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {g : α → ℝ} {bound : α → ℝ}
    (hf_meas : ∀ n, AEMeasurable (f n) μ)
    (h_bound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ bound x)
    (h_integ : Integrable bound μ)
    (h_lim : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) :
    Filter.Tendsto (fun n => ∫ x, f n x ∂μ) Filter.atTop (nhds (∫ x, g x ∂μ))
```

### 证明结构 (6 Parts)

#### Part A: σ-代数与可测空间 (Mathlib 引用层)
| 定理 | 内容 | Mathlib API |
|------|------|-------------|
| A1 | σ-代数定义与基本性质 | `MeasurableSpace`, `MeasurableSet` |
| A2 | Borel σ-代数 | `borel`, `MeasurableSpace.borel_eq_generateFrom` |
| A3 | 可测函数定义 | `Measurable`, `AEMeasurable` |
| A4 | 测度基本性质 (单调性, 可数可加性) | `Measure`, `measure_union`, `measure_iUnion` |

#### Part B: 测度构造 (从零组装核心步骤)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| B1 | 外测度定义 | 组装 `OuterMeasure` |
| B2 | Carathéodory 可测性判据 | 从零构造核心条件 |
| B3 | 外测度 → 测度 (Carathéodory 扩张) | 从零组装 |
| B4 | Lebesgue 测度的构造 | 组装 `volume` on `ℝ` |

#### Part C: 可测函数与简单函数 (从零构造)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| C1 | 简单函数定义 | `SimpleFunc` API |
| C2 | 简单函数逼近定理 | 从零: 截断 + 离散化 |
| C3 | 简单函数积分定义 | 从零: Σ aᵢ · μ(Aᵢ) |
| C4 | Lebesgue 积分定义 (非负 → 一般) | 组装: sup of 简单函数积分 |

#### Part D: 三大收敛定理 (核心证明链)
| 定理 | 内容 | 从零/引用 |
|------|------|----------|
| D1 | **单调收敛定理** (MCT): fₙ↑f → ∫fₙ→∫f | 核心证明 |
| D2 | **Fatou 引理**: ∫ liminf fₙ ≤ liminf ∫ fₙ | 从 MCT 推出 |
| D3 | **控制收敛定理** (DCT): |fₙ|≤g, fₙ→f a.e. → ∫fₙ→∫f | 从 Fatou 推出 |
| D4 | DCT 推论: 积分与极限交换 | 直接应用 |

#### Part E: 例子与应用
| 定理 | 内容 |
|------|------|
| E1 | L^p 空间完备性 (Riesz-Fischer 方向) |
| E2 | Fubini 定理应用: 双重积分交换 |
| E3 | 概率论连接: 期望 = Lebesgue 积分 |

#### Part F: 扩展注释 + 跨学科映射 [R3.3/R3.4]
- **L5 方向**: L² 空间 → Hilbert 空间 → 谱分析 → Ramanujan 猜想的 Selberg 特征值
- **AI/ML**: 扩散模型 Score Matching ← Girsanov 定理 (测度变换); KL 散度 ← Radon-Nikodym
- **量子力学**: 波函数 ψ ∈ L²(ℝ³) ← 勒贝格积分; 算子谱定理 ← 可测函数微积分
- **信号处理**: Fourier 变换 ← L¹∩L² 空间; Parseval 定理 ← L² 内积
- **统计学**: 大数定律 ← MCT; 中心极限定理 ← DCT + 特征函数

### 关键 Mathlib API (需探索)

| API | 用途 | 预计模块 |
|-----|------|---------|
| `MeasureTheory.Measure` | 测度类型 | `MeasureTheory.Measure.MeasureSpace` |
| `MeasureTheory.Integral` / `∫` | Bochner 积分 | `MeasureTheory.Integral.Bochner` |
| `MeasureTheory.lintegral` / `∫⁻` | Lebesgue 积分 (ENNReal) | `MeasureTheory.Integral.Lebesgue` |
| `MeasureTheory.Integrable` | 可积判定 | `MeasureTheory.Function.L1Space` |
| `MeasureTheory.AEStronglyMeasurable` | 几乎处处强可测 | `MeasureTheory.Function.StronglyMeasurable` |
| `MeasureTheory.tendsto_integral_of_dominated_convergence` | **DCT 可能已存在!** | `MeasureTheory.Integral.Bochner` |
| `Filter.Tendsto` | 极限 | `Order.Filter.Basic` |
| `Filter.atTop` | 自然数 → ∞ | `Order.Filter.AtTopBot` |
| `Filter.liminf`, `Filter.limsup` | 上/下极限 | `Order.LiminfLimsup` |
| `Filter.Eventually` / `∀ᵐ` | 几乎处处 | `MeasureTheory.Measure.AEFilter` |
| `ENNReal` / `EReal` | 扩展非负/实数 | `Topology.Instances.ENNReal` |

### 输入约束表

| 参数 | 约束 | 边界值 |
|------|------|--------|
| `α : Type*` | `[MeasurableSpace α]` | 离散空间: 每个单点可测 |
| `μ : Measure α` | 一般测度 (可为有限/σ-有限) | 零测度: 积分全为 0 |
| `f n : α → ℝ` | `AEMeasurable` | 不要求逐点可测, 仅 a.e. |
| `bound : α → ℝ` | `Integrable bound μ` | bound 必须 μ-可积 (不仅 a.e. 有限) |
| 极限 `g` | 由 `h_lim` 隐式定义 | g 自动 AEMeasurable |

### 不变量

- `∫⁻` (lintegral) 取值于 `ENNReal = [0, +∞]`; `∫` (integral) 取值于 `ℝ` 或 Banach 空间
- `∀ᵐ x ∂μ` = `Filter.Eventually (· ∈ S) (ae μ)` = "μ-几乎处处"
- MCT → Fatou → DCT 是严格的推导链 (不可跳过)
- Mathlib 的 DCT 使用 Bochner 积分 (比 Lebesgue 积分更一般)

### 策略选择原则

| 场景 | 推荐策略 | 避免 | 理由 |
|------|---------|------|------|
| 几乎处处性质 | `Filter.Eventually`, `ae_of_all` | 逐点证明 | [R7.2] Filter 代数 |
| 积分不等式 | `integral_mono`, `lintegral_mono` | 展开积分定义 | Mathlib 单调性引理 |
| ENNReal → ℝ | `ENNReal.toReal`, `ofReal` | 隐式 coercion | 避免类型混淆 |
| liminf/limsup | `Filter.liminf_le_limsup` | 手动 ε-N 论证 | [R7.2] 禁止 ε-δ |
| 可积性传递 | `Integrable.mono`, `Integrable.of_bound` | 手动积分估计 | Mathlib 自动化 |
| 测度零集 | `measure_mono_null`, `ae_restrict_iff` | 直接操作集合 | 测度论抽象更清晰 |

### 回退策略树

```
dominated_convergence
├─ 路径1 (核心): MCT → Fatou → DCT 证明链 (从零组装)
│   ├─ Part D1: MCT (单调收敛定理)
│   │   └─ 回退: Mathlib 可能有 `lintegral_tendsto_of_tendsto_of_monotone`
│   ├─ Part D2: Fatou (从 MCT 推出)
│   │   └─ 回退: `MeasureTheory.lintegral_liminf_le`
│   └─ Part D3: DCT (从 Fatou + 控制函数推出)
│       └─ 回退: `tendsto_integral_of_dominated_convergence` (若已存在)
│
├─ 路径2 (参考): Mathlib API
│   └─ MeasureTheory.tendsto_integral_of_dominated_convergence (一行引用)
│   └─ 回退条件: 路径1全部卡死 → 保留 Part Ref
│
└─ 路径3 (备选): 通过 Vitali 收敛定理 (等度可积) 推导
    └─ 需 uniform integrability API
    └─ 回退条件: Fatou 引理形式化过于复杂 → 切换 Vitali 路径
```

### 验收标准

| # | 标准 | 违反后果 |
|---|------|---------|
| AC-1 | **0 sorry** | REJECT |
| AC-2 | **Part D 三定理链从零组装**: 不得仅引用 Mathlib DCT | REJECT |
| AC-3 | **Filter 代数 [R7.2]**: 禁止 ε-δ 展开, 必须用 Filter | REJECT |
| AC-4 | **ENNReal/EReal 类型安全**: toReal/ofReal 转换不得有 sorry | REJECT |
| AC-5 | **≥ 3 具体例子** (Part E) | REJECT |
| AC-6 | **跨学科映射 [R3.4]**: AI/ML + 量子力学 + 信号处理 | REJECT |
| AC-7 | **lake build 0 errors, 0 warnings** | REJECT |

### 难点预警 (逻辑架构师 + 符号形式化专家)

1. **ENNReal vs ℝ**: Mathlib 的 lintegral 用 ENNReal, integral 用 ℝ, 转换繁琐
2. **Filter 嵌套**: `∀ᵐ x ∂μ, Filter.Tendsto ... atTop (nhds ...)` 是双层 Filter
3. **简单函数逼近**: `SimpleFunc` 的 API 可能与直觉不同 (基于 Finset + indicator)
4. **MCT 非负性**: Mathlib 的 MCT 可能要求 `0 ≤ f n` a.e., 需要额外处理
5. **Bochner vs Lebesgue**: Mathlib 的 `∫` 是 Bochner 积分, 比传统 Lebesgue 积分更一般

### 与后续任务接口

| 后续任务 | 复用内容 |
|---------|---------|
| L4-01 伽罗瓦 | 无直接依赖 (可并行) |
| L4-03 模形式 | L² 空间 → 模形式的 Petersson 内积 |
| NM1 测度论 | **直接基础**: L4-02 = NM1 的核心内容 (俯视性复用) |
| NM2 ODE | Picard-Lindelöf 需要 Banach 空间完备性 ← L^p |
| Track B Paper | 概率论 = 测度论 + 归一化; 神经网络收敛 ← DCT |

---

## L4 范畴论思维升级 [R7.1]

L4 代码须体现以下范畴论视角升级:

| 概念 | L3 使用 | L4 升级 |
|------|---------|---------|
| 态射 | AlgHom (代数同态) | Functor (函子), NatTrans (自然变换) |
| Filter | Filter.Tendsto (FTA 极限) | nhds, liminf, limsup, ae_filter (测度论) |
| 类型嵌套 | Subgroup, Quotient | IntermediateField, FixedField, GaloisGroup |
| 抽象层级 | Group → Subgroup → Sylow | Field → Extension → SplittingField → GaloisGroup → FixedField |
| 格操作 | 无 | CompleteLattice (IntermediateField + Subgroup 双格) |

不单独立范畴论模块 — 范畴论思维贯穿 L4-01/L4-02 的证明过程。

---

*v1.0: L4 spec 初版。L4-01 伽罗瓦 + L4-02 测度论。2026-03-12*
