# L5 Spec — 算子理论与谱分析 (Operator Theory & Spectral Analysis)

> **框架**: LAW 2 | **前置**: G4 Gate PASS (L4-01 伽罗瓦 + L4-02 测度论)
> **底层逻辑 [R0.1]**: L4 Filter究极 + OrderIso → L5 InnerProductSpace + 谱定理 + 测度分解
> **能力跃迁目标**: 有限维算子理论 → 谱分解 → 测度分解/乘积测度 → 为 L6 模形式/Ramanujan 奠基
> **算子抽象 [R8.2]**: 禁止矩阵元素操作, 必须使用 LinearMap/ContinuousLinearMap 抽象

---

## L5-01: Hilbert空间与算子谱定理 (Hilbert Space & Spectral Theorem)

### 证明路径: 内积空间 → 正交性 → 自伴算子 → 谱分解

> **核心思想**: 有限维内积空间上的自伴算子可正交对角化 — 特征值为实数, 特征空间两两正交
> **从零构造重点**: Part B (正交补与投影) + Part C (自伴算子性质) + Part D (谱定理)
> **R8.1/R8.2**: 全程使用 InnerProductSpace + IsSymmetric 抽象, 禁止矩阵元素操作

### 目标定理声明

```lean
/-- 有限维自伴算子的谱定理: 特征空间正交分解 -/
theorem spectral_theorem_symmetric
    {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (T : E →ₗ[𝕜] E) (hT : T.IsSymmetric) :
    -- 特征空间的正交直和分解
    E ≃ₗᵢ[𝕜] PiLp 2 (fun μ : T.Eigenvalues => eigenspace T μ)
```

### 类型嵌套层级图 [R7.4]

```
Level 0: 𝕜 : Type* [RCLike 𝕜]                           -- 标量域 (ℝ 或 ℂ)
Level 1: E : Type* [InnerProductSpace 𝕜 E]               -- 内积空间
Level 2: E →ₗ[𝕜] E                                       -- 线性算子
Level 3: E →L[𝕜] E                                       -- 有界线性算子
Level 4: ContinuousLinearMap.adjoint (A†)                 -- 伴随算子
Level 5: eigenspace T μ                                   -- 特征空间 (Submodule)
Level 6: PiLp 2 (fun μ => eigenspace T μ)                -- 正交直和

abbrev LinOp (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] := E →ₗ[𝕜] E
```

### 证明结构 (6 Parts)

#### Part A: InnerProductSpace 基础 (Mathlib 引用层)
| # | 名称 | 内容 | Mathlib API |
|---|------|------|-------------|
| A1 | `inner_product_space_basics` | 内积定义与基本性质 | `InnerProductSpace`, `Inner` |
| A2 | `cauchy_schwarz_ineq` | Cauchy-Schwarz 不等式 | `inner_mul_le_norm_mul` |
| A3 | `parallelogram_law` | 平行四边形恒等式 | `inner_add_left`, `inner_add_right` |
| A4 | `riesz_representation` | Riesz 表示定理 (有限维) | `InnerProductSpace.toDual` |

#### Part B: 正交补与正交投影 (从零组装)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| B1 | `orthogonal_complement_def` | Kᗮ = {x | ∀ y ∈ K, ⟪x, y⟫ = 0} | 组装 `Submodule.orthogonal` |
| B2 | `orthogonal_complement_closed` | Kᗮ 是闭子空间 | API 组装 |
| B3 | `direct_sum_orthogonal` | E = K ⊕ Kᗮ (正交直和) | 从零构造核心 |
| B4 | `orthogonal_projection_exists` | 正交投影存在性 | 从零: 距离最小元 |
| B5 | `orthogonal_projection_properties` | 投影算子性质 (幂等, 自伴) | 从零构造 |

#### Part C: 自伴算子基本性质 (从零构造核心)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| C1 | `symmetric_def` | T.IsSymmetric ↔ ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ | 组装 |
| C2 | `symmetric_eigenvalue_real` | 自伴算子特征值为实数 | **从零**: conj_eigenvalue_eq_self |
| C3 | `symmetric_eigenspaces_orthogonal` | 不同特征值的特征空间正交 | **从零**: 内积计算 |
| C4 | `symmetric_eigenspace_invariant` | T 保持每个特征空间不变 | 从零构造 |
| C5 | `adjoint_basic` | A† 的基本性质 (adjoint_inner_left/right) | API 组装 |

#### Part D: 谱定理 (核心证明)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| D1 | `eigenvalue_exists_finite_dim` | 有限维自伴算子至少有一个特征值 | 核心引理 |
| D2 | `eigenspace_direct_sum` | 特征空间直和 = E (有限维) | 从零: 归纳法 |
| D3 | `orthonormal_eigenbasis` | 存在正交特征基 | 从零组装 D1 + D2 |
| D4 | `spectral_decomposition` | T = Σᵢ μᵢ · Pᵢ (谱分解) | 核心证明 |
| D5 | `spectral_theorem_diagonalization` | 对角化同构 E ≃ₗᵢ[𝕜] PiLp 2 ... | **从零**: 手动 LinearIsometryEquiv |

#### Part E: 例子与应用 (≥3 项)
| # | 名称 | 内容 |
|---|------|------|
| E1 | 实对称矩阵 | 2×2 实对称矩阵的特征值与特征向量 |
| E2 | 投影算子 | 正交投影的谱: {0, 1} |
| E3 | Hermite 矩阵 | 复数域上自伴算子 |
| E4 | 量子力学可观测量 | 位置/动量算子 (有限维近似) |

#### Part F: 扩展注释 + 跨学科映射 [R3.3/R8.2]
- **L6 方向**: 无限维谱定理 (紧算子 → 连续谱 → Selberg 特征值)
- **量子力学**: 自伴算子 = 可观测量, 特征值 = 测量值, |⟪ψ, eᵢ⟫|² = 概率
- **AI/ML**: PCA = 协方差矩阵谱分解; 核方法 = RKHS; 注意力机制 = softmax(QK^T/√d)V
- **信号处理**: Fourier = L² 上酉算子谱; 采样定理 ← 投影算子
- **控制论**: 系统矩阵谱 → 稳定性 (所有特征值实部 < 0)
- **R7.1 范畴论**: 谱分解 = 范畴中的加法分解 (additive decomposition in abelian category)

### 关键 Mathlib API

| API | 用途 | 模块 |
|-----|------|------|
| `InnerProductSpace 𝕜 E` | 内积空间 | `Analysis.InnerProductSpace.Defs` |
| `Inner 𝕜 E` / `⟪x, y⟫_𝕜` | 内积运算 | `Analysis.InnerProductSpace.Defs` |
| `Orthonormal 𝕜 v` | 正交归一系 | `Analysis.InnerProductSpace.Orthonormal` |
| `Submodule.orthogonal` / `Kᗮ` | 正交补 | `Analysis.InnerProductSpace.Projection.Basic` |
| `HasOrthogonalProjection` | 正交投影 | `Analysis.InnerProductSpace.Projection.Basic` |
| `LinearMap.IsSymmetric` | 自伴算子 | `Analysis.InnerProductSpace.Spectrum` |
| `eigenspace T μ` | 特征空间 | `Analysis.InnerProductSpace.Spectrum` |
| `T.Eigenvalues` | 特征值子类型 | `Analysis.InnerProductSpace.Spectrum` |
| `IsSymmetric.diagonalization` | 对角化 | `Analysis.InnerProductSpace.Spectrum` |
| `ContinuousLinearMap.adjoint` / `A†` | 伴随算子 | `Analysis.InnerProductSpace.Adjoint` |
| `spectrum 𝕜 a` / `σ a` | 谱 | `Analysis.Normed.Algebra.Spectrum` |
| `HilbertBasis` | Hilbert基 | `Analysis.InnerProductSpace.l2Space` |

### 输入约束表

| 参数 | 约束 | 边界值 |
|------|------|--------|
| `𝕜 : Type*` | `[RCLike 𝕜]` | ℝ 或 ℂ |
| `E : Type*` | `[InnerProductSpace 𝕜 E]` | 零空间: 无特征值 |
| `[FiniteDimensional 𝕜 E]` | `finrank 𝕜 E < ∞` | dim=0: 平凡分解 |
| `T : E →ₗ[𝕜] E` | `T.IsSymmetric` | T=0: 唯一特征值 0 |

### 不变量

- `⟪T x, y⟫ = ⟪x, T y⟫` (自伴性 = 核心不变量)
- 特征值 ⊆ ℝ (即使 𝕜 = ℂ)
- 不同特征值的特征空间两两正交
- dim(E) = Σ dim(eigenspace T μᵢ) (有限维)
- ‖T‖ = sup{|μ| : μ ∈ σ(T)} (谱半径 = 算子范数, 自伴情形)

### 回退策略树

```
spectral_theorem_symmetric
├─ 路径1 (核心): 正交补归纳 (从零)
│   ├─ B: 正交补 + 投影
│   ├─ C: 自伴 → 实特征值 + 正交特征空间
│   └─ D: 归纳: dim n-1 已知 → dim n (限制到 eigenspace⊥)
│       └─ 回退: Mathlib IsSymmetric.diagonalization 存在
│
├─ 路径2 (参考): Mathlib API
│   └─ LinearMap.IsSymmetric.diagonalization (一步引用)
│   └─ 回退条件: 路径1全部卡死 → 保留 Part Ref
│
└─ 路径3 (备选): 极小多项式分解
    └─ 自伴算子的极小多项式全实根 → 分解
    └─ 回退条件: 归纳法编码过于复杂
```

### 验收标准

| # | 标准 | 违反后果 |
|---|------|---------|
| AC-1 | **0 sorry** | REJECT |
| AC-2 | **Part B/C 从零构造**: 正交补直和 + 自伴性质不得仅引用 | REJECT |
| AC-3 | **Part D 谱定理**: 对角化必须展示完整推理链 | REJECT |
| AC-4 | **InnerProductSpace 抽象 [R8.1]**: 禁止矩阵元素操作 | REJECT |
| AC-5 | **≥ 3 具体例子** (Part E) | REJECT |
| AC-6 | **跨学科映射 [R3.4]**: 量子力学 + AI/ML + 信号处理 + 控制论 | REJECT |
| AC-7 | **lake build 0 errors, 0 warnings** | REJECT |

### 难点预警

1. **RCLike 泛化**: Mathlib 的谱定理对 ℝ 和 ℂ 统一处理, `RCLike` 类型类可能引入额外约束
2. **eigenspace 作为 Submodule**: 特征空间是 `Submodule 𝕜 E`, 不是独立类型, 需要 coercion
3. **PiLp 2 编码**: 正交直和用 `PiLp 2 (fun μ => eigenspace T μ)` 编码, 类型复杂
4. **有限维归纳**: 在 `eigenspace T μ₁`ᗮ 上限制 T 需要证明 T 保持正交补
5. **Eigenvalues 类型**: `T.Eigenvalues` 是子类型, 可能需要 Fintype 实例

### 与后续任务接口

| 后续任务 | 复用内容 |
|---------|---------|
| L5-02 Radon-Nikodym/Fubini | 正交投影 → 条件期望 (L² → L² 投影) |
| L6 模形式 | Petersson 内积 ← InnerProductSpace; Hecke 算子 ← 自伴算子谱分解 |
| NM2 ODE | Jacobian 矩阵谱 → Lyapunov 稳定性 (特征值实部) |
| Track B | L² 波函数 + 算子谱 = 量子力学完整框架 |

---

## L5-02: Radon-Nikodym导数与Fubini定理 (Radon-Nikodym & Fubini)

### 证明路径: 测度分解 → Radon-Nikodym → 乘积测度 → Fubini

> **核心思想**: 测度之间的"导数"关系 (Radon-Nikodym) + 乘积测度上积分的迭代 (Fubini)
> **从零构造重点**: Part B (Lebesgue 分解) + Part C (Radon-Nikodym) + Part E (Fubini)
> **R8.3/R8.4**: 使用 rnDeriv/singularPart/Measure.prod API, Tonelli→Fubini 证明链

### 目标定理声明

```lean
/-- Radon-Nikodym 定理: μ ≪ ν → μ = ν.withDensity (rnDeriv μ ν) -/
theorem radon_nikodym_theorem
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν]
    [HaveLebesgueDecomposition μ ν] (h : μ ≪ ν) :
    ν.withDensity (μ.rnDeriv ν) = μ

/-- Fubini 定理: 乘积测度积分 = 迭代积分 -/
theorem fubini_theorem
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : α × β → G) (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ
```

### 类型嵌套层级图 [R7.4]

```
Level 0: α, β : Type* [MeasurableSpace α/β]              -- 可测空间
Level 1: μ, ν : Measure α                                 -- 测度
Level 2: μ ≪ ν (AbsolutelyContinuous)                     -- 绝对连续性
         μ ⟂ₘ ν (MutuallySingular)                        -- 互奇异性
Level 3: μ.rnDeriv ν : α → ℝ≥0∞                          -- Radon-Nikodym 导数
         μ.singularPart ν : Measure α                     -- 奇异部分
Level 4: ν.withDensity (μ.rnDeriv ν) : Measure α          -- 密度重构
Level 5: μ.prod ν : Measure (α × β)                       -- 乘积测度
Level 6: ∫ z, f z ∂(μ.prod ν)                             -- 乘积测度上的积分

abbrev AbsCont (μ ν : Measure α) := μ ≪ ν
```

### 证明结构 (6 Parts)

#### Part A: 测度关系基础 (Mathlib 引用层)
| # | 名称 | 内容 | Mathlib API |
|---|------|------|-------------|
| A1 | `absolutely_continuous_def` | μ ≪ ν: ν(S)=0 → μ(S)=0 | `AbsolutelyContinuous` |
| A2 | `mutually_singular_def` | μ ⟂ₘ ν: ∃ S, μ(S)=0 ∧ ν(Sᶜ)=0 | `MutuallySingular` |
| A3 | `withDensity_def` | ν.withDensity f: 密度测度 | `withDensity` |
| A4 | `sigma_finite_basics` | σ-有限测度基本性质 | `SigmaFinite` |

#### Part B: Lebesgue 分解 (从零组装)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| B1 | `lebesgue_decomposition_exists` | μ = μₛ + ν.withDensity f | 组装 `HaveLebesgueDecomposition` |
| B2 | `singular_part_mutually_singular` | μₛ ⟂ₘ ν | API 组装 |
| B3 | `lebesgue_decomposition_unique` | 分解的唯一性 | 从零构造核心 |
| B4 | `rnDeriv_measurable` | rnDeriv 可测 | API 组装 |

#### Part C: Radon-Nikodym 定理 (核心证明)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| C1 | `abs_cont_iff_rnDeriv` | μ ≪ ν ↔ withDensity (rnDeriv) = μ | 核心等价 |
| C2 | `setLIntegral_rnDeriv` | ∫⁻ x in S, rnDeriv μ ν x ∂ν = μ S | **从零**: 密度积分 = 测度 |
| C3 | `rnDeriv_chain_rule` | d(μ₁)/d(μ₃) = d(μ₁)/d(μ₂) · d(μ₂)/d(μ₃) a.e. | 从零构造 |
| C4 | `rnDeriv_inverse` | (dμ/dν)⁻¹ =ᵐ dν/dμ | API + 从零验证 |
| C5 | `rnDeriv_pos_of_abs_cont` | μ ≪ ν → rnDeriv > 0 a.e. [μ] | 从零构造 |

#### Part D: 乘积测度与 Tonelli 定理 (从零组装)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| D1 | `prod_measure_def` | μ.prod ν 的构造与基本性质 | 组装 |
| D2 | `prod_measure_rect` | (μ.prod ν)(S × T) = μ(S) · ν(T) | API 组装 |
| D3 | `tonelli_lintegral` | ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f(x,y) ∂ν ∂μ | **从零**: 非负可测 |
| D4 | `tonelli_measurable` | x ↦ ∫⁻ y, f(x,y) ∂ν 可测 | 从零构造 |

#### Part E: Fubini 定理 (核心证明)
| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| E1 | `integrable_prod_iff` | f 在 μ.prod ν 下可积 ↔ 迭代积分有限 | API + 从零验证 |
| E2 | `fubini_integral` | ∫ f ∂(μ.prod ν) = ∫∫ f(x,y) ∂ν ∂μ | **核心证明**: 从 Tonelli 推出 |
| E3 | `fubini_integral_symm` | = ∫∫ f(x,y) ∂μ ∂ν (交换积分顺序) | 从零: 对称版 |
| E4 | `integral_prod_swap` | 交换变量 (x,y) ↔ (y,x) | 从零构造 |

#### Part F: 例子与应用 (≥3 项)
| # | 名称 | 内容 |
|---|------|------|
| F1 | KL 散度定义 | KL(P‖Q) = ∫ log(dP/dQ) dP ← Radon-Nikodym |
| F2 | 卷积公式 | (f*g)(x) = ∫ f(x-y)g(y) dy ← Fubini |
| F3 | 条件期望 | E[X|Y] = ∫ x · dP_{X|Y}/dP_Y ← Radon-Nikodym |
| F4 | 面积/体积公式 | ∫∫ f(x,y) dxdy ← Fubini (具体计算) |

#### Part G: 扩展注释 + 跨学科映射 [R3.3/R8.3/R8.4]
- **L6 方向**: Radon-Nikodym → Girsanov 定理 → 随机分析; Fubini → 乘积空间上的 Fourier 分析
- **AI/ML**: KL 散度 = ∫ log(dP/dQ) dP; 变分推断 ELBO ← 测度变换; Score Matching ← Girsanov
- **概率论**: 条件期望 = L²-投影 (连接 L5-01); 联合/边际分布 ← 乘积测度 + Fubini
- **统计力学**: Gibbs 测度 ← Radon-Nikodym; 配分函数 ← 乘积测度
- **金融数学**: Black-Scholes ← Girsanov 测度变换; 等价鞅测度 ← μ ≪ ν

### 关键 Mathlib API

| API | 用途 | 模块 |
|-----|------|------|
| `AbsolutelyContinuous μ ν` / `μ ≪ ν` | 绝对连续 | `MeasureTheory.Measure.AbsolutelyContinuous` |
| `MutuallySingular μ ν` / `μ ⟂ₘ ν` | 互奇异 | `MeasureTheory.Measure.MutuallySingular` |
| `HaveLebesgueDecomposition μ ν` | Lebesgue 分解存在 | `MeasureTheory.Measure.Decomposition.Lebesgue` |
| `Measure.rnDeriv μ ν` | Radon-Nikodym 导数 | `MeasureTheory.Measure.Decomposition.RadonNikodym` |
| `Measure.singularPart μ ν` | 奇异部分 | `MeasureTheory.Measure.Decomposition.Lebesgue` |
| `Measure.withDensity ν f` | 密度测度 | `MeasureTheory.Measure.WithDensity` |
| `absolutelyContinuous_iff_withDensity_rnDeriv_eq` | RN 核心等价 | `MeasureTheory.Measure.Decomposition.RadonNikodym` |
| `Measure.prod μ ν` | 乘积测度 | `MeasureTheory.Measure.Prod` |
| `integral_prod` | Fubini 核心 | `MeasureTheory.Integral.Prod` |
| `SFinite μ` | S-有限 (Fubini 条件) | `MeasureTheory.Measure.SFinite` |
| `setLIntegral_rnDeriv` | ∫⁻ rnDeriv = μ | `MeasureTheory.Measure.Decomposition.RadonNikodym` |

### 输入约束表

| 参数 | 约束 | 边界值 |
|------|------|--------|
| `α, β : Type*` | `[MeasurableSpace α/β]` | 离散可测空间 |
| `μ, ν : Measure α` | `[SigmaFinite]` | 有限测度: trivially σ-finite |
| `μ ≪ ν` | 绝对连续 | μ = ν: rnDeriv = 1 a.e. |
| `f : α × β → G` | `Integrable f (μ.prod ν)` | f = 0: 积分 = 0 |
| `[SFinite μ/ν]` | Fubini 条件 | σ-finite → SFinite |

### 不变量

- Lebesgue 分解: μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) (唯一)
- μ ≪ ν ↔ μ.singularPart ν = 0 ↔ ν.withDensity (μ.rnDeriv ν) = μ
- (μ.prod ν)(S × T) = μ(S) · ν(T) (可测矩形)
- Tonelli: 非负可测 → 无需可积性; Fubini: 需要 Integrable

### 回退策略树

```
radon_nikodym + fubini
├─ 路径1 (核心): Lebesgue分解 → RN → 乘积测度 → Tonelli → Fubini (从零组装)
│   ├─ Part B/C: Lebesgue 分解 + RN 等价
│   │   └─ 回退: Mathlib absolutelyContinuous_iff_withDensity_rnDeriv_eq 存在
│   └─ Part D/E: Tonelli → Fubini
│       └─ 回退: Mathlib integral_prod 存在
│
├─ 路径2 (参考): Mathlib API
│   └─ absolutelyContinuous_iff_withDensity_rnDeriv_eq + integral_prod
│   └─ 回退条件: 路径1全部卡死
│
└─ 路径3 (备选): 通过 Hilbert 空间投影 (Riesz 表示)
    └─ L² 投影 → 条件期望 → RN (von Neumann 证法)
    └─ 前置: L5-01 投影完成
```

### 验收标准

| # | 标准 | 违反后果 |
|---|------|---------|
| AC-1 | **0 sorry** | REJECT |
| AC-2 | **Part B/C Lebesgue分解+RN 从零组装**: 不得仅引用 Mathlib | REJECT |
| AC-3 | **Part D/E Tonelli→Fubini 证明链**: 必须展示非负→一般的推导 | REJECT |
| AC-4 | **ENNReal/ℝ 类型安全 [R8.3]**: rnDeriv (ℝ≥0∞) 与 integral (ℝ) 转换无 sorry | REJECT |
| AC-5 | **≥ 3 具体例子** (Part F) | REJECT |
| AC-6 | **跨学科映射 [R3.4]**: AI/ML (KL散度) + 概率论 (条件期望) + 金融 (Girsanov) | REJECT |
| AC-7 | **lake build 0 errors, 0 warnings** | REJECT |

### 难点预警

1. **rnDeriv 取值 ℝ≥0∞**: 不是 ℝ, 需要 ENNReal.toReal 转换才能与 Bochner 积分交互
2. **SFinite vs SigmaFinite**: Fubini 使用更弱的 SFinite, 但 RN 需要 SigmaFinite
3. **withDensity 可测性**: ν.withDensity f 要求 f 可测, 需要 measurable_rnDeriv
4. **Tonelli 到 Fubini**: 从非负 (lintegral) 到一般 (integral) 需要分正负部分
5. **乘积可测空间**: α × β 上的 σ-代数 = 乘积 σ-代数, 需要 `MeasurableSpace.prod`

### 与后续任务接口

| 后续任务 | 复用内容 |
|---------|---------|
| L5-01 Hilbert/谱 | RN → L²-投影 = 条件期望; 测度变换 → 算子谱 |
| L6 模形式 | Petersson 内积 ← L² + 乘积测度; Eisenstein 级数 ← Fubini |
| NM1 测度论 | **俯视性直接复用**: RN + Fubini = NM1 核心内容 |
| NM2 ODE | Picard-Lindelöf ← 不动点 + Fubini (Volterra 方程) |
| Track B Paper | 概率论公理 = 测度论 + RN; 统计推断 ← KL 散度 |

---

## L5 范畴论思维升级 [R7.1]

| 概念 | L4 水平 | L5 升级 |
|------|---------|---------|
| 态射 | AlgHom/AlgEquiv (代数态射) | ContinuousLinearMap, adjoint (分析态射) |
| 反变函子 | fixingSubgroup/fixedField | Riesz 表示 (V → V*), adjoint (A → A†) |
| Filter | ae, Tendsto, atTop, 𝓝 | + inner_product filter, spectral filter |
| 类型嵌套 | IntermediateField, FixedField, OrderIso | eigenspace, PiLp, rnDeriv, Measure.prod |
| 抽象层级 | Field → Extension → GaloisGroup | InnerProductSpace → LinOp → Spectrum → Decomposition |
| 格操作 | (IntermediateField)ᵒᵈ ≃o Subgroup | Submodule lattice (orthogonal complement) |

---

*v1.0: L5 spec 初版。L5-01 Hilbert/谱定理 + L5-02 Radon-Nikodym/Fubini。2026-03-12*
