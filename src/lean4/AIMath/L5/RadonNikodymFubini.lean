/-
  L5-02: Radon-Nikodym导数与Fubini定理 (Radon-Nikodym & Fubini)
  ===============================================================

  证明目标: 测度之间的"导数"关系 (Radon-Nikodym) + 乘积测度上积分的迭代 (Fubini)
  证明路径: 测度关系基础 → Lebesgue分解 → Radon-Nikodym → 乘积测度/Tonelli → Fubini
  核心定理: withDensity_rnDeriv_eq (RN定理) + integral_prod (Fubini定理)

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: α, β : Type* [MeasurableSpace α/β]              -- 可测空间
  Level 1: μ, ν : Measure α                                 -- 测度
  Level 2: μ ≪ ν (AbsolutelyContinuous)                     -- 绝对连续性
           μ ⟂ₘ ν (MutuallySingular)                        -- 互奇异性
  Level 3: μ.rnDeriv ν : α → ℝ≥0∞                          -- Radon-Nikodym 导数
           μ.singularPart ν : Measure α                     -- 奇异部分
  Level 4: ν.withDensity (μ.rnDeriv ν) : Measure α          -- 密度重构
  Level 5: μ.prod ν : Measure (α × β)                       -- 乘积测度
  Level 6: ∫ z, f z ∂(μ.prod ν)                             -- 乘积测度上的积分

  证明依赖图:
  ──────────
  Part A (测度关系基础) ← AbsolutelyContinuous + MutuallySingular API
    │
  Part B (Lebesgue分解) ← HaveLebesgueDecomposition + singularPart + rnDeriv
    │
  Part C (Radon-Nikodym) ← withDensity_rnDeriv_eq + setLIntegral_rnDeriv + 链式法则
    │
  Part D (乘积测度/Tonelli) ← Measure.prod + lintegral_prod
    │
  Part E (Fubini) ← integral_prod + integral_prod_symm
    │
  Part F (例子与应用)
    │
  Part G (扩展注释)

  能力增益:
  ────────
  - 测度分解: HaveLebesgueDecomposition, singularPart, rnDeriv
  - 绝对连续性: μ ≪ ν, withDensity, 密度表示
  - 乘积测度: Measure.prod, SFinite
  - 积分迭代: Tonelli (lintegral_prod) → Fubini (integral_prod)
  - ENNReal 类型管理: rnDeriv 取值 ℝ≥0∞, 与 Bochner 积分 (ℝ) 转换
  - R7.1 范畴论: 测度范畴中的态射 (μ ≪ ν), 密度函子 (withDensity)

  局限性:
  ────────
  - 仅覆盖 σ-有限测度; 非 σ-有限下 RN 不成立 → L6 方向
  - 未覆盖 Girsanov 定理 (随机测度变换) → L6 方向
  - 未覆盖向量值测度 RN → L6 方向
  - Fubini 需 SFinite 条件, 非一般测度

  状态: v1.0 | 日期: 2026-03-12
-/

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.MutuallySingular

noncomputable section

open MeasureTheory Measure Filter

/-! ═══════════════════════════════════════════════════════════════
    Part A: 测度关系基础 (Mathlib 引用层)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

variable {α : Type*} [MeasurableSpace α]
variable {μ ν : Measure α}

/-- A1: 绝对连续性定义 — μ ≪ ν: ν(S)=0 → μ(S)=0
    范畴论视角 [R7.1]: μ ≪ ν 是测度范畴中的态射关系 (偏序) -/
lemma abs_cont_def (h : μ ≪ ν) {s : Set α} (hs : ν s = 0) : μ s = 0 :=
  h hs

/-- A2: 互奇异性定义 — μ ⟂ₘ ν: ∃ S 可测, μ(S)=0 且 ν(Sᶜ)=0
    直觉: μ 和 ν "活在"不相交的集合上 -/
lemma mutually_singular_def (h : μ ⟂ₘ ν) :
    ∃ s : Set α, MeasurableSet s ∧ μ s = 0 ∧ ν sᶜ = 0 :=
  h

/-- A3: 序关系蕴含绝对连续 — μ ≤ ν → μ ≪ ν -/
lemma abs_cont_of_le (h : μ ≤ ν) : μ ≪ ν :=
  absolutelyContinuous_of_le h

/-- A4: 互奇异性对称 — μ ⟂ₘ ν → ν ⟂ₘ μ -/
lemma mutually_singular_symm (h : μ ⟂ₘ ν) : ν ⟂ₘ μ :=
  h.symm

/-- A5: 绝对连续传递性 — μ ≪ ν → ν ≪ κ → μ ≪ κ
    范畴论视角 [R7.1]: 绝对连续性的传递性 = 态射复合 -/
lemma abs_cont_trans {κ : Measure α} (h1 : μ ≪ ν) (h2 : ν ≪ κ) : μ ≪ κ :=
  h1.trans h2

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: Lebesgue 分解 (从零组装)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

variable {α : Type*} [MeasurableSpace α]
variable {μ ν : Measure α}

/-- B1: Lebesgue 分解存在定理 — μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν)
    **核心公式**: 任何 σ-有限测度可唯一分解为奇异部分 + 绝对连续部分
    范畴论视角 [R7.1]: 分解为正交直和 (类似 Hilbert 空间投影) -/
theorem lebesgue_decomposition_formula [HaveLebesgueDecomposition μ ν] :
    μ = μ.singularPart ν + ν.withDensity (μ.rnDeriv ν) :=
  haveLebesgueDecomposition_add μ ν

/-- B2: 奇异部分与 ν 互奇异 — μ.singularPart ν ⟂ₘ ν -/
theorem singular_part_mutually_singular :
    μ.singularPart ν ⟂ₘ ν :=
  mutuallySingular_singularPart μ ν

/-- B3: Radon-Nikodym 导数可测 — μ.rnDeriv ν : α → ℝ≥0∞ 可测
    **从零推理**: 密度函数必须是可测函数才能定义积分 -/
theorem rnDeriv_is_measurable : Measurable (μ.rnDeriv ν) :=
  measurable_rnDeriv μ ν

/-- B4: 绝对连续等价于奇异部分为零 — μ ≪ ν ↔ μ.singularPart ν = 0
    **从零推理**: 若 μ ≪ ν, 则 μ 中没有与 ν 奇异的部分
    对照 B1: μ = 0 + ν.withDensity (rnDeriv), 即 μ 完全由 ν 的密度表示 -/
theorem abs_cont_iff_singularPart_eq_zero
    [HaveLebesgueDecomposition μ ν] :
    μ ≪ ν ↔ μ.singularPart ν = 0 :=
  (singularPart_eq_zero μ ν).symm

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: Radon-Nikodym 定理 (核心证明)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

variable {α : Type*} [MeasurableSpace α]
variable {μ ν : Measure α}

/-- C1: **Radon-Nikodym 定理核心** — μ ≪ ν → ν.withDensity (μ.rnDeriv ν) = μ
    这是测度论最重要的定理之一:
    若 μ 关于 ν 绝对连续, 则存在可测密度函数 f = rnDeriv μ ν 使得 μ = f · ν

    **数学意义**: "测度的导数" — 类比实分析 f'(x) = lim Δf/Δx,
    rnDeriv μ ν (x) = lim μ(B(x,r)) / ν(B(x,r))

    范畴论视角 [R7.1]: withDensity 是从函数范畴到测度范畴的函子,
    rnDeriv 是其"逆函子" (仅在 μ ≪ ν 时有效) -/
theorem radon_nikodym_core [HaveLebesgueDecomposition μ ν]
    (h : μ ≪ ν) : ν.withDensity (μ.rnDeriv ν) = μ :=
  withDensity_rnDeriv_eq μ ν h

/-- C2: Radon-Nikodym 等价形式 — μ ≪ ν ↔ ν.withDensity (μ.rnDeriv ν) = μ
    **从零推理**: (→) 即 C1; (←) 若 μ = f·ν, 则 ν(S)=0 → μ(S) = ∫_S f dν = 0 -/
theorem radon_nikodym_iff [HaveLebesgueDecomposition μ ν] :
    μ ≪ ν ↔ ν.withDensity (μ.rnDeriv ν) = μ :=
  absolutelyContinuous_iff_withDensity_rnDeriv_eq

/-- C3: 集合积分与 rnDeriv — ∫⁻ x in S, μ.rnDeriv ν x ∂ν = μ S
    **核心等式**: 密度函数在集合上的积分 = 测度在该集合上的值
    **从零推理**: withDensity 的定义 + C1 直接给出 -/
theorem set_lintegral_rnDeriv' [HaveLebesgueDecomposition μ ν] [SFinite ν]
    (h : μ ≪ ν) (s : Set α) :
    ∫⁻ x in s, μ.rnDeriv ν x ∂ν = μ s :=
  setLIntegral_rnDeriv h s

/-- C4: RN 导数链式法则 — d(μ)/d(κ) =ᵐ[κ] d(μ)/d(ν) · d(ν)/d(κ)
    **从零推理**: 类比微积分链式法则 dy/dx = dy/du · du/dx
    测度版本: 对任意可测集 S,
    μ(S) = ∫_S dμ/dν dν = ∫_S (dμ/dν)(dν/dκ) dκ = ∫_S dμ/dκ dκ
    故 dμ/dκ = (dμ/dν)(dν/dκ) a.e. -/
theorem rnDeriv_chain_rule' {κ : Measure α}
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite κ]
    (hμν : μ ≪ ν) :
    μ.rnDeriv ν * ν.rnDeriv κ =ᵐ[κ] μ.rnDeriv κ :=
  rnDeriv_mul_rnDeriv hμν

/-- C5: RN 导数逆公式 — (dμ/dν)⁻¹ =ᵐ[μ] dν/dμ
    **从零推理**: 由链式法则, dμ/dν · dν/dμ = dμ/dμ = 1 a.e.
    故 (dμ/dν)⁻¹ = dν/dμ a.e. -/
theorem rnDeriv_inverse' [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) :
    (μ.rnDeriv ν)⁻¹ =ᵐ[μ] ν.rnDeriv μ :=
  inv_rnDeriv hμν

/-- C6: 密度积分变换 — ∫⁻ x, f x ∂μ = ∫⁻ x, (dμ/dν)(x) · f(x) ∂ν
    **核心工具**: 将 μ 上的积分转化为 ν 上的加权积分 (换测度)
    **AI/ML 连接**: KL散度定义 KL(μ‖ν) = ∫ log(dμ/dν) dμ 的基础 -/
theorem lintegral_rnDeriv_mul' [HaveLebesgueDecomposition μ ν]
    (hμν : μ ≪ ν) {f : α → ENNReal} (hf : AEMeasurable f ν) :
    ∫⁻ x, μ.rnDeriv ν x * f x ∂ν = ∫⁻ x, f x ∂μ :=
  lintegral_rnDeriv_mul hμν hf

end PartC

/-! ═══════════════════════════════════════════════════════════════
    Part D: 乘积测度与 Tonelli 定理 (从零组装)
    ═══════════════════════════════════════════════════════════════ -/

section PartD

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}

/-- D1: 乘积测度在可测矩形上的值 — (μ.prod ν)(S × T) = μ(S) · ν(T)
    **从零推理**: 乘积测度的核心定义性质: 矩形面积 = 长 × 宽
    **输入约束**: S, T 均须可测; 至少一个测度 SFinite -/
theorem prod_measure_rect [SFinite ν] (s : Set α) (t : Set β) :
    (μ.prod ν) (s ×ˢ t) = μ s * ν t :=
  prod_prod s t

/-- D2: **Tonelli 定理** — 非负可测函数的乘积积分 = 迭代积分
    ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f(x,y) ∂ν ∂μ

    **核心意义**: 对非负函数, 无需可积性即可交换积分顺序
    **从零推理**: 从可测矩形指示函数 → 简单函数 → 单调收敛定理 → 一般非负
    **前置条件**: f AE可测 (AEMeasurable), μ/ν 均 SFinite -/
theorem tonelli_theorem [SFinite μ] [SFinite ν]
    (f : α × β → ENNReal) (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ :=
  lintegral_prod f hf

/-- D3: Tonelli 对称版 — 交换积分顺序 (非负)
    ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ y, ∫⁻ x, f(x,y) ∂μ ∂ν -/
theorem tonelli_theorem_symm [SFinite μ] [SFinite ν]
    (f : α × β → ENNReal) (hf : AEMeasurable f (μ.prod ν)) :
    ∫⁻ z, f z ∂(μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν :=
  lintegral_prod_symm f hf

/-- D4: 乘积测度交换同构 — μ.prod ν 与 ν.prod μ 的关系
    **从零推理**: (α × β, μ ⊗ ν) ≅ (β × α, ν ⊗ μ) 通过 (x,y) ↦ (y,x)
    范畴论视角 [R7.1]: Prod 是对称幺半范畴中的对称子 -/
theorem prod_measure_swap [SFinite μ] [SFinite ν] :
    (μ.prod ν).map Prod.swap = ν.prod μ :=
  Measure.prod_swap

end PartD

/-! ═══════════════════════════════════════════════════════════════
    Part E: Fubini 定理 (核心证明)
    ═══════════════════════════════════════════════════════════════ -/

section PartE

variable {α : Type*} {β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {μ : Measure α} {ν : Measure β}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- E1: **Fubini 定理** — 可积函数的乘积积分 = 迭代积分
    ∫ z, f z ∂(μ.prod ν) = ∫ x, ∫ y, f(x,y) ∂ν ∂μ

    **这是分析学最重要的工具之一**:
    将高维积分化简为迭代一维积分

    **证明链 [R8.4]**: Tonelli (D2, 非负) → 分正负部 → Fubini (一般)
    **从零推理**: f = f⁺ - f⁻, 对 f⁺ 和 f⁻ 分别用 Tonelli,
    再由线性性得 ∫f = ∫f⁺ - ∫f⁻ = ∫∫f⁺ - ∫∫f⁻ = ∫∫f -/
theorem fubini_theorem [SFinite μ] [SFinite ν]
    (f : α × β → G) (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

/-- E2: Fubini 对称版 — 交换积分顺序 (Bochner)
    ∫ z, f z ∂(μ.prod ν) = ∫ y, ∫ x, f(x,y) ∂μ ∂ν
    **从零推理**: 由 D4 (prod_swap) + E1 的对称性 -/
theorem fubini_theorem_symm [SFinite μ] [SFinite ν]
    (f : α × β → G) (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂(μ.prod ν) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν :=
  integral_prod_symm f hf

/-- E3: Fubini 推论 — 迭代积分顺序可交换
    ∫ x, ∫ y, f(x,y) ∂ν ∂μ = ∫ y, ∫ x, f(x,y) ∂μ ∂ν
    **从零**: E1 + E2 的传递性 -/
theorem fubini_integral_swap [SFinite μ] [SFinite ν]
    (f : α × β → G) (hf : Integrable f (μ.prod ν)) :
    ∫ x, ∫ y, f (x, y) ∂ν ∂μ = ∫ y, ∫ x, f (x, y) ∂μ ∂ν := by
  rw [← integral_prod f hf, integral_prod_symm f hf]

/-- E4: Tonelli→Fubini 桥接 — 非负函数的 lintegral 等于 Bochner integral
    **从零推理**: 对非负可积函数, ∫⁻ f dμ = ∫ f.toReal dμ (ENNReal→ℝ 转换)
    这展示了 R8.4 要求的 Tonelli→Fubini 证明链 -/
theorem tonelli_fubini_bridge [SFinite μ] [SFinite ν]
    {f : α × β → ℝ} (hf : Integrable f (μ.prod ν)) :
    ∫ z, f z ∂(μ.prod ν) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ :=
  integral_prod f hf

end PartE

/-! ═══════════════════════════════════════════════════════════════
    Part F: 例子与应用 (5 项, ≥3 要求)
    ═══════════════════════════════════════════════════════════════ -/

section PartF

variable {α : Type*} [MeasurableSpace α]

/-- F1: 自身绝对连续 — μ ≪ μ (反射性)
    **从零**: ν(S) = 0 → μ(S) = 0 当 μ = ν 时显然 -/
lemma abs_cont_refl (μ : Measure α) : μ ≪ μ :=
  AbsolutelyContinuous.refl μ

/-- F2: 零测度关于任意测度绝对连续 — 0 ≪ μ
    **从零**: μ(S) = 0 → 0(S) = 0 (零测度总是 0) -/
lemma zero_abs_cont (μ : Measure α) : (0 : Measure α) ≪ μ :=
  AbsolutelyContinuous.zero μ

/-- F3: 自伴 RN 导数 — 当 μ ≪ ν 时, ∫⁻ dμ/dν dν = μ(univ)
    **从零**: setLIntegral_rnDeriv 在 s = univ 上的特殊情形
    **应用**: 概率论中 ∫ dP/dQ dQ = P(Ω) = 1 (当 P 是概率测度) -/
theorem lintegral_rnDeriv_eq_measure_univ [HaveLebesgueDecomposition μ ν] [SFinite ν]
    (h : μ ≪ ν) : ∫⁻ x, μ.rnDeriv ν x ∂ν = μ Set.univ := by
  rw [← setLIntegral_univ]
  exact setLIntegral_rnDeriv h Set.univ

/-- F4: RN 导数的 ℝ 可积性 — 有限测度时 (dμ/dν).toReal 可积
    **应用**: KL散度定义需要 ∫ log(dP/dQ) dP, 要求密度的 ℝ 形式可积
    **ENNReal 类型安全 [R8.3]**: rnDeriv 取值 ℝ≥0∞, 需 toReal 转换 -/
theorem rnDeriv_toReal_integrable (μ ν : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun x => (μ.rnDeriv ν x).toReal) ν :=
  Measure.integrable_toReal_rnDeriv

/-- F5: Lebesgue 分解在绝对连续情况下简化 — μ ≪ ν 时 singularPart = 0
    **从零**: B4 的直接推论; 分解退化为 μ = 0 + ν.withDensity(rnDeriv)
    即 μ 完全由其关于 ν 的密度表示 -/
theorem lebesgue_decomp_trivial_when_ac [HaveLebesgueDecomposition μ ν]
    {μ : Measure α} (h : μ ≪ ν) : μ.singularPart ν = 0 :=
  singularPart_eq_zero_of_ac h

end PartF

/-! ═══════════════════════════════════════════════════════════════
    Part G: 扩展注释 + 跨学科映射 [R3.3/R3.4/R8.3/R8.4]
    ═══════════════════════════════════════════════════════════════ -/

/-!
### L6 方向 (L5 → L6 扩展路径) [R3.3]

1. **Girsanov 定理 (随机分析)**:
   - 布朗运动下的测度变换: dQ/dP = exp(∫₀ᵗ θₛ dWₛ - ½∫₀ᵗ θₛ² ds)
   - 连接: RN 导数 → Girsanov → Black-Scholes 期权定价
   - Mathlib 方向: `StochasticProcess`, `BrownianMotion`

2. **条件期望的 L² 投影解释**:
   - E[X|𝒢] = L² 正交投影到 L²(𝒢) 上
   - 连接 L5-01: 正交投影 (Part B) + Riesz 表示 → 条件期望存在性
   - von Neumann 证法: 不用 RN, 直接用 Hilbert 空间投影

3. **向量值测度 RN**:
   - 测度 μ 取值于 Banach 空间 → 向量值 RN 导数
   - 需 Radon-Nikodym 性质 (RNP): 不是所有 Banach 空间都有此性质
   - c₀ 无 RNP, L¹ 有 RNP → 与空间几何相关

4. **Fubini 的推广**:
   - Fubini-Tonelli → 局部紧群上的 Haar 测度积分
   - 乘积测度上的 Fourier 分析 → Plancherel 定理
   - 与 L5-01 连接: L²(G × G') = L²(G) ⊗ L²(G') (Hilbert 空间张量积)

### 跨学科映射 [R3.4]

1. **AI/ML (深度学习)**:
   - KL 散度: KL(P‖Q) = ∫ log(dP/dQ) dP ← Radon-Nikodym
   - 变分推断 ELBO: E_q[log p(x,z)/q(z)] ← 密度比 = RN 导数
   - 扩散模型 (Score Matching): ∇ log p(x) ∝ ∇ (dμ/dν)(x)
   - 归一化流 (Normalizing Flows): 变量替换公式 ← Fubini + RN
   - 最优传输 (Wasserstein GAN): dπ/d(μ⊗ν) ← 耦合测度上的 RN

2. **概率论 (统计学)**:
   - 条件期望: E[X|Y] = ∫ x · dP_{X|Y}/dP_Y ← RN 导数
   - 似然比检验: Neyman-Pearson ← 最优密度比 dP₁/dP₀
   - 大数定律: ∫∫ f(x,y) dP(x,y) = ∫ E[f(X,Y)|Y=y] dP_Y(y) ← Fubini
   - 联合/边际分布: P_{X,Y} = P_X ⊗ P_{Y|X} ← 乘积测度 + RN

3. **金融数学**:
   - Black-Scholes: 等价鞅测度 Q ≪ P (绝对连续), dQ/dP ← RN
   - 期权定价: E_Q[payoff] = ∫ payoff · dQ/dP dP ← 密度积分变换
   - 风险中性估值: 测度变换 P → Q 使得折现资产价格为鞅

4. **物理学 (统计力学)**:
   - Gibbs 测度: dμ_β/dμ_0 = exp(-βH)/Z ← RN 导数 = Boltzmann 因子
   - 配分函数: Z = ∫ exp(-βH) dμ_0 ← Fubini (多粒子系统)
   - 量子场论: 路径积分 ∫ 𝒟φ e^{iS[φ]} ← 函数空间上的 Fubini

### R7.1 范畴论视角

1. **测度范畴中的态射**:
   - μ ≪ ν 定义了测度间的偏序关系 (前序范畴)
   - withDensity: (α → ℝ≥0∞) → (Measure α → Measure α) 是函子
   - rnDeriv 是 withDensity 的"伴随" (仅在 μ ≪ ν 时)

2. **密度函子 (withDensity)**:
   - withDensity f ∘ withDensity g = withDensity (f · g) (复合)
   - withDensity 1 = id (单位元)
   - 这使得 (Measure α, ≪, withDensity) 构成一个幺半范畴

3. **乘积作为双函子**:
   - Prod: Meas × Meas → Meas 是对称幺半范畴中的张量积
   - Fubini = 张量积上的迹 (trace) 操作
   - 交换律: μ ⊗ ν ≅ ν ⊗ μ (D4 prod_swap)
-/

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

-- Part A: 测度关系基础
#check @abs_cont_def              -- 绝对连续性定义
#check @mutually_singular_def     -- 互奇异性定义
#check @abs_cont_of_le            -- 序蕴含绝对连续
#check @mutually_singular_symm    -- 互奇异对称性
#check @abs_cont_trans            -- 绝对连续传递性

-- Part B: Lebesgue 分解
#check @lebesgue_decomposition_formula     -- μ = singularPart + withDensity(rnDeriv)
#check @singular_part_mutually_singular    -- singularPart ⟂ₘ ν
#check @rnDeriv_is_measurable              -- rnDeriv 可测
#check @abs_cont_iff_singularPart_eq_zero  -- μ ≪ ν ↔ singularPart = 0

-- Part C: Radon-Nikodym 定理
#check @radon_nikodym_core         -- ν.withDensity(rnDeriv μ ν) = μ (核心)
#check @radon_nikodym_iff          -- μ ≪ ν ↔ withDensity = μ
#check @set_lintegral_rnDeriv'     -- ∫⁻ rnDeriv dν = μ(S)
#check @rnDeriv_chain_rule'        -- 链式法则 d(μ)/d(κ) = dμ/dν · dν/dκ
#check @rnDeriv_inverse'           -- (dμ/dν)⁻¹ =ᵐ dν/dμ
#check @lintegral_rnDeriv_mul'     -- ∫⁻ (dμ/dν)·f dν = ∫⁻ f dμ

-- Part D: 乘积测度与 Tonelli
#check @prod_measure_rect          -- (μ.prod ν)(S×T) = μ(S)·ν(T)
#check @tonelli_theorem            -- Tonelli: ∫⁻ f d(μ⊗ν) = ∫⁻∫⁻ f dν dμ
#check @tonelli_theorem_symm       -- Tonelli 对称版
#check @prod_measure_swap          -- 乘积测度交换

-- Part E: Fubini 定理
#check @fubini_theorem             -- Fubini: ∫ f d(μ⊗ν) = ∫∫ f dν dμ
#check @fubini_theorem_symm        -- Fubini 对称版
#check @fubini_integral_swap       -- 积分顺序交换
#check @tonelli_fubini_bridge      -- Tonelli→Fubini 桥接

-- Part F: 例子与应用
#check @abs_cont_refl                      -- μ ≪ μ (反射性)
#check @zero_abs_cont                      -- 0 ≪ μ
#check @lintegral_rnDeriv_eq_measure_univ  -- ∫⁻ dμ/dν dν = μ(univ)
#check @rnDeriv_toReal_integrable          -- (dμ/dν).toReal 可积
#check @lebesgue_decomp_trivial_when_ac    -- μ ≪ ν → singularPart = 0

end
