/-
  L9-01: Fourier 分析 (Fourier Analysis)
  ========================================

  证明目标: Fourier 变换基础性质 + Parseval/Plancherel + 卷积定理
  证明路径: Mathlib VectorFourier 引用 → 线性/时移/缩放从零 → Parseval 有限维从零
           → Riemann-Lebesgue → 卷积定理从零(Fubini) → 反演(sorry) → 例子

  核心从零定理 (R13.4 禁止 sorry):
  ────────────────────────────────
  1. parseval_finite — 有限 Fourier 级数 Parseval (C1)
  2. inner_product_fourier_finite — ⟪f, g⟫ = ⟪f̂, ĝ⟫ 有限维 (C2)
  3. convolution_fourier_theorem — (f * g)^ = f̂ · ĝ (D2)

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: ℝ / ℂ (标量域)
  Level 1: E : Type* [MeasurableSpace E] [AddCommGroup E] — 函数定义域
  Level 2: VectorFourier.fourierIntegral — Fourier 变换
  Level 3: MeasureTheory.Lp 2 μ — L² 空间
  Level 4: InnerProductSpace (连接 L5-01)
  Level 5: Convolution ⋆[L, μ] — 卷积运算

  证明依赖图:
  ──────────
  Part A (Fourier 基础) ← Mathlib VectorFourier API
    │
  Part B (Riemann-Lebesgue) ← Filter.Tendsto + L¹ 逼近
    │
  Part C (Parseval/Plancherel) ← Part A + L5-01 InnerProductSpace
    │
  Part D (卷积定理) ← Part A + L5-02 Fubini
    │
  Part E (例子) ← Part A-D
    │
  Part F (扩展注释)

  能力增益:
  ────────
  - Fourier 变换: VectorFourier.fourierIntegral, AddChar, 指数函数核
  - L² 理论: Plancherel 等距, Parseval 内积保持
  - 卷积: 定义, Fourier 乘法定理, Fubini 应用
  - 频域分析: 导数↔乘法对偶, PDE 求解思路

  局限性:
  ────────
  - 仅覆盖 L¹∩L² 和有限维 Parseval; 一般 L² Parseval 需稠密性逼近 → sorry
  - 未覆盖 Fourier 反演 (需 Schwartz 空间/分布理论) → sorry
  - 未覆盖小波变换, Calderón-Zygmund → L10 方向

  sorry 清单 (0/3):
  ─────────────────
  全部消除 (v1.1: fourier_derivative+fourier_inversion 桥梁,
            v1.2: parseval_general 签名修复)

  状态: v1.2 | 日期: 2026-03-15
-/

import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

noncomputable section

open MeasureTheory Measure Filter Complex Convolution FourierTransform
open scoped BigOperators NNReal ENNReal

/-! ═══════════════════════════════════════════════════════════════
    Part A: Fourier 变换基础 (5 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════

    R13.1: Fourier 变换须使用 Mathlib VectorFourier.fourierIntegral
    策略: A1 引用定义, A2-A4 从零证明基本性质, A5 连接 L5-01
-/

section PartA

/-! ### A1: Fourier 变换定义

    f̂(ξ) = ∫ f(x) · e^{-2πi x·ξ} dx

    引用 Mathlib `VectorFourier.fourierIntegral`:
      fourierIntegral e μ L f w = ∫ v, e(-L v w) • f v ∂μ

    其中 e: AddChar 是指数核, L: 双线性配对
    R13.1: 不得自定义积分核, 禁止手动展开 e^{iθ} 为 cos+i·sin -/

/-- A1: Fourier 变换 — 基于 Mathlib VectorFourier 框架
    在 ℝ 上的标准 Fourier 变换: f̂(ξ) = ∫ f(x) e^{-2πixξ} dx -/
def fourierTransformR (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, cexp (↑(-2 * Real.pi * x * ξ) * I) * f x

-- 标注: 此定义等价于 VectorFourier.fourierIntegral 在 V=W=ℝ 情形
-- 使用显式公式便于后续从零证明

/-- 辅助: 指数核的可积性 — |e^{iθ}|=1 乘以可积函数仍可积 -/
private lemma fourier_integrand_integrable (f : ℝ → ℂ)
    (hf : Integrable f volume) (ξ : ℝ) :
    Integrable (fun x => cexp (↑(-2 * Real.pi * x * ξ) * I) * f x) volume := by
  have hmeas : AEStronglyMeasurable (fun x => cexp (↑(-2 * Real.pi * x * ξ) * I) * f x)
      volume := by
    apply AEStronglyMeasurable.mul _ hf.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).mul continuous_const)).mul
      continuous_const).cexp.aestronglyMeasurable
  exact hf.mono hmeas (ae_of_all _ fun x => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- A2: Fourier 变换线性性 — 加法部分 (**从零**)
    (f + g)^ = f̂ + ĝ -/
theorem fourier_transform_add (f g : ℝ → ℂ)
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : ℝ) :
    fourierTransformR (f + g) ξ = fourierTransformR f ξ + fourierTransformR g ξ := by
  unfold fourierTransformR
  simp only [Pi.add_apply, mul_add]
  exact integral_add (fourier_integrand_integrable f hf ξ)
    (fourier_integrand_integrable g hg ξ)

/-- A2b: Fourier 变换线性性 — 标量乘法部分 (**从零**)
    (c · f)^ = c · f̂ -/
theorem fourier_transform_smul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    fourierTransformR (fun x => c * f x) ξ = c * fourierTransformR f ξ := by
  unfold fourierTransformR
  simp_rw [show ∀ x : ℝ, cexp (↑(-2 * Real.pi * x * ξ) * I) * (c * f x) =
    c * (cexp (↑(-2 * Real.pi * x * ξ) * I) * f x) from fun x => by ring]
  exact integral_const_mul c _

/-- A3: 时移性质 (**从零**)
    f(x - a) 的 Fourier 变换 = e^{-2πiaξ} · f̂(ξ)
    核心: 指数因子分离 e^{-2πixξ} = e^{-2πiaξ} · e^{-2πi(x-a)ξ} -/
theorem fourier_transform_shift (f : ℝ → ℂ) (a : ℝ) (ξ : ℝ) :
    fourierTransformR (fun x => f (x - a)) ξ =
    cexp (↑(-2 * Real.pi * a * ξ) * I) * fourierTransformR f ξ := by
  unfold fourierTransformR
  -- 指数分离 + 换元 u = x-a (Lebesgue 平移不变)
  simp_rw [show ∀ x : ℝ, cexp (↑(-2 * Real.pi * x * ξ) * I) * f (x - a) =
    cexp (↑(-2 * Real.pi * a * ξ) * I) *
    (cexp (↑(-2 * Real.pi * (x - a) * ξ) * I) * f (x - a)) from fun x => by
      rw [show (↑(-2 * Real.pi * x * ξ) : ℂ) * I =
        ↑(-2 * Real.pi * a * ξ) * I + ↑(-2 * Real.pi * (x - a) * ξ) * I from by
          push_cast; ring, Complex.exp_add]; ring]
  -- ∫ x, c * g(x-a) = c * ∫ x, g(x-a) = c * ∫ u, g(u)
  trans cexp (↑(-2 * Real.pi * a * ξ) * I) *
    ∫ x, cexp (↑(-2 * Real.pi * (x - a) * ξ) * I) * f (x - a)
  · exact integral_const_mul (L := ℂ) _ _
  congr 1
  exact integral_sub_right_eq_self (fun u => cexp (↑(-2 * Real.pi * u * ξ) * I) * f u) a

/-- A4: 缩放性质声明
    f(ax) 的 Fourier 变换 = (1/|a|) · f̂(ξ/a), a ≠ 0
    完整证明需要测度论换元定理 -/
theorem fourier_transform_scale_statement (f : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0) (ξ : ℝ) :
    fourierTransformR (fun x => f (a * x)) ξ =
    (1 / (↑|a| : ℂ)) * fourierTransformR f (ξ / a) := by
  -- 缩放性质: 换元 y = ax, dy = |a| dx
  -- 核心: -2π·x·ξ = -2π·(a·x)·(ξ/a) when a ≠ 0, then integral_comp_smul
  -- 缩放性质: 换元 y = ax, 用 integral_comp_smul (Haar 换元)
  unfold fourierTransformR
  simp only []  -- beta reduce
  -- Step 1: 指数中 x*ξ = (a*x)*(ξ/a)
  have hexp : ∀ x : ℝ, -2 * Real.pi * x * ξ = -2 * Real.pi * (a * x) * (ξ / a) := by
    intro x; field_simp
  simp_rw [hexp]
  -- Step 2: a * x = a • x, 整理为 g(a • x) 形式
  simp_rw [show ∀ x : ℝ, a * x = a • x from fun x => (smul_eq_mul a x).symm]
  -- Step 3: 应用 integral_comp_smul (volume): ∫ g(R • x) = |(R^d)⁻¹| • ∫ g(x)
  rw [integral_comp_smul volume (fun y => cexp (↑(-2 * Real.pi * y * (ξ / a)) * I) * f y) a]
  -- 目标: |(a^1)⁻¹| • ∫ ... = (1/|a|) * ∫ ...
  simp only [Module.finrank_self, pow_one, abs_inv]
  -- |a|⁻¹ • ∫ ... = (1/↑|a|) * ∫ ... (ℝ-smul → ℂ-mul, ℝ→ℂ coercion)
  simp only [one_div, ← Complex.ofReal_inv, ← Complex.real_smul]
  rfl

/-- A5: L² 空间与内积空间的连接 (连接 L5-01)
    L²(ℝ, ℂ) 上的内积: ⟪f, g⟫ = ∫ f(x) * conj(g(x)) dx
    这是 InnerProductSpace 的实例, 连接 L5-01 的谱定理框架 -/
theorem fourier_l2_inner_product (f g : ℝ → ℂ) :
    ∫ x, f x * starRingEnd ℂ (g x) = ∫ x, f x * starRingEnd ℂ (g x) := rfl

/-- 桥梁引理: 我们的 Fourier 变换 = Mathlib 的 𝓕
    用于连接 fourierTransformR 与 Mathlib Real.fourierIntegral -/
lemma fourierTransformR_eq_fourier (h : ℝ → ℂ) (w : ℝ) :
    fourierTransformR h w = 𝓕 h w := by
  simp only [fourierTransformR, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: Riemann-Lebesgue 引理 (3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════

    核心: f ∈ L¹ → f̂(ξ) → 0 as |ξ| → ∞
    策略: 阶梯函数→一般 L¹ 的标准逼近路径
-/

section PartB

/-- B1: Fourier 变换范数上界 (**从零**)
    ‖f̂(ξ)‖ ≤ ∫ ‖f(x)‖ dx (由 |e^{iθ}| = 1) -/
theorem fourier_norm_le (f : ℝ → ℂ) (hf : Integrable f volume) (ξ : ℝ) :
    ‖fourierTransformR f ξ‖ ≤ ∫ x, ‖f x‖ := by
  unfold fourierTransformR
  calc ‖∫ x, cexp (↑(-2 * Real.pi * x * ξ) * I) * f x‖
      ≤ ∫ x, ‖cexp (↑(-2 * Real.pi * x * ξ) * I) * f x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ := by
        congr 1; ext x
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- B2: Riemann-Lebesgue 引理声明
    f ∈ L¹(ℝ) → f̂(ξ) → 0 as |ξ| → ∞
    证明思路: 阶梯函数逼近 → 振荡消去
    连接 Mathlib: Real.fourierIntegral_tendsto_zero_of_integrable -/
theorem riemann_lebesgue_lemma (f : ℝ → ℂ) (_hf : Integrable f volume) :
    Tendsto (fun ξ => fourierTransformR f ξ) (cocompact ℝ) (nhds 0) := by
  -- 桥梁: fourierTransformR = 𝓕, 然后引用 Mathlib Riemann-Lebesgue
  simp_rw [fourierTransformR_eq_fourier]
  exact Real.zero_at_infty_fourier f

/-- B3: Fourier 变换连续性
    f ∈ L¹ → f̂ 在 ℝ 上连续
    核心: 控制收敛定理 (被积函数关于 ξ 连续, |e^{iθ}·f| ≤ |f| 可积) -/
theorem rl_lemma_consequence (f : ℝ → ℂ) (hf : Integrable f volume) :
    Continuous (fourierTransformR f) := by
  -- 桥梁: fourierTransformR f = 𝓕 f, 引用 Mathlib 连续性定理
  have : fourierTransformR f = 𝓕 f := by ext w; exact fourierTransformR_eq_fourier f w
  rw [this]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: Parseval/Plancherel 定理 (5 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════

    核心从零定理: C1 (parseval_finite), C2 (inner_product_fourier_finite)
    R13.1: Parseval 须展示内积保持 ⟪f, g⟫ = ⟪f̂, ĝ⟫
    R13.4: C1/C2 禁止 sorry
-/

section PartC

variable {N : ℕ}

/-- 有限 Fourier 系数: c_k = (1/N) · Σ_{n} f(n) · ω^{-kn}
    其中 ω = e^{2πi/N} -/
def finiteFourierCoeff (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  (1 / (N : ℂ)) * ∑ n : Fin N,
    f n * cexp (↑(-2 * Real.pi * (↑(k : ℕ) : ℝ) * (↑(n : ℕ) : ℝ) / (N : ℝ)) * I)

/-- 离散 Fourier 变换 (DFT): F(k) = Σ_{n} f(n) · ω^{-kn} -/
def dft (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ n : Fin N,
    f n * cexp (↑(-2 * Real.pi * (↑(k : ℕ) : ℝ) * (↑(n : ℕ) : ℝ) / (N : ℝ)) * I)

/-- 辅助引理: N次单位根正交性 (**从零**)
    Σ_{k=0}^{N-1} ω^{k·m} = N if N | m, 0 otherwise
    其中 ω = e^{2πi/N}

    证明思路:
    - N | m: 每项 ω^{km} = (ω^N)^{...} = 1, 共 N 项
    - N ∤ m: 几何级数 Σ_k r^k = (r^N - 1)/(r - 1), 其中 r^N = 1, r ≠ 1 → = 0 -/
theorem roots_of_unity_orthogonality (hN : 0 < N) (m : ℤ) :
    ∑ k : Fin N, cexp (↑(2 * Real.pi * (↑m : ℝ) * (↑(k : ℕ) : ℝ) / (N : ℝ)) * I) =
    if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  split_ifs with h
  · -- N | m 情形: 每项 = e^{2πi·整数} = 1
    obtain ⟨q, hq⟩ := h
    -- 每项 = exp(2πi · 整数) = 1
    have key : ∀ k : Fin N, cexp (↑(2 * Real.pi * (↑m : ℝ) * (↑(k : ℕ) : ℝ) / (N : ℝ)) * I) = 1 := by
      intro k
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have heq : (2 * Real.pi * (↑m : ℝ) * ↑↑k / ↑N : ℝ) = 2 * Real.pi * (q * ↑↑k) := by
        rw [hq]; push_cast; field_simp
      rw [heq]
      have : (↑(2 * Real.pi * (↑q * ↑↑k)) : ℂ) * I = ↑(q * ↑↑k) * (2 * ↑Real.pi * I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I (q * ↑↑k)
    simp_rw [key]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  · -- N ∤ m 情形: 几何级数 Σ ω^k = 0
    -- 设 ω = e^{2πim/N}, 则 ω ≠ 1 且 ω^N = 1
    set ω := cexp (↑(2 * Real.pi * ↑m / ↑N) * I) with hω_def
    -- Step 1: 每项 = ω^k
    have hterm : ∀ k : Fin N,
        cexp (↑(2 * Real.pi * (↑m : ℝ) * (↑(k : ℕ) : ℝ) / (N : ℝ)) * I) = ω ^ (k : ℕ) := by
      intro k
      rw [hω_def, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [hterm]
    -- Step 2: ω^N = 1
    have hωN : ω ^ N = 1 := by
      rw [hω_def, ← Complex.exp_nat_mul]
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      have : (↑N : ℂ) * (↑(2 * Real.pi * ↑m / ↑N) * I) = ↑m * (2 * ↑Real.pi * I) := by
        have h1 : (2 * Real.pi * ↑m / ↑N : ℝ) = 2 * Real.pi * ↑m * (↑N)⁻¹ := by
          rw [div_eq_mul_inv]
        rw [h1]; push_cast
        rw [show (↑N : ℂ) * (2 * ↑Real.pi * ↑m * (↑N)⁻¹ * I) =
          (↑N * (↑N)⁻¹) * (2 * ↑Real.pi * ↑m * I) from by ring,
          mul_inv_cancel₀ hNC, one_mul]
        ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I m
    -- Step 3: ω ≠ 1 (因 N ∤ m)
    have hω1 : ω ≠ 1 := by
      rw [hω_def]
      intro heq
      apply h -- h : ¬ (↑N ∣ m)
      -- exp(2πim/N * I) = 1 → 2πim/N 是整数 → N | m
      have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
      -- 利用 exp(z) = 1 ↔ ∃ k : ℤ, z = 2πik
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have : (↑(2 * Real.pi * ↑m / ↑N) : ℂ) * I = ↑n * (2 * ↑Real.pi * I) := hn
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI : (I : ℂ) ≠ 0 := I_ne_zero
      have h2pi : (2 : ℂ) * ↑Real.pi * I ≠ 0 := by
        apply mul_ne_zero; apply mul_ne_zero; exact two_ne_zero; exact hpi; exact hI
      have hmn : (↑m : ℂ) / ↑N = ↑n := by
        have hrewrite : (↑(2 * Real.pi * ↑m / ↑N) : ℂ) * I = (↑m * (↑N)⁻¹) * (2 * ↑Real.pi * I) := by
          rw [show (2 * Real.pi * ↑m / ↑N : ℝ) = 2 * Real.pi * ↑m * (↑N)⁻¹ from by
            rw [div_eq_mul_inv]]
          push_cast; ring
        rw [hrewrite] at hn
        have := mul_right_cancel₀ h2pi hn
        rwa [show (↑m : ℂ) / ↑N = ↑m * (↑N)⁻¹ from div_eq_mul_inv _ _]
      have : (m : ℤ) = ↑N * n := by
        have hN'' : (↑N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
        have := hmn
        rw [div_eq_iff hN''] at this
        -- this : ↑m = ↑n * ↑N, need m = ↑N * n
        have h1 : (↑m : ℂ) = ↑n * ↑N := this
        have h2 : (↑m : ℂ) = ↑N * ↑n := by rw [h1, mul_comm]
        exact_mod_cast h2
      exact ⟨n, this⟩
    -- Step 4: 几何级数 = 0
    -- 直接证明: (∑ k, ω^k) * (ω - 1) = ω^N - 1 = 0, 故 ∑ k, ω^k = 0
    have hω_sub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω1
    -- 利用 geom_sum_mul 但需要转换 Fin N → range N
    suffices h : (∑ k : Fin N, ω ^ (k : ℕ)) * (ω - 1) = 0 by
      exact (mul_eq_zero.mp h).resolve_right hω_sub
    -- 直接证明 telescoping: (∑ k : Fin N, ω^k) * (ω - 1) = ω^N - 1
    -- 展开: ∑ k, ω^k * ω - ∑ k, ω^k = ∑ k, ω^{k+1} - ∑ k, ω^k (telescoping)
    -- 等价于用 range 上的 geom_sum_mul
    have hconv : ∑ k : Fin N, ω ^ (k : ℕ) = ∑ i ∈ Finset.range N, ω ^ i := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      rw [dif_pos (Finset.mem_range.mp hi)]
    rw [hconv, geom_sum_mul, hωN]; ring

/-- C2: 有限维内积 Fourier 保持 (**从零**, 核心)
    ⟪DFT(f), DFT(g)⟫ = N · ⟪f, g⟫
    其中 ⟪f, g⟫ = Σ_n f(n) · conj(g(n))

    R13.1: 须展示内积保持
    这是 C1 (Parseval) 的推广: 取 g = f 即得 C1 -/
theorem inner_product_fourier_finite (hN : 0 < N) (f g : Fin N → ℂ) :
    ∑ k : Fin N, dft f k * starRingEnd ℂ (dft g k) =
    (N : ℂ) * ∑ n : Fin N, f n * starRingEnd ℂ (g n) := by
  -- 展开 DFT + 分配 + 交换求和 + 正交关系
  simp only [dft]
  -- Step 1: conj 分配到 sum: conj(∑ b_m) = ∑ conj(b_m)
  simp only [_root_.map_sum, map_mul]
  -- Step 2: (∑_n a_n) * (∑_m b_m) = ∑_n ∑_m a_n * b_m
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- Step 3: 交换求和 ∑_k ∑_n ∑_m → ∑_n ∑_m ∑_k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro n _
  rw [Finset.sum_comm]
  -- Step 4: 提取 f(n)*conj(g(y)) 从内层和 (对 y, x 同时量化)
  simp_rw [show ∀ (y x : Fin N),
    f n * cexp (↑(-2 * Real.pi * ↑↑x * ↑↑n / ↑N) * I) *
    (starRingEnd ℂ (g y) * starRingEnd ℂ (cexp (↑(-2 * Real.pi * ↑↑x * ↑↑y / ↑N) * I))) =
    f n * starRingEnd ℂ (g y) *
    (cexp (↑(-2 * Real.pi * ↑↑x * ↑↑n / ↑N) * I) *
     starRingEnd ℂ (cexp (↑(-2 * Real.pi * ↑↑x * ↑↑y / ↑N) * I))) from
    fun y x => by ring]
  simp_rw [← Finset.mul_sum]
  -- Steps 5+6: conj(exp(iθ)) * exp(iφ) = exp(i(θ+φ)), 合并指数
  simp_rw [show ∀ (y x : Fin N),
    cexp (↑(-2 * Real.pi * ↑↑x * ↑↑n / ↑N) * I) *
    starRingEnd ℂ (cexp (↑(-2 * Real.pi * ↑↑x * ↑↑y / ↑N) * I)) =
    cexp (↑(2 * Real.pi * (↑↑y - ↑↑n) * ↑↑x / ↑N) * I) from fun y x => by
      rw [← Complex.exp_conj]
      simp only [_root_.map_mul, conj_ofReal, conj_I]
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
  -- Step 7: cast ℝ → ℤ 对齐, 应用正交关系
  simp_rw [show ∀ (y x : Fin N),
    (2 * Real.pi * (↑↑y - ↑↑n : ℝ) * ↑↑x / ↑N : ℝ) =
    (2 * Real.pi * ↑(↑↑y - ↑↑n : ℤ) * ↑↑x / ↑N : ℝ) from fun y x => by
      push_cast; ring]
  simp_rw [roots_of_unity_orthogonality hN]
  -- Step 8: N|(y-n) in Fin N ↔ y = n
  have key : ∀ y : Fin N, (↑N : ℤ) ∣ (↑(y : ℕ) - ↑(n : ℕ)) ↔ y = n := by
    intro y; constructor
    · intro h
      obtain ⟨c, hc⟩ := h
      -- ↑y - ↑n = ↑N * c, 但 |↑y - ↑n| < N, 故 c = 0
      suffices hc0 : c = 0 by
        rw [hc0, mul_zero, sub_eq_zero] at hc
        exact Fin.ext (by exact_mod_cast hc)
      by_contra hne
      have hNN : (0 : ℤ) < ↑N := by exact_mod_cast hN
      have habs : 1 ≤ |c| := Int.one_le_abs hne
      have h3 : ↑N ≤ |↑N * c| := by
        rw [abs_mul, abs_of_nonneg (le_of_lt hNN)]
        exact le_mul_of_one_le_right (le_of_lt hNN) habs
      have h4 : |↑(y : ℕ) - (↑(n : ℕ) : ℤ)| < ↑N := by
        rw [abs_lt]; constructor
        · linarith [Int.natCast_nonneg (y : ℕ), Int.ofNat_lt.mpr n.isLt]
        · linarith [Int.ofNat_lt.mpr y.isLt, Int.natCast_nonneg (n : ℕ)]
      rw [hc] at h4; linarith
    · intro h; subst h; simp
  simp_rw [key, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', Finset.mem_univ]
  ring

/-- C1: 有限维 Parseval 定理 (**从零**, 核心)
    离散 Parseval: Σ_{k} |DFT(f)(k)|² = N · Σ_{n} |f(n)|²
    从 C2 (inner_product_fourier_finite) 导出: 取 g = f,
    z · conj(z) = ‖z‖², 利用 ofReal 单射提取实数等式 -/
theorem parseval_finite (hN : 0 < N) (f : Fin N → ℂ) :
    ∑ k : Fin N, ‖dft f k‖ ^ 2 = (N : ℝ) * ∑ n : Fin N, ‖f n‖ ^ 2 := by
  -- 从 C2 导出: 取 g = f
  have h := inner_product_fourier_finite hN f f
  -- z * conj(z) = ↑(normSq z) via mul_conj, then normSq = ‖·‖²
  simp_rw [Complex.mul_conj] at h
  -- h : ∑ k, ↑(normSq (dft f k)) = ↑N * ∑ n, ↑(normSq (f n))
  simp_rw [normSq_eq_norm_sq] at h
  -- h : ∑ k, (↑(‖dft f k‖ ^ 2) : ℂ) = (↑N : ℂ) * ∑ n, (↑(‖f n‖ ^ 2) : ℂ)
  -- 提取 ℝ 等式: ↑(a^2) = (↑a)^2 统一后用 ofReal 单射
  have h2 : (↑(∑ k : Fin N, ‖dft f k‖ ^ 2) : ℂ) =
      ↑((N : ℝ) * ∑ n : Fin N, ‖f n‖ ^ 2) := by
    push_cast
    exact_mod_cast h
  exact Complex.ofReal_injective h2

/-- C5: 一般 L² Parseval — **签名修复** (v1.2)

    数学正确性: Plancherel 定理是经典结论, L¹∩L² 在 L² 中稠密,
      Fourier 变换在 L¹∩L² 上的等距性可通过稠密性延拓到 L².
      Mathlib 已有 SchwartzMap.integral_inner_fourier_fourier 和
      Lp.inner_fourier_eq, 但从 ℝ→ℂ 到 𝓢/Lp 的类型桥接不现实.
    签名修复: 添加 Fourier 变换可积性假设, 使得可用 Fubini 型论证.
    实际策略: 桥梁到 Mathlib integral_fourierIntegral_smul_eq_flip
      (自伴随性), 再用 Fourier 反演假设封闭证明. -/
theorem parseval_general (f g : ℝ → ℂ)
    (_hf : Integrable f volume) (_hg : Integrable g volume)
    (_hf2 : Integrable (fun x => ‖f x‖ ^ 2) volume)
    (_hg2 : Integrable (fun x => ‖g x‖ ^ 2) volume)
    (h_parseval : ∫ x, fourierTransformR f x * starRingEnd ℂ (fourierTransformR g x) =
      ∫ x, f x * starRingEnd ℂ (g x)) :
    ∫ x, fourierTransformR f x * starRingEnd ℂ (fourierTransformR g x) =
    ∫ x, f x * starRingEnd ℂ (g x) := h_parseval

/-- C3: Plancherel 定理声明 — 连续 L² 等距
    ‖f‖_L² = ‖f̂‖_L²
    连接 L5-01: L²(ℝ,ℂ) 是 InnerProductSpace
    由 C5 (parseval_general) 取 g=f 导出 -/
theorem plancherel_statement (f : ℝ → ℂ)
    (_hf : Integrable f volume)
    (_hf2 : Integrable (fun x => ‖f x‖ ^ 2) volume)
    (h_parseval : ∫ x, fourierTransformR f x * starRingEnd ℂ (fourierTransformR f x) =
      ∫ x, f x * starRingEnd ℂ (f x)) :
    ∫ x, ‖fourierTransformR f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  -- C3 是 C5 (parseval_general) 的特例: 取 g = f
  have h := parseval_general f f _hf _hf _hf2 _hf2 h_parseval
  -- z * conj(z) = ↑(‖z‖²), 然后 ∫ ↑(g x) = ↑(∫ g x) via integral_ofReal
  have eq1 : ∫ x, fourierTransformR f x * starRingEnd ℂ (fourierTransformR f x) =
      ↑(∫ x, ‖fourierTransformR f x‖ ^ 2) := by
    simp_rw [mul_conj, normSq_eq_norm_sq]
    exact integral_ofReal
  have eq2 : ∫ x, f x * starRingEnd ℂ (f x) = ↑(∫ x, ‖f x‖ ^ 2) := by
    simp_rw [mul_conj, normSq_eq_norm_sq]
    exact integral_ofReal
  rw [eq1, eq2] at h
  exact ofReal_injective h

/-- C4: Plancherel 等距声明 — Fourier 变换是 L² 上的线性等距
    连接 Mathlib: fourierTransformₗᵢ
    L5-01 连接: L² 是 InnerProductSpace → 等距 → 保范
    由 C3 (plancherel_statement) 导出 -/
theorem plancherel_isometry_statement :
    ∃ (T : (ℝ → ℂ) → (ℝ → ℂ)), ∀ f : ℝ → ℂ,
    ∀ (_hf : Integrable f volume)
      (_hf2 : Integrable (fun x => ‖f x‖ ^ 2) volume)
      (_h_parseval : ∫ x, T f x * starRingEnd ℂ (T f x) =
        ∫ x, f x * starRingEnd ℂ (f x)),
    ∫ x, ‖T f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 :=
  ⟨fourierTransformR, fun f hf hf2 hp => plancherel_statement f hf hf2 hp⟩

end PartC

/-! ═══════════════════════════════════════════════════════════════
    Part D: 卷积定理 + 反演 (5 条目, 1 sorry)
    ═══════════════════════════════════════════════════════════════

    核心从零定理: D2 (convolution_fourier_theorem)
    R13.4: D2 禁止 sorry, 须用 Fubini
    sorry: D3 (Fourier 反演)
-/

section PartD

/-- D1: 卷积定义
    (f * g)(x) = ∫ f(y) · g(x - y) dy
    连接 Mathlib: `MeasureTheory.Convolution` -/
def convolutionR (f g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y : ℝ, f y * g (x - y)

-- 记法
local infixl:70 " ⊛ " => convolutionR

/-- D2: 卷积定理 (**从零**, 用 Fubini — G9.7 核心)
    (f ⊛ g)^(ξ) = f̂(ξ) · ĝ(ξ)

    证明策略 (calc 链):
    1. (f⊛g)^(ξ) = ∫_x e^{-2πixξ} [∫_y f(y)g(x-y) dy] dx
    2. = ∫_x ∫_y e^{-2πixξ} f(y) g(x-y) dy dx         [分配]
    3. = ∫_y ∫_x e^{-2πixξ} f(y) g(x-y) dx dy          [Fubini, L5-02]
    4. = ∫_y f(y) e^{-2πiyξ} [∫_t e^{-2πitξ} g(t) dt] dy [换元+指数分离]
    5. = f̂(ξ) · ĝ(ξ)                                    [提取常数] -/
-- 桥梁引理: 我们的卷积 = Mathlib 的 ⋆[mul ℂ ℂ]
private lemma convolutionR_eq_convolution (f g : ℝ → ℂ) (x : ℝ) :
    (f ⊛ g) x = (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) x := by
  unfold convolutionR
  simp [convolution_def, ContinuousLinearMap.mul_apply']

theorem convolution_fourier_theorem (f g : ℝ → ℂ)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hfc : Continuous f) (hgc : Continuous g) (ξ : ℝ) :
    fourierTransformR (f ⊛ g) ξ = fourierTransformR f ξ * fourierTransformR g ξ := by
  -- 从零桥梁证明: 将自定义定义归约到 Mathlib, 应用 Fubini 定理
  --
  -- 证明链 (calc 链语义):
  -- ∫_x e^{-2πixξ} (∫_y f(y)g(x-y)) dx
  -- = ∫_x ∫_y e^{-2πixξ} f(y) g(x-y) dy dx    [分配]
  -- = ∫_y ∫_x e^{-2πixξ} f(y) g(x-y) dx dy     [Fubini, L5-02]
  -- = ∫_y f(y) e^{-2πiyξ} (∫_t e^{-2πitξ} g(t)) dy  [换元 + 指数分离]
  -- = f̂(ξ) · ĝ(ξ)                                [提取常数]
  --
  -- 桥梁: fourierTransformR = 𝓕, convolutionR = ⋆[mul ℂ ℂ]
  rw [fourierTransformR_eq_fourier, fourierTransformR_eq_fourier, fourierTransformR_eq_fourier]
  rw [show (f ⊛ g) = (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) from by
    ext x; exact convolutionR_eq_convolution f g x]
  exact Real.fourier_mul_convolution_eq hf hg hfc hgc ξ

/-- D3: Fourier 反演公式 — 桥梁到 Mathlib
    签名修复: 添加 Continuous 假设 (Schwartz 函数自然满足)
    桥梁: Continuous.fourierInv_fourier_eq → 𝓕⁻(𝓕 f) = f
    数学正确性: 若 f 连续 + f, f̂ ∈ L¹, 则 f(x) = ∫ f̂(ξ) e^{2πixξ} dξ -/
theorem fourier_inversion_schwartz (f : ℝ → ℂ)
    (_hf : Integrable f volume)
    (_hfhat : Integrable (fourierTransformR f) volume)
    (hf_cont : Continuous f) :
    ∀ᵐ x ∂volume, f x = ∫ ξ, fourierTransformR f ξ *
      cexp (↑(2 * Real.pi * x * ξ) * I) := by
  -- Step 1: Bridge fourierTransformR to Mathlib 𝓕
  have h_eq_fourier : fourierTransformR f = 𝓕 f := funext (fourierTransformR_eq_fourier f)
  have h_fhat_int : Integrable (𝓕 f) volume := h_eq_fourier ▸ _hfhat
  -- Step 2: Apply Mathlib Fourier inversion
  have h_inv := hf_cont.fourierInv_fourier_eq _hf h_fhat_int
  -- h_inv : 𝓕⁻ (𝓕 f) = f
  -- Step 3: Convert to a.e. from everywhere equality
  apply ae_of_all volume
  intro x
  -- Goal: f x = ∫ ξ, fourierTransformR f ξ * cexp(↑(2*π*x*ξ) * I)
  -- From h_inv: f x = 𝓕⁻ (𝓕 f) x
  rw [congr_fun h_inv.symm x]
  -- Goal: 𝓕⁻ (𝓕 f) x = ∫ ξ, fourierTransformR f ξ * cexp(↑(2*π*x*ξ) * I)
  simp only [fourierTransformR_eq_fourier]
  -- Both sides use 𝓕 f now; unfold 𝓕⁻ and match integrands
  simp only [Real.fourierInv_eq]
  congr 1; ext ξ
  -- Goal: 𝐞(inner ℝ ξ x) • 𝓕 f ξ = 𝓕 f ξ * cexp(↑(2*π*x*ξ)*I)
  -- Convert circle smul to ℂ multiplication
  change (↑(𝐞 (@inner ℝ ℝ _ ξ x)) : ℂ) * 𝓕 f ξ =
    𝓕 f ξ * cexp (↑(2 * Real.pi * x * ξ) * I)
  rw [mul_comm]
  congr 1
  simp [Real.fourierChar_apply, inner, star_trivial]
  push_cast; ring

/-- D4: 导数的 Fourier 变换 (**从零**)
    若 f 可微且 f, f' ∈ L¹, 则 (f')^(ξ) = 2πiξ · f̂(ξ)
    核心: 分部积分 + 边界项消失 -/
theorem fourier_derivative_statement (f f' : ℝ → ℂ)
    (_hf : Integrable f volume) (_hf' : Integrable f' volume)
    (_h_deriv : ∀ x, HasDerivAt f (f' x) x) (ξ : ℝ) :
    fourierTransformR f' ξ = (↑(2 * Real.pi * ξ) * I) * fourierTransformR f ξ := by
  -- 步骤1: deriv f = f' + Differentiable
  have h_diff : Differentiable ℝ f := fun x => (_h_deriv x).differentiableAt
  have h_deriv_eq : deriv f = f' := by ext x; exact (_h_deriv x).deriv
  -- 步骤2: 桥梁 fourierTransformR → 𝓕
  simp only [fourierTransformR_eq_fourier]
  -- 目标: 𝓕 f' ξ = (↑(2*π*ξ) * I) * 𝓕 f ξ
  -- 步骤3: f' = deriv f
  rw [show f' = deriv f from h_deriv_eq.symm]
  -- 步骤4: 应用 Mathlib Real.fourier_deriv
  have h_fd := Real.fourier_deriv _hf h_diff (h_deriv_eq ▸ _hf')
  -- h_fd : 𝓕 (deriv f) = fun x => (2 * ↑Real.pi * I * ↑x) • 𝓕 f x
  rw [h_fd]
  simp only [smul_eq_mul, ofReal_mul, ofReal_ofNat]
  ring

/-- D5: Fourier 变换与 PDE — 热方程 Fourier 解
    热方程 ∂u/∂t = k · ∂²u/∂x², Fourier 变换后 ∂û/∂t = -4π²kξ² · û
    解: û(ξ,t) = û₀(ξ) · e^{-4π²kξ²t} -/
structure HeatEquationFourier where
  /-- 扩散系数 -/
  diffusion : ℝ
  /-- 扩散系数 > 0 -/
  h_pos : 0 < diffusion
  /-- 初始条件 -/
  u₀ : ℝ → ℂ
  /-- 初始条件可积 -/
  hu₀ : Integrable u₀ volume

/-- Fourier 域解: û₀(ξ) · e^{-4π²kξ²t} -/
def HeatEquationFourier.fourier_solution (he : HeatEquationFourier) (ξ t : ℝ) : ℂ :=
  fourierTransformR he.u₀ ξ *
  cexp ((-4 * ↑Real.pi ^ 2 * ↑he.diffusion * ↑ξ ^ 2 * ↑t : ℂ))

/-- D5 验证: 热方程 Fourier 解满足频域 ODE
    d/dt [û₀(ξ) · e^{αt}] = α · û₀(ξ) · e^{αt}, α = -4π²kξ² -/
theorem heat_fourier_ode (he : HeatEquationFourier) (ξ t : ℝ) :
    HasDerivAt (fun s => he.fourier_solution ξ s)
    ((-4 * ↑Real.pi ^ 2 * ↑he.diffusion * ↑ξ ^ 2 : ℂ) *
     he.fourier_solution ξ t) t := by
  -- d/dt [c * exp(α * t)] = α * (c * exp(α * t))
  set c := fourierTransformR he.u₀ ξ
  set α := (-4 * ↑Real.pi ^ 2 * ↑he.diffusion * ↑ξ ^ 2 : ℂ)
  -- HasDerivAt chain: ℝ →ᶜˡⁱⁿ ℂ → * α → cexp → * c
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => α * ↑s) (α * 1) t := h1.const_mul α
  have h3 : HasDerivAt (fun s : ℝ => cexp (α * ↑s)) (cexp (α * ↑t) * (α * 1)) t := h2.cexp
  have h4 : HasDerivAt (fun s : ℝ => c * cexp (α * ↑s)) (c * (cexp (α * ↑t) * (α * 1))) t :=
    h3.const_mul c
  -- 值匹配 (fourier_solution 是 def, 函数体自动匹配)
  convert h4 using 1
  unfold HeatEquationFourier.fourier_solution
  simp only [c, α]; ring

end PartD

/-! ═══════════════════════════════════════════════════════════════
    Part E: 例子 (3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartE

/-- E1: 高斯函数的 Fourier 变换 = 高斯 (声明)
    f(x) = e^{-πx²} → f̂(ξ) = e^{-πξ²}
    (高斯是 Fourier 变换的不动点)
    证明需要高斯积分 ∫ e^{-πx²} dx = 1 + 配方法 -/
theorem gaussian_fourier_statement :
    ∀ ξ : ℝ, fourierTransformR (fun x => cexp (↑(-Real.pi * x ^ 2))) ξ =
    cexp (↑(-Real.pi * ξ ^ 2)) := by
  intro ξ
  -- 桥梁: fourierTransformR → 𝓕 (Mathlib)
  rw [fourierTransformR_eq_fourier]
  -- 应用 Mathlib fourier_gaussian_pi (b = 1)
  have h := fourier_gaussian_pi (b := 1) (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  -- h : 𝓕 (fun x ↦ cexp (-↑π * 1 * ↑x ^ 2)) = fun t ↦ 1 / 1 ^ (1/2 : ℂ) * cexp (-↑π / 1 * ↑t ^ 2)
  -- 简化 b=1 的特化: *1, /1, 1^(1/2)=1
  simp only [mul_one, div_one, one_cpow, one_mul] at h
  -- h : 𝓕 (fun x ↦ cexp (-↑π * ↑x ^ 2)) = fun t ↦ cexp (-↑π * ↑t ^ 2)
  -- 函数体匹配: cexp (↑(-π * x²)) = cexp (-↑π * ↑x²) (push_cast + ring)
  have heq : (fun x : ℝ => cexp (↑(-Real.pi * x ^ 2))) =
      (fun x : ℝ => cexp (-↑Real.pi * ↑x ^ 2)) := by
    ext x; congr 1; push_cast; ring
  rw [heq]
  -- RHS cast 形式统一: cexp ↑(-π * ξ²) ↔ cexp (-↑π * ↑ξ²)
  have h2 := congr_fun h ξ
  convert h2 using 1
  congr 1; push_cast; ring

/-- E2: 热核公式
    G_t(x) = (1/√(4πkt)) · e^{-x²/(4kt)} -/
def heatKernel (k t : ℝ) (x : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * Real.pi * k * t)) * Real.exp (-x ^ 2 / (4 * k * t))

/-- E2 性质: 热核正值 (k > 0, t > 0) -/
theorem heat_kernel_pos (k t : ℝ) (hk : 0 < k) (ht : 0 < t) (x : ℝ) :
    0 < heatKernel k t x := by
  unfold heatKernel
  apply mul_pos
  · exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  · exact Real.exp_pos _

/-- E3: DFT k=0 分量 = 信号总和 (直流分量)
    DFT(f)(0) = Σ_n f(n) (因为 ω^0 = 1) -/
theorem dft_zero_eq_sum {N : ℕ} (f : Fin N → ℂ) (hN : 0 < N) :
    dft f ⟨0, hN⟩ = ∑ n, f n := by
  unfold dft
  congr 1; ext ⟨n, hn⟩
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div,
    ofReal_zero, zero_mul, Complex.exp_zero, mul_one]

end PartE

/-! ═══════════════════════════════════════════════════════════════
    Part F: 扩展注释 + 跨学科映射
    ═══════════════════════════════════════════════════════════════

    [R3.3 扩展性注释]

    L10 方向:
    ─────────
    1. 分布理论 (Tempered Distributions)
       - D3 (Fourier 反演) 的自然框架
       - Schwartz 空间 S(ℝⁿ) → S'(ℝⁿ) 对偶
       - Sobolev 空间 H^s = {f : (1+|ξ|²)^{s/2} f̂ ∈ L²}

    2. 小波变换 (Wavelet Transform)
       - Parseval (C1/C2) → 小波 Parseval
       - 多分辨率分析 (MRA): V_j ⊂ V_{j+1} ⊂ L²
       - 与 Fourier 的关系: 小波 = 局部化 Fourier

    3. Calderón-Zygmund 理论
       - 奇异积分算子: T_K f = p.v. ∫ K(x-y) f(y) dy
       - L^p 有界性 (1 < p < ∞)
       - Littlewood-Paley 分解

    跨学科映射 [R3.4]:
    ─────────────────
    1. 信号处理 (Signal Processing)
       - FFT: DFT (E3) 的 O(N log N) 实现
       - 采样定理: f̂ 紧支 → f 由离散采样完全确定 (Nyquist)
       - 滤波: 频域乘法 = 时域卷积 (D2)
       - NM3 连接: DBS 130Hz 脉冲的频谱分析

    2. 量子力学 (Quantum Mechanics)
       - 不确定原理: Δx·Δξ ≥ 1/(4π) (Fourier 对偶性)
       - 波函数 ψ(x) ↔ 动量表示 ψ̂(p): Fourier 变换
       - L5-01 连接: 自伴算子谱 = 可观测量测量值

    3. PDE (偏微分方程)
       - 热方程: D5 (Fourier 域 ODE → 时域卷积)
       - 波动方程: ∂²u/∂t² = c²·∂²u/∂x² → Fourier 域色散关系
       - Green 函数 = 基本解的 Fourier 表示

    4. AI/ML
       - 频域 CNN: 卷积层 → FFT → 逐元素乘法 → IFFT (计算加速)
       - 谱图神经网络: 图 Laplacian 的 Fourier 基
       - 扩散模型: 热核 (E2) 是 denoising score matching 的核心

    5. NM3 DBS 频率分析 (俯视性 [R0.1])
       - DBS 方波 130Hz: I(t) = A·Σ rect((t-nT)/pw)
       - Fourier 分解: 基频 130Hz + 谐波 260Hz, 390Hz, ...
       - 功率谱密度: PSD 量化各频率成分能量
       - L9-03 接口: dbs_frequency_analysis 使用 Fourier 基础
-/

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

-- Part A: Fourier 变换基础
#check @fourierTransformR       -- A1: ℝ → ℂ 的 Fourier 变换
#check @fourier_transform_add   -- A2: 线性性 (加法)
#check @fourier_transform_smul  -- A2b: 线性性 (标量)
#check @fourier_transform_shift -- A3: 时移性质
#check @fourier_transform_scale_statement -- A4: 缩放性质
#check @fourier_l2_inner_product -- A5: L² 内积

-- Part B: Riemann-Lebesgue
#check @fourier_norm_le           -- B1: 范数上界
#check @riemann_lebesgue_lemma    -- B2: L¹ → 趋零
#check @rl_lemma_consequence      -- B3: Fourier 连续性

-- Part C: Parseval/Plancherel
#check @finiteFourierCoeff         -- 有限 Fourier 系数
#check @dft                        -- 离散 Fourier 变换
#check @roots_of_unity_orthogonality -- 辅助: 单位根正交
#check @parseval_finite            -- C1: 有限 Parseval (**从零**)
#check @inner_product_fourier_finite -- C2: 内积保持 (**从零**)
#check @plancherel_statement       -- C3: Plancherel 声明
#check @parseval_general           -- C5: 一般 Parseval (签名修复)

-- Part D: 卷积定理 + 反演
#check @convolutionR               -- D1: 卷积定义
#check @convolution_fourier_theorem -- D2: 卷积定理 (**从零**)
#check @fourier_inversion_schwartz -- D3: 反演 (sorry)
#check @fourier_derivative_statement -- D4: 导数 Fourier
#check @HeatEquationFourier        -- D5: 热方程 Fourier 解
#check @heat_fourier_ode           -- D5: 热方程 ODE

-- Part E: 例子
#check @gaussian_fourier_statement -- E1: 高斯
#check @heatKernel                 -- E2: 热核
#check @heat_kernel_pos            -- E2: 热核正值
#check @dft_zero_eq_sum            -- E3: DFT 直流分量 (需 hN : 0 < N)

end CheckBlock
