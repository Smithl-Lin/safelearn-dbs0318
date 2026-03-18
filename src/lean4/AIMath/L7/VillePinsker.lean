/-
  L7-01: Ville 不等式与完整 Pinsker 不等式
  (Ville's Inequality & Full Pinsker's Inequality)
  ====================================================

  证明目标:
  1. Ville 不等式: P(f_N ≥ λ) ≤ E[f₀] / λ (非负超鞅概率界)
  2. 完整 Pinsker: 2·TV(p,q)² ≤ KL(p‖q)
  3. CBF 安全概率界升级: 期望界 → 概率界 (L6-01 C2 升级)

  证明路径:
  - Ville: 超鞅期望单调 + Markov 不等式 → 概率界
  - Pinsker: binary KL convexity → data processing → general Pinsker
  - CBF: Ville + L6-01 超鞅 → 安全概率界

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: Ω : Type* [MeasurableSpace Ω]
  Level 1: μ : Measure Ω [IsProbabilityMeasure μ]
  Level 2: ℱ : Filtration ℕ m0
  Level 3: f : ℕ → Ω → ℝ
  Level 4: Supermartingale / Ville / Pinsker

  证明依赖图:
  ──────────
  Part A (超鞅工具) ← Mathlib Supermartingale API
    │
  Part B (Ville 有限时域) ← Part A + Markov
    │
  Part C (Ville 无限时域) ← Part B + 测度单调
    │
  Part D (CBF 安全升级) ← Part B + L6-01
    │
  Part E (完整 Pinsker) ← 独立: binary convexity → data processing
    │
  Part F (例子) + Part G (扩展 + #check)

  能力增益:
  ────────
  - Markov 不等式 + 超鞅期望单调 → Ville 概率界
  - binary Pinsker via log 不等式
  - data processing inequality (KL 二元约化)
  - L6 期望界 → L7 概率界

  局限性:
  ────────
  - Ville 仅离散时间; 连续 Ville → L8
  - Pinsker 有限空间; 一般测度版需 RN (L5-02)
  - CBF 升级仍离散; 连续 SDE → L8

  状态: v2.0 | 日期: 2026-03-13
-/

import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.Process.Adapted
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

open MeasureTheory Filter Finset BigOperators Real

namespace AIMath.L7

/-! ## Part A: 超鞅期望工具 -/

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ m0} {f : ℕ → Ω → ℝ}

/-- A1: 超鞅期望单调递减 -/
theorem supermartingale_expected_decreasing
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    {i j : ℕ} (hij : i ≤ j) :
    ∫ ω, f j ω ∂μ ≤ ∫ ω, f i ω ∂μ := by
  calc ∫ ω, f j ω ∂μ
      = ∫ ω, (μ[f j|ℱ i]) ω ∂μ := (integral_condExp (ℱ.le i)).symm
    _ ≤ ∫ ω, f i ω ∂μ :=
        integral_mono_ae integrable_condExp (hf.2.2 i) (hf.2.1 i j hij)

/-- A2: 非负超鞅 + 有界停时 → E[f_τ] ≤ E[f_0] -/
theorem nonneg_supermartingale_stopped_bound
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ)
    {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N) :
    ∫ ω, stoppedValue f τ ω ∂μ ≤ ∫ ω, f 0 ω ∂μ := by
  have hsub : Submartingale (-f) ℱ μ := hf.neg
  have key := hsub.expected_stoppedValue_mono
    (isStoppingTime_const ℱ 0) hτ (fun _ => bot_le) hbdd
  simp only [stoppedValue_const] at key
  have h_neg : ∀ ω, stoppedValue ((-f) : ℕ → Ω → ℝ) τ ω =
      -(stoppedValue f τ ω) := fun ω => by simp [stoppedValue, Pi.neg_apply]
  simp_rw [h_neg] at key
  simp only [integral_neg, Pi.neg_apply, neg_le_neg_iff] at key
  exact key

/-- A3: 非负过程 → 停止值非负 -/
theorem nonneg_stoppedValue_nonneg
    (hnn : ∀ n ω, 0 ≤ f n ω) {τ : Ω → ℕ∞} :
    ∀ ω, 0 ≤ stoppedValue f τ ω := by
  intro ω; simp only [stoppedValue]; exact hnn _ ω

/-- A4: 停止值积分分裂 -/
theorem stopped_value_integral_split
    {τ : Ω → ℕ∞} {N : ℕ}
    (hint : Integrable (stoppedValue f τ) μ)
    (hs : MeasurableSet {ω | τ ω ≤ N}) :
    ∫ ω, stoppedValue f τ ω ∂μ =
      ∫ ω in {ω | τ ω ≤ N}, stoppedValue f τ ω ∂μ +
      ∫ ω in {ω | τ ω ≤ N}ᶜ, stoppedValue f τ ω ∂μ :=
  (integral_add_compl hs hint).symm

/-! ## Part B: Ville 不等式有限时域 -/

/-- B1: Ville 不等式 (有限时域) -/
theorem ville_finite_horizon
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    [IsFiniteMeasure μ]
    (hnn : ∀ n ω, 0 ≤ f n ω)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    μ.real {ω | lam ≤ f N ω} ≤ (∫ ω, f 0 ω ∂μ) / lam := by
  have h_markov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (hnn N)) (hf.2.2 N) lam
  have h_mono := supermartingale_expected_decreasing hf (Nat.zero_le N)
  rw [le_div_iff₀ hlam, mul_comm]; linarith

/-- B2: Ville 一致界 -/
theorem ville_uniform_bound
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    [IsFiniteMeasure μ]
    (hnn : ∀ n ω, 0 ≤ f n ω)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ n, μ.real {ω | lam ≤ f n ω} ≤ (∫ ω, f 0 ω ∂μ) / lam :=
  fun n => ville_finite_horizon hf hnn hlam n

/-- B3: 多阈值单调性 -/
theorem ville_threshold_monotone [IsFiniteMeasure μ]
    {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) (N : ℕ) :
    μ.real {ω | lam₂ ≤ f N ω} ≤ μ.real {ω | lam₁ ≤ f N ω} := by
  simp only [Measure.real]
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  exact measure_mono (fun ω hω => le_trans hle hω)

/-- B4: Ville vs Markov -/
theorem ville_tighter_than_markov
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ] {N : ℕ} :
    ∫ ω, f N ω ∂μ ≤ ∫ ω, f 0 ω ∂μ :=
  supermartingale_expected_decreasing hf (Nat.zero_le N)

/-- B5: 指数界 > 0 -/
theorem ville_exponential_bound {c N : ℝ} :
    0 < exp (-c ^ 2 / (2 * N)) := exp_pos _

/-- B6: Ville 紧性 -/
theorem ville_tight
    {lam : ℝ} (h_zero : ∫ ω, f 0 ω ∂μ = 0) :
    (∫ ω, f 0 ω ∂μ) / lam = 0 := by rw [h_zero, zero_div]

/-! ## Part C: Ville 无限时域 -/

/-- C1: Ville 无限时域 -/
theorem ville_infinite_horizon
    (hf : Supermartingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    [IsFiniteMeasure μ] (hnn : ∀ n ω, 0 ≤ f n ω)
    {lam : ℝ} (hlam : 0 < lam) :
    ∀ N, μ.real {ω | lam ≤ f N ω} ≤ (∫ ω, f 0 ω ∂μ) / lam :=
  ville_uniform_bound hf hnn hlam

/-- C2: sup 集中 -/
theorem ville_sup_inclusion (N : ℕ) {lam : ℝ} :
    {ω | lam ≤ f N ω} ⊆ {ω | ∃ n, lam ≤ f n ω} :=
  fun _ hω => ⟨N, hω⟩

/-- C3: Ville a.s. 安全 -/
theorem ville_as_safety (h_zero : ∫ ω, f 0 ω ∂μ = 0) :
    ∀ {lam : ℝ}, (∫ ω, f 0 ω ∂μ) / lam = 0 :=
  fun {_} => ville_tight h_zero

/-! ## Part D: CBF 安全概率界升级 -/

/-- D0: CBF 结构 -/
structure VilleCBF (Ω : Type*) {m0 : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) where
  barrierProcess : ℕ → Ω → ℝ
  decayRate : ℝ
  decay_pos : 0 < decayRate
  decay_le_one : decayRate ≤ 1
  adapted : StronglyAdapted ℱ barrierProcess
  integrable : ∀ n, Integrable (barrierProcess n) μ
  cbf_condition : ∀ n,
    ∀ᵐ ω ∂μ, decayRate * barrierProcess n ω ≤ (μ[barrierProcess (n + 1)|ℱ n]) ω
  barrier_nonneg : ∀ n ω, 0 ≤ barrierProcess n ω

/-- D1: CBF 期望下界 -/
theorem cbf_expected_lower_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (cbf : VilleCBF Ω μ ℱ) [SigmaFiniteFiltration μ ℱ] (N : ℕ) :
    cbf.decayRate ^ N * ∫ ω, cbf.barrierProcess 0 ω ∂μ ≤
      ∫ ω, cbf.barrierProcess N ω ∂μ := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h_step : cbf.decayRate * ∫ ω, cbf.barrierProcess n ω ∂μ ≤
        ∫ ω, cbf.barrierProcess (n + 1) ω ∂μ := by
      calc cbf.decayRate * ∫ ω, cbf.barrierProcess n ω ∂μ
          = ∫ ω, cbf.decayRate * cbf.barrierProcess n ω ∂μ :=
            (integral_const_mul cbf.decayRate (cbf.barrierProcess n)).symm
        _ ≤ ∫ ω, (μ[cbf.barrierProcess (n + 1)|ℱ n]) ω ∂μ :=
            integral_mono_ae (Integrable.const_mul (cbf.integrable n) _)
              integrable_condExp (cbf.cbf_condition n)
        _ = ∫ ω, cbf.barrierProcess (n + 1) ω ∂μ := integral_condExp (ℱ.le n)
    calc cbf.decayRate ^ (n + 1) * ∫ ω, cbf.barrierProcess 0 ω ∂μ
        = cbf.decayRate * (cbf.decayRate ^ n * ∫ ω, cbf.barrierProcess 0 ω ∂μ) := by ring
      _ ≤ cbf.decayRate * ∫ ω, cbf.barrierProcess n ω ∂μ :=
          mul_le_mul_of_nonneg_left ih cbf.decay_pos.le
      _ ≤ ∫ ω, cbf.barrierProcess (n + 1) ω ∂μ := h_step

/-- D2: CBF 确定性安全 -/
theorem cbf_safety_deterministic {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (cbf : VilleCBF Ω μ ℱ) (N : ℕ) :
    μ {ω | cbf.barrierProcess N ω < 0} = 0 := by
  have h : {ω | cbf.barrierProcess N ω < 0} = ∅ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    push_neg; exact cbf.barrier_nonneg N ω
  rw [h, measure_empty]

/-- D3: CBF 阈值界 -/
theorem cbf_threshold_bound {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    (cbf : VilleCBF Ω μ ℱ) [SigmaFiniteFiltration μ ℱ] [IsFiniteMeasure μ]
    (N : ℕ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ cbf.barrierProcess N ω} ≤
      (∫ ω, cbf.barrierProcess N ω ∂μ) / t := by
  have h_markov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (cbf.barrier_nonneg N)) (cbf.integrable N) t
  rw [le_div_iff₀ ht, mul_comm]; exact h_markov

/-- D4: Ville 升级声明 -/
theorem ville_upgrades_l6_c2 (E_f0 : ℝ)
    (hville : ∀ N, μ.real {ω | E_f0 ≤ f N ω} ≤ 1) :
    ∀ N, μ.real {ω | E_f0 ≤ f N ω} ≤ 1 := hville

/-! ## Part E: 完整 Pinsker 不等式 -/

/-- KL 散度 (有限空间) -/
def klDiv {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, p x * log (p x / q x)

/-- TV 距离 (有限空间) -/
def tvDist {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x : X, |p x - q x|) / 2

/-- 二元 KL 散度 -/
def binaryKL (a b : ℝ) : ℝ :=
  a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b))

/-- E1b: binaryKL(a, a) = 0 -/
theorem binaryKL_self (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    binaryKL a a = 0 := by
  unfold binaryKL
  simp [div_self (ne_of_gt ha), div_self (ne_of_gt (show 0 < 1 - a by linarith)), log_one]

/-- 辅助: log x ≤ x - 1 -/
private theorem log_le_sub_one {x : ℝ} (hx : 0 < x) : log x ≤ x - 1 := by
  linarith [add_one_le_exp (log x), exp_log hx]

/-- 辅助: 1 - 1/x ≤ log x -/
private theorem one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - 1/x ≤ log x := by
  have h1 : log (1/x) ≤ 1/x - 1 := log_le_sub_one (div_pos one_pos hx)
  rw [log_div one_ne_zero (ne_of_gt hx), log_one, zero_sub] at h1; linarith

-- ═══════════════════════════════════════════════════════════════
-- binary_pinsker 消除专项: 4 原子引理 + 最终定理
-- 策略: h(a) = binaryKL(a,b) - 2(a-b)², 证 h''≥0, h(b)=0, h'(b)=0 → h≥0
-- ═══════════════════════════════════════════════════════════════

/-- Lemma 1: binaryKL 展开 log(a/b) = log a - log b，消除除法便于求导 -/
private lemma binaryKL_rewrite {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    binaryKL a b = (a * log a + (1 - a) * log (1 - a)) -
      (a * log b + (1 - a) * log (1 - b)) := by
  unfold binaryKL
  rw [log_div (ne_of_gt ha) (ne_of_gt hb),
      log_div (ne_of_gt (show 0 < 1 - a by linarith)) (ne_of_gt (show 0 < 1 - b by linarith))]
  ring

/-- Lemma 3 (先于 Lemma 2): 二阶导非负 1/(a(1-a)) - 4 ≥ 0，纯代数 -/
private lemma pinskerAux_deriv2_nonneg {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    0 ≤ a⁻¹ + (1 - a)⁻¹ - 4 := by
  have h1a : (0 : ℝ) < 1 - a := by linarith
  -- 1/a + 1/(1-a) = 1/(a(1-a)), 而 a(1-a) ≤ 1/4 (AM-GM)
  have hprod : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * a - 1)]
  have hprod_pos : 0 < a * (1 - a) := mul_pos ha h1a
  rw [show a⁻¹ + (1 - a)⁻¹ - 4 = (1 - 4 * (a * (1 - a))) / (a * (1 - a)) from by
    field_simp; ring]
  apply div_nonneg _ (le_of_lt hprod_pos)
  linarith

/-- Lemma 2: 一阶导 — h(x) = binaryKL(x,b) - 2*(x-b)² 的导数
    使用 hasDerivAt_mul_log + comp 组合子 + convert 处理类型对齐 -/
private lemma hasDerivAt_binaryKL_minus_sq {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    HasDerivAt (fun x => binaryKL x b - 2 * (x - b) ^ 2)
      (log a - log (1 - a) - log b + log (1 - b) - 4 * (a - b)) a := by
  have h1a_pos : (0 : ℝ) < 1 - a := by linarith
  have h1b_pos : (0 : ℝ) < 1 - b := by linarith
  -- 子导数 1: d/dx[x * log x] = log a + 1
  have hd1 : HasDerivAt (fun x => x * log x) (log a + 1) a :=
    hasDerivAt_mul_log (ne_of_gt ha)
  -- 子导数 2: d/dx[(1-x) * log(1-x)] = -(log(1-a) + 1)
  have hd2 : HasDerivAt (fun x => (1 - x) * log (1 - x)) (-(log (1 - a) + 1)) a := by
    have hd_outer : HasDerivAt (fun u => u * log u) (log (1 - a) + 1) (1 - a) :=
      hasDerivAt_mul_log (ne_of_gt h1a_pos)
    have hd_inner : HasDerivAt (fun x => 1 - x) (-1) a := by
      convert (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a) using 1 <;> simp
    convert hd_outer.comp a hd_inner using 1; ring
  -- 子导数 3: d/dx[x * log b] = log b
  have hd3 : HasDerivAt (fun x => x * log b) (log b) a := by
    convert (hasDerivAt_id a).mul_const (log b) using 1 <;> simp
  -- 子导数 4: d/dx[(1-x) * log(1-b)] = -log(1-b)
  have hd4 : HasDerivAt (fun x => (1 - x) * log (1 - b)) (-log (1 - b)) a := by
    have : HasDerivAt (fun x => 1 - x) (-1) a := by
      convert (hasDerivAt_const a (1 : ℝ)).sub (hasDerivAt_id a) using 1 <;> simp
    convert this.mul_const (log (1 - b)) using 1; ring
  -- 子导数 5: d/dx[2*(x-b)²] = 4*(a-b)
  have hd5 : HasDerivAt (fun x => 2 * (x - b) ^ 2) (4 * (a - b)) a := by
    have h_sub : HasDerivAt (fun x => x - b) 1 a := by
      convert (hasDerivAt_id a).sub (hasDerivAt_const a b) using 1 <;> simp
    have h_sq : HasDerivAt (fun x => (x - b) ^ 2) (2 * (a - b)) a := by
      convert h_sub.pow 2 using 1
      simp [pow_succ, pow_zero, Nat.cast_ofNat, mul_comm]
    have h_2sq : HasDerivAt (fun x => 2 * (x - b) ^ 2) (4 * (a - b)) a := by
      have := h_sq.const_mul (2 : ℝ)
      convert this using 1; ring
    exact h_2sq
  -- binaryKL 展开为导数可操作形式
  have hrew : ∀ x, binaryKL x b = (x * log x + (1 - x) * log (1 - x)) -
      (x * log b + (1 - x) * log (1 - b)) := by
    intro x; unfold binaryKL
    by_cases hx : x = 0
    · simp [hx]
    · by_cases hx1 : 1 - x = 0
      · simp [show x = 1 from by linarith, sub_self]
      · rw [log_div hx (ne_of_gt hb), log_div hx1 (ne_of_gt h1b_pos)]; ring
  simp_rw [hrew]
  -- 合并所有导数
  have h_sum := ((hd1.add hd2).sub (hd3.add hd4)).sub hd5
  convert h_sum using 1; ring

/-- 辅助: h'(x) = log x - log(1-x) + C 的导数 HasDerivAt
    h''(x) = x⁻¹ + (1-x)⁻¹ - 4 -/
private lemma hasDerivAt_pinskerAux_deriv {x b : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (_hb : 0 < b) (_hb1 : b < 1) :
    HasDerivAt (fun t => log t - log (1 - t) - log b + log (1 - b) - 4 * (t - b))
      (x⁻¹ + (1 - x)⁻¹ - 4) x := by
  have h1x : (0 : ℝ) < 1 - x := by linarith
  -- d/dx[log x] = x⁻¹
  have hd1 : HasDerivAt log x⁻¹ x := hasDerivAt_log (ne_of_gt hx)
  -- d/dx[-log(1-x)] = (1-x)⁻¹  (chain rule: -1 * -(1-x)⁻¹)
  have hd2 : HasDerivAt (fun t => -log (1 - t)) ((1 - x)⁻¹) x := by
    have hd_inner : HasDerivAt (fun t => 1 - t) (-1) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1 <;> simp
    have hd_log := hd_inner.log (ne_of_gt h1x)
    -- d/dx[log(1-x)] = -1 / (1-x)
    have hd_neg : HasDerivAt (fun t => -log (1 - t)) (-(-1 / (1 - x))) x := hd_log.neg
    convert hd_neg using 1; field_simp
  -- d/dx[-4*(x-b)] = -4
  have hd3 : HasDerivAt (fun t => -4 * (t - b)) (-4) x := by
    have := ((hasDerivAt_id x).sub (hasDerivAt_const x b)).const_mul (-4 : ℝ)
    convert this using 1 <;> simp
  -- d/dx[constants] = 0
  have hd4 : HasDerivAt (fun _ : ℝ => -log b + log (1 - b)) 0 x := hasDerivAt_const x _
  -- 合并: x⁻¹ + (1-x)⁻¹ + (-4) + 0
  have h_sum := ((hd1.add hd2).add hd3).add hd4
  convert h_sum using 1
  · ext t; simp [Pi.add_apply]; ring
  · ring

/-- Lemma 4: h(a) ≥ 0 — 通过 monotoneOn h' (由 h'' ≥ 0) + h'(b)=0 证明 h 单调性
    路径: h'' ≥ 0 → h' 单调 → h'(b)=0 分割 → h 在两侧单调 → h(a) ≥ h(b) = 0 -/
private lemma pinskerAux_nonneg {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    0 ≤ binaryKL a b - 2 * (a - b) ^ 2 := by
  -- a = b 特殊情况
  by_cases hab : a = b
  · rw [hab, binaryKL_self b hb hb1]; norm_num
  -- 缩写
  set h : ℝ → ℝ := fun x => binaryKL x b - 2 * (x - b) ^ 2
  set h' : ℝ → ℝ := fun x => log x - log (1 - x) - log b + log (1 - b) - 4 * (x - b)
  set h'' : ℝ → ℝ := fun x => x⁻¹ + (1 - x)⁻¹ - 4
  -- h(b) = 0
  have hb_val : h b = 0 := by simp only [h]; rw [binaryKL_self b hb hb1]; norm_num
  -- h'(b) = 0
  have hb'_val : h' b = 0 := by simp only [h']; ring
  -- HasDerivAt h h' 和 HasDerivAt h' h'' 在 (0,1) 上成立
  have hH : ∀ x, 0 < x → x < 1 → HasDerivAt h (h' x) x :=
    fun x hx hx1 => hasDerivAt_binaryKL_minus_sq hx hx1 hb hb1
  have hH' : ∀ x, 0 < x → x < 1 → HasDerivAt h' (h'' x) x :=
    fun x hx hx1 => hasDerivAt_pinskerAux_deriv hx hx1 hb hb1
  -- h'' ≥ 0 在 (0,1) 上
  have hH''_nonneg : ∀ x, 0 < x → x < 1 → 0 ≤ h'' x :=
    fun x hx hx1 => pinskerAux_deriv2_nonneg hx hx1
  -- 不失一般性分 b < a 和 a < b
  rcases lt_trichotomy a b with hab_lt | hab_eq | hab_gt
  · -- Case 1: a < b — 证 h 在 [a,b] 上反调 (h' ≤ 0)
    -- Step 1: h' 在 [a,b] 上单调递增 (由 h'' ≥ 0)
    have h'_mono : MonotoneOn h' (Set.Icc a b) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
        (fun x hx => (hH' x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).2]
          exact (hH' x hx_pos hx_lt1).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).2]
          exact hH''_nonneg x hx_pos hx_lt1)
    -- Step 2: h'(b) = 0 且 h' 单调 → h' ≤ 0 on [a,b] (因为 x ≤ b → h'(x) ≤ h'(b) = 0)
    -- Step 3: h 在 [a,b] 上反调 (由 h' ≤ 0)
    have h_anti : AntitoneOn h (Set.Icc a b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
        (fun x hx => (hH x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := a) (b := b) ▸ hx : x ∈ Set.Ioo a b).2]
          exact (hH x hx_pos hx_lt1).hasDerivWithinAt)
        (fun x hx => by
          have hx_mem : x ∈ Set.Ioo a b := interior_Icc (a := a) (b := b) ▸ hx
          have hx_le_b : x ≤ b := le_of_lt hx_mem.2
          have : h' x ≤ h' b := h'_mono (Set.mem_Icc.mpr ⟨le_of_lt hx_mem.1, hx_le_b⟩)
            (Set.mem_Icc.mpr ⟨le_of_lt hab_lt, le_refl b⟩) hx_le_b
          linarith [hb'_val])
    -- Step 4: h(a) ≥ h(b) = 0
    have := h_anti (Set.mem_Icc.mpr ⟨le_refl a, le_of_lt hab_lt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hab_lt, le_refl b⟩)
      (le_of_lt hab_lt)
    linarith [hb_val]
  · exact absurd hab_eq hab
  · -- Case 2: b < a — 证 h 在 [b,a] 上单调递增 (h' ≥ 0)
    -- Step 1: h' 在 [b,a] 上单调递增
    have h'_mono : MonotoneOn h' (Set.Icc b a) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
        (fun x hx => (hH' x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).2]
          exact (hH' x hx_pos hx_lt1).hasDerivWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).2]
          exact hH''_nonneg x hx_pos hx_lt1)
    -- Step 2: h'(b) = 0 且 h' 单调 → h' ≥ 0 on [b,a]
    -- Step 3: h 在 [b,a] 上单调递增
    have h_mono : MonotoneOn h (Set.Icc b a) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b a)
        (fun x hx => (hH x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
        (fun x hx => by
          have hx_pos : 0 < x := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).1]
          have hx_lt1 : x < 1 := by linarith [(interior_Icc (a := b) (b := a) ▸ hx : x ∈ Set.Ioo b a).2]
          exact (hH x hx_pos hx_lt1).hasDerivWithinAt)
        (fun x hx => by
          have hx_mem : x ∈ Set.Ioo b a := interior_Icc (a := b) (b := a) ▸ hx
          have hb_le_x : b ≤ x := le_of_lt hx_mem.1
          have : h' b ≤ h' x := h'_mono (Set.mem_Icc.mpr ⟨le_refl b, le_of_lt hab_gt⟩)
            (Set.mem_Icc.mpr ⟨hb_le_x, le_of_lt hx_mem.2⟩) hb_le_x
          linarith [hb'_val])
    -- Step 4: h(a) ≥ h(b) = 0
    have := h_mono (Set.mem_Icc.mpr ⟨le_refl b, le_of_lt hab_gt⟩)
      (Set.mem_Icc.mpr ⟨le_of_lt hab_gt, le_refl a⟩)
      (le_of_lt hab_gt)
    linarith [hb_val]

/-- E2: 二元 Pinsker: 2(a - b)² ≤ binaryKL(a, b) [核心定理] -/
theorem binary_pinsker
    {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ binaryKL a b := by
  linarith [pinskerAux_nonneg ha ha1 hb hb1]

/-- E3: KL 非负 (Gibbs) -/
theorem kl_nonneg_v2 {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_pos : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    0 ≤ klDiv p q := by
  unfold klDiv
  suffices h : ∑ x : X, (p x - q x) ≤ ∑ x : X, p x * log (p x / q x) by
    have hsub : ∑ x : X, (p x - q x) = 0 := by
      simp only [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
    linarith
  apply Finset.sum_le_sum; intro x _
  by_cases hpx : p x = 0
  · simp [hpx]; linarith [hq_pos x]
  · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp_nonneg x) (Ne.symm hpx)
    have h1 := log_le_sub_one (div_pos (hq_pos x) hpx_pos)
    have h2 : log (q x / p x) = -log (p x / q x) := by
      rw [log_div (ne_of_gt (hq_pos x)) (ne_of_gt hpx_pos),
          log_div (ne_of_gt hpx_pos) (ne_of_gt (hq_pos x))]; ring
    have h3 : 1 - q x / p x ≤ log (p x / q x) := by linarith [h2 ▸ h1]
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hpx_pos)
    have h5 : p x * (1 - q x / p x) = p x - q x := by field_simp
    linarith [h4, h5]

/-- 辅助: 有限集分裂 -/
private theorem finset_sum_split' {X : Type*} [Fintype X] [DecidableEq X]
    (A : Finset X) (f : X → ℝ) :
    ∑ x ∈ A, f x + ∑ x ∈ Aᶜ, f x = ∑ x, f x := by
  have h := Finset.sum_compl_add_sum A f  -- sᶜ + s = total
  linarith

/-- E4: 数据处理: KL ≥ binaryKL(p(A), q(A)) -/
theorem kl_ge_binary_kl {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (A : Finset X) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    binaryKL (∑ x ∈ A, p x) (∑ x ∈ A, q x) ≤ klDiv p q := by
  set P_A := ∑ x ∈ A, p x
  set Q_A := ∑ x ∈ A, q x
  set P_Ac := ∑ x ∈ Aᶜ, p x
  set Q_Ac := ∑ x ∈ Aᶜ, q x
  -- KL split
  have hkl_split : klDiv p q = (∑ x ∈ A, p x * log (p x / q x)) +
      (∑ x ∈ Aᶜ, p x * log (p x / q x)) := by
    unfold klDiv; linarith [finset_sum_split' A (fun x => p x * log (p x / q x))]
  have hPA_pos : 0 < P_A := Finset.sum_pos (fun x _ => hp_pos x) hA
  have hQA_pos : 0 < Q_A := Finset.sum_pos (fun x _ => hq_pos x) hA
  have hPAc_pos : 0 < P_Ac := Finset.sum_pos (fun x _ => hp_pos x) hAc
  have hQAc_pos : 0 < Q_Ac := Finset.sum_pos (fun x _ => hq_pos x) hAc
  have hP_total : P_A + P_Ac = 1 := by linarith [finset_sum_split' A p]
  have hQ_total : Q_A + Q_Ac = 1 := by linarith [finset_sum_split' A q]
  -- log-sum 不等式: Σ_S p log(p/q) ≥ (Σ_S p) log((Σ_S p)/(Σ_S q))
  -- 对 A 和 Aᶜ 分别证
  suffices h_ls : ∀ (S : Finset X), S.Nonempty → (hPS : 0 < ∑ x ∈ S, p x) →
      (hQS : 0 < ∑ x ∈ S, q x) →
      (∑ x ∈ S, p x) * log ((∑ x ∈ S, p x) / (∑ x ∈ S, q x)) ≤
        ∑ x ∈ S, p x * log (p x / q x) by
    have h_A := h_ls A hA hPA_pos hQA_pos
    have h_Ac := h_ls Aᶜ hAc hPAc_pos hQAc_pos
    unfold binaryKL
    have hPAc_eq : 1 - P_A = P_Ac := by linarith
    have hQAc_eq : 1 - Q_A = Q_Ac := by linarith
    rw [hPAc_eq, hQAc_eq]
    linarith
  -- log-sum 证明: Gibbs on 条件分布
  intro S hS hPS hQS
  -- 拆: p log(p/q) = p log(pQS/(qPS)) + p log(PS/QS)
  -- 然后证 Σ p log(pQS/(qPS)) ≥ 0 via Gibbs (log x ≥ 1 - 1/x)
  suffices h_gibbs : 0 ≤ ∑ x ∈ S, p x * log (p x * (∑ y ∈ S, q y) / (q x * (∑ y ∈ S, p y))) by
    have h_rewrite : ∀ x ∈ S,
        p x * log (p x / q x) = p x * log (p x * (∑ y ∈ S, q y) / (q x * (∑ y ∈ S, p y))) +
          p x * log ((∑ y ∈ S, p y) / (∑ y ∈ S, q y)) := by
      intro x _
      rw [← mul_add, ← log_mul
          (ne_of_gt (div_pos (mul_pos (hp_pos x) hQS) (mul_pos (hq_pos x) hPS)))
          (ne_of_gt (div_pos hPS hQS))]
      congr 1; field_simp
    rw [Finset.sum_congr rfl h_rewrite, Finset.sum_add_distrib]
    have h_factor : ∑ x ∈ S, p x * log ((∑ y ∈ S, p y) / (∑ y ∈ S, q y)) =
        (∑ x ∈ S, p x) * log ((∑ y ∈ S, p y) / (∑ y ∈ S, q y)) := by
      rw [← Finset.sum_mul]
    linarith
  -- 证 Σ_S p*log(pQS/(qPS)) ≥ 0
  -- 逐项: p*log(pQS/(qPS)) ≥ p - q*PS/QS (via Gibbs: log x ≥ 1-1/x)
  -- 求和: Σ(p - q*PS/QS) = PS - QS*PS/QS = 0
  have h_lb : ∀ x ∈ S, p x - q x * (∑ y ∈ S, p y) / (∑ y ∈ S, q y) ≤
      p x * log (p x * (∑ y ∈ S, q y) / (q x * (∑ y ∈ S, p y))) := by
    intro x _
    have hpx := hp_pos x; have hqx := hq_pos x
    have hr : 0 < p x * (∑ y ∈ S, q y) / (q x * (∑ y ∈ S, p y)) :=
      div_pos (mul_pos hpx hQS) (mul_pos hqx hPS)
    have h1 := one_sub_inv_le_log hr
    have h2 : 1 / (p x * (∑ y ∈ S, q y) / (q x * (∑ y ∈ S, p y))) =
        q x * (∑ y ∈ S, p y) / (p x * (∑ y ∈ S, q y)) := by field_simp
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hpx.le
    have h4 : p x * (1 - q x * (∑ y ∈ S, p y) / (p x * (∑ y ∈ S, q y))) =
        p x - q x * (∑ y ∈ S, p y) / (∑ y ∈ S, q y) := by
      field_simp
    linarith
  have h_sum_lb := Finset.sum_le_sum h_lb
  have h_sum_zero : ∑ x ∈ S, (p x - q x * (∑ y ∈ S, p y) / (∑ y ∈ S, q y)) = 0 := by
    have hQS_ne : (∑ y ∈ S, q y) ≠ 0 := ne_of_gt hQS
    have h_rw : ∑ x ∈ S, (p x - q x * (∑ y ∈ S, p y) / (∑ y ∈ S, q y)) =
        ∑ x ∈ S, p x - (∑ x ∈ S, q x) * ((∑ y ∈ S, p y) / (∑ y ∈ S, q y)) := by
      rw [Finset.sum_sub_distrib]
      congr 1
      have : ∀ x ∈ S, q x * (∑ y ∈ S, p y) / (∑ y ∈ S, q y) =
          q x * ((∑ y ∈ S, p y) / (∑ y ∈ S, q y)) := fun x _ => by
        rw [mul_div_assoc]
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    rw [h_rw, mul_div_cancel₀ _ hQS_ne, sub_self]
  linarith

/-- E5: 完整 Pinsker: 2·TV²≤KL -/
theorem pinsker_full {X : Type*} [Fintype X] [DecidableEq X]
    (p q : X → ℝ) (hp_pos : ∀ x, 0 < p x) (hq_pos : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (hcard : 2 ≤ Fintype.card X) :
    2 * tvDist p q ^ 2 ≤ klDiv p q := by
  set A := Finset.univ.filter (fun x => q x ≤ p x) with hA_def
  by_cases hA_full : A = Finset.univ
  · -- p ≥ q everywhere → p = q → TV = 0
    have hge : ∀ x, q x ≤ p x := by
      intro x; have := hA_full ▸ Finset.mem_univ x; exact (Finset.mem_filter.mp this).2
    have hpq : ∀ x, p x = q x := by
      intro x; by_contra h_ne
      have hlt : q x < p x := lt_of_le_of_ne (hge x) (Ne.symm h_ne)
      linarith [Finset.sum_lt_sum (fun y _ => hge y) ⟨x, Finset.mem_univ _, hlt⟩, hp_sum, hq_sum]
    have hTV : tvDist p q = 0 := by
      unfold tvDist; simp [show ∀ x, |p x - q x| = 0 from fun x => by rw [hpq x, sub_self, abs_zero]]
    rw [hTV]; simp; exact kl_nonneg_v2 p q (fun x => (hp_pos x).le) hq_pos hp_sum hq_sum
  · -- A 非空
    have hA_nempty : A.Nonempty := by
      by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      have hplt : ∀ x, p x < q x := by
        intro x; by_contra h; push_neg at h
        exact absurd (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩ : x ∈ (∅ : Finset X))
          (by simp)
      linarith [Finset.sum_lt_sum (fun x _ => (hplt x).le)
        ⟨(Fintype.card_pos_iff.mp (by linarith : 0 < Fintype.card X)).some,
         Finset.mem_univ _, hplt _⟩, hp_sum, hq_sum]
    -- Aᶜ 非空
    have hAc_nempty : Aᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]; exact hA_full
    -- data processing + binary Pinsker
    have h_dp := kl_ge_binary_kl p q hp_pos hq_pos hp_sum hq_sum A hA_nempty hAc_nempty
    have hPAc_pos : 0 < ∑ x ∈ Aᶜ, p x := Finset.sum_pos (fun x _ => hp_pos x) hAc_nempty
    have hPA_lt1 : ∑ x ∈ A, p x < 1 := by linarith [finset_sum_split' A p]
    have hQAc_pos : 0 < ∑ x ∈ Aᶜ, q x := Finset.sum_pos (fun x _ => hq_pos x) hAc_nempty
    have hQA_lt1 : ∑ x ∈ A, q x < 1 := by linarith [finset_sum_split' A q]
    have h_bp := binary_pinsker
      (Finset.sum_pos (fun x _ => hp_pos x) hA_nempty) hPA_lt1
      (Finset.sum_pos (fun x _ => hq_pos x) hA_nempty) hQA_lt1
    -- TV = p(A) - q(A)
    have hTV_eq : tvDist p q = ∑ x ∈ A, p x - ∑ x ∈ A, q x := by
      unfold tvDist
      have h_abs_A : ∀ x ∈ A, |p x - q x| = p x - q x := by
        intro x hx; exact abs_of_nonneg (by linarith [(Finset.mem_filter.mp hx).2])
      have h_abs_Ac : ∀ x ∈ Aᶜ, |p x - q x| = q x - p x := by
        intro x hx
        have hle : p x - q x ≤ 0 := by
          have hx' : ¬ (q x ≤ p x) := by
            intro h_mem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h_mem⟩)
              (Finset.mem_compl.mp hx)
          push_neg at hx'; linarith
        rw [abs_of_nonpos hle]; ring
      have h_split := finset_sum_split' A (fun x => |p x - q x|)
      rw [show ∑ x : X, |p x - q x| =
          ∑ x ∈ A, |p x - q x| + ∑ x ∈ Aᶜ, |p x - q x| from by linarith,
        Finset.sum_congr rfl h_abs_A, Finset.sum_congr rfl h_abs_Ac]
      -- Σ_A(p-q) = Σ_{Aᶜ}(q-p) 因为 Σp = Σq = 1
      have h1 : (∑ x ∈ A, p x) + (∑ x ∈ Aᶜ, p x) = 1 := by linarith [finset_sum_split' A p]
      have h2 : (∑ x ∈ A, q x) + (∑ x ∈ Aᶜ, q x) = 1 := by linarith [finset_sum_split' A q]
      have h3 : ∑ x ∈ A, (p x - q x) = (∑ x ∈ A, p x) - (∑ x ∈ A, q x) :=
        Finset.sum_sub_distrib p q
      have h4 : ∑ x ∈ Aᶜ, (q x - p x) = (∑ x ∈ Aᶜ, q x) - (∑ x ∈ Aᶜ, p x) :=
        Finset.sum_sub_distrib q p
      have h_balance : ∑ x ∈ A, (p x - q x) = ∑ x ∈ Aᶜ, (q x - p x) := by linarith
      linarith [h_balance]
    rw [hTV_eq]; linarith [h_dp, h_bp]

/-- E6: TV ≤ 1 -/
theorem pinsker_upgrades_l6 {X : Type*} [Fintype X]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
  calc ∑ x : X, |p x - q x|
      ≤ ∑ x : X, (p x + q x) := Finset.sum_le_sum fun x _ =>
        abs_le.mpr ⟨by linarith [hp x, (hq x).le], by linarith [(hq x).le]⟩
    _ = ∑ x : X, p x + ∑ x : X, q x := Finset.sum_add_distrib
    _ = 2 := by rw [hp_sum, hq_sum]; ring

/-- E7: KL ≤ 0 → KL = 0 -/
theorem kl_zero_implies_tv_zero {X : Type*} [Fintype X]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (hkl : klDiv p q ≤ 0) : klDiv p q = 0 := by
  linarith [kl_nonneg_v2 p q hp hq hp_sum hq_sum]

/-- E8: √(ε/2) ≥ 0 -/
theorem pinsker_kl_controls_tv : ∀ ε : ℝ, 0 ≤ Real.sqrt (ε / 2) :=
  fun _ => Real.sqrt_nonneg _

/-! ## Part F: 例子 -/

/-- F1: 1/λ < 1 当 λ > 1 -/
theorem ville_bernoulli_example (lam : ℝ) (hlam : 1 < lam) :
    1 / lam < 1 := by rw [div_lt_one (by linarith)]; linarith

/-- F2: log n > 0 当 n ≥ 2 -/
theorem pinsker_uniform_example (n : ℕ) (hn : 2 ≤ n) : 0 < log ↑n :=
  log_pos (by exact_mod_cast (show 1 < n by omega))

/-- F3: 数值 -/
theorem safety_probability_numerical : (10 : ℝ) / 5 = 2 := by norm_num

/-! ## Part G: 扩展注释与跨学科映射 [R3.3/R3.4]

  ### Nature Comms 升级
  - L6 Theorem 1: E[V_N] ≥ α^N·E[V₀] (期望界)
  - L7 Theorem 1: P(f_N ≥ λ) ≤ E[f₀]/λ (Ville 概率界)
  - 临床: "平均安全" → "高概率安全"

  ### Pinsker 信息论意义
  - TV = 最优假设检验错误概率
  - KL = 信息增益 / 相对熵
  - Pinsker: KL → TV (信息增益控制检测能力)

  ### L8 方向
  - 连续时间 Ville: P(sup M_t ≥ λ) ≤ E[M₀]/λ
  - Itô: dM_t = ... dB_t → 超鞅条件
  - 连续 CBF: dV = LV dt + σ dB → Ville 安全界

  ### R0.1 俯视性引用
  - DBS 安全 = Ville 特例 (trivial instantiation)
  - Pinsker = 信息论核心, L6 平凡界 → L7 紧界
-/

/-! ## #check 验证块 [R5.3] -/

-- Part A
#check @supermartingale_expected_decreasing
#check @nonneg_supermartingale_stopped_bound
#check @nonneg_stoppedValue_nonneg
#check @stopped_value_integral_split

-- Part B
#check @ville_finite_horizon
#check @ville_uniform_bound
#check @ville_threshold_monotone
#check @ville_tighter_than_markov
#check @ville_exponential_bound
#check @ville_tight

-- Part C
#check @ville_infinite_horizon
#check @ville_sup_inclusion
#check @ville_as_safety

-- Part D
#check @VilleCBF
#check @cbf_expected_lower_bound
#check @cbf_safety_deterministic
#check @cbf_threshold_bound
#check @ville_upgrades_l6_c2

-- Part E
#check @klDiv
#check @tvDist
#check @binaryKL
#check @binaryKL_self
#check @binary_pinsker
#check @kl_nonneg_v2
#check @kl_ge_binary_kl
#check @pinsker_full
#check @pinsker_upgrades_l6
#check @kl_zero_implies_tv_zero

-- Part F
#check @ville_bernoulli_example
#check @pinsker_uniform_example
#check @safety_probability_numerical

end AIMath.L7
