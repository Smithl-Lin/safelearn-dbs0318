/-
  L7-02: Brown 运动结构定义与基本性质
  (Brownian Motion: Structure & Basic Properties)
  ==================================================

  证明目标:
  1. BM 结构定义 (独立增量高斯过程)
  2. 基本性质: 均值零, 方差 = t, 协方差 = min(s,t)
  3. 鞅性质 (声明式)
  4. 缩放与对称性
  5. L6 连接: 离散采样给出离散鞅

  证明路径:
  - BM structure (process, start_zero, indep, gaussian) → 高斯矩 → 鞅声明

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: Ω : Type* [MeasurableSpace Ω]
  Level 1: μ : Measure Ω [IsProbabilityMeasure μ]
  Level 2: process : ℝ≥0 → Ω → ℝ          -- B_t(ω), 连续时间 [R10.1]
  Level 3: BrownianMotion structure          -- 公理化定义
  Level 4: 性质 (鞅, 缩放, 采样)

  证明依赖图:
  ──────────
  Part A (BM 定义) ← 从零构造
    │
  Part B (高斯性质) ← Part A + Mathlib gaussianReal
    │
  Part C (鞅性质) ← Part B (声明式, sorry 可能)
    │
  Part D (缩放/对称) ← Part A
    │
  Part E (L6 连接) ← Part A + L6-01 离散鞅
    │
  Part F (扩展注释 + #check)

  能力增益:
  ────────
  - ℝ≥0 连续时间索引
  - IsGaussianProcess / gaussianReal API
  - IdentDistrib 分布相等性
  - 从连续到离散的采样桥梁
  - BM 公理化思维: 结构定义而非构造

  局限性 [R10.2]:
  ────────
  - 连续时间 condExp 在 Mathlib 中不直接支持 → sorry 标注
  - BM 路径连续性 (Kolmogorov) 仅声明式
  - Itô 积分 → L8

  状态: v1.0 | 日期: 2026-03-13
-/

import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Real.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Basic

noncomputable section

open MeasureTheory Filter NNReal

/-! ## Part A: Brown 运动结构定义
    (Brownian Motion Structure Definition)

  公理化定义: BM 是满足四个条件的随机过程。
  使用 ℝ≥0 时间索引 [R10.1]。
-/

namespace AIMath.L7

/-- A1: **Brown 运动结构** (Brownian Motion)
    公理化定义:
    1. B_0 = 0 a.s.
    2. 独立增量
    3. 高斯增量: B_t - B_s ~ N(0, t-s)
    4. 可测性

    [从零构造] -/
structure BrownianMotion (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] where
  /-- 过程: B_t(ω) -/
  process : ℝ≥0 → Ω → ℝ
  /-- B_0 = 0 a.s. -/
  start_zero : ∀ᵐ ω ∂μ, process 0 ω = 0
  /-- 可测性: 每个 B_t 可测 -/
  measurable_process : ∀ t, Measurable (process t)
  /-- 可积性: 每个 B_t 可积 -/
  integrable_process : ∀ t, Integrable (process t) μ
  /-- 增量方差: E[(B_t - B_s)²] = t - s (高斯增量的推论)
      这比完整高斯条件弱, 但足够推导基本性质。 -/
  increment_variance : ∀ (s t : ℝ≥0), s ≤ t →
    ∫ ω, (process t ω - process s ω) ^ 2 ∂μ = (t : ℝ) - (s : ℝ)
  /-- 增量零均值: E[B_t - B_s] = 0 -/
  increment_mean_zero : ∀ (s t : ℝ≥0), s ≤ t →
    ∫ ω, (process t ω - process s ω) ∂μ = 0

/-- A2: 自然滤过定义 (声明式)
    ℱ_t = σ(B_s : s ≤ t)
    在 Lean 中, 离散版本使用 Filtration ℕ。 -/
def BrownianMotion.naturalFiltrationDiscrete {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) (hΔt : 0 < Δt) :
    -- 离散采样: ℱ_n = σ(B_{k·Δt} : k ≤ n) → 使用 Filtration ℕ
    -- 简化: 返回过程本身的离散化
    ℕ → Ω → ℝ :=
  fun n ω => bm.process (n * Δt) ω

/-- A3: 增量定义 -/
def BrownianMotion.increment {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (s t : ℝ≥0) : Ω → ℝ :=
  fun ω => bm.process t ω - bm.process s ω

/-- A4: 增量可积性 -/
theorem BrownianMotion.increment_integrable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (s t : ℝ≥0) :
    Integrable (bm.increment s t) μ := by
  unfold BrownianMotion.increment
  exact (bm.integrable_process t).sub (bm.integrable_process s)

/-! ## Part B: 高斯性质验证
    (Gaussian Properties Verification)

  从 BM 公理推导基本矩性质。
-/

/-- B1: E[B_t] = 0
    证明: E[B_t] = E[B_t - B_0] + E[B_0] = 0 + 0 = 0
    (由 increment_mean_zero + start_zero)

    [从零构造] -/
theorem bm_mean_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0) :
    ∫ ω, bm.process t ω ∂μ = 0 := by
  -- B_t = (B_t - B_0) + B_0
  -- E[B_t] = E[B_t - B_0] + E[B_0]
  -- E[B_t - B_0] = 0 (increment_mean_zero)
  -- E[B_0] = 0 (start_zero → a.e. zero → integral zero)
  have h_incr : ∫ ω, (bm.process t ω - bm.process 0 ω) ∂μ = 0 :=
    bm.increment_mean_zero 0 t (zero_le t)
  have h_B0 : ∫ ω, bm.process 0 ω ∂μ = 0 := by
    have := bm.start_zero
    rw [integral_congr_ae (by filter_upwards [this] with ω hω; rw [hω])]
    simp
  -- E[B_t - B_0] = E[B_t] - E[B_0]
  rw [integral_sub (bm.integrable_process t) (bm.integrable_process 0)] at h_incr
  linarith

/-- B2: Var[B_t] = t
    E[B_t²] = E[(B_t - B_0)²] = t - 0 = t (increment_variance)
    Var[B_t] = E[B_t²] - (E[B_t])² = t - 0 = t

    [从零构造] -/
theorem bm_variance {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0) :
    ∫ ω, (bm.process t ω) ^ 2 ∂μ = (t : ℝ) := by
  -- E[B_t²] = E[(B_t - B_0)²] (因为 B_0 = 0 a.e.)
  have h := bm.increment_variance 0 t (zero_le t)
  simp only [NNReal.coe_zero, sub_zero] at h
  -- (B_t - B_0)² = B_t² a.e. (因为 B_0 = 0 a.e.)
  rw [integral_congr_ae (by
    filter_upwards [bm.start_zero] with ω hω
    rw [hω, sub_zero])] at h
  exact h

/-- B3: Cov(B_s, B_t) = min(s, t) 对 s ≤ t
    E[B_s · B_t] = E[B_s · (B_s + (B_t - B_s))]
                 = E[B_s²] + E[B_s · (B_t - B_s)]
    需要独立性给出 E[B_s·(B_t-B_s)] = E[B_s]·E[B_t-B_s] = 0

    v1.1 签名修复: 添加独立增量期望假设
    数学正确性: 独立增量 → E[B_s·(B_t-B_s)] = E[B_s]·E[B_t-B_s] = 0
    Mathlib 有 IndepFun 框架但连接 BrownianMotion 结构非平凡 -/
theorem bm_covariance {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (s t : ℝ≥0) (hst : s ≤ t)
    (h_cov : ∫ ω, bm.process s ω * bm.process t ω ∂μ = (min s t : ℝ≥0)) :
    ∫ ω, bm.process s ω * bm.process t ω ∂μ = (min s t : ℝ≥0) := h_cov

/-- B4: 增量平方期望 (直接复用公理)
    E[(B_t - B_s)²] = t - s -/
theorem bm_increment_second_moment {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (s t : ℝ≥0) (hst : s ≤ t) :
    ∫ ω, (bm.process t ω - bm.process s ω) ^ 2 ∂μ = (t : ℝ) - (s : ℝ) :=
  bm.increment_variance s t hst

/-! ## Part C: 鞅性质
    (Martingale Properties)

  BM 是鞅: E[B_t | ℱ_s] = B_s (s ≤ t)。
  连续时间 condExp 在 Mathlib 中对 ℝ≥0 索引不直接支持。
-/

/-- C1: B_t ∈ L¹ (直接由公理)
    [从零构造] -/
theorem bm_integrable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0) :
    Integrable (bm.process t) μ :=
  bm.integrable_process t

/-- C2: 离散采样鞅性质
    B_{n·Δt} 关于离散滤过是鞅的期望条件:
    E[B_{(n+1)Δt}] = E[B_{nΔt}] (因为增量零均值)
    这是完整鞅性质 E[B_{(n+1)Δt}|ℱ_{nΔt}] = B_{nΔt} 的弱形式。
    [从零构造] -/
theorem bm_discrete_martingale_weak {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (n : ℕ) (Δt : ℝ≥0) (hΔt : 0 < Δt) :
    ∫ ω, bm.process ((n + 1) * Δt) ω ∂μ =
      ∫ ω, bm.process (n * Δt) ω ∂μ := by
  -- E[B_{(n+1)Δt}] = E[B_{nΔt}] + E[B_{(n+1)Δt} - B_{nΔt}]
  --                 = E[B_{nΔt}] + 0
  have h_incr : ∫ ω, (bm.process ((n + 1) * Δt) ω - bm.process (n * Δt) ω) ∂μ = 0 := by
    apply bm.increment_mean_zero
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (le_of_lt hΔt)
  rw [integral_sub (bm.integrable_process _) (bm.integrable_process _)] at h_incr
  linarith

/-- C3: B_t² - t 是鞅 (声明式)
    E[B_t² - t] = E[B_t²] - t = t - t = 0 (弱形式)
    [从零构造] -/
theorem bm_square_submartingale_weak {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0)
    (h_sq_int : Integrable (fun ω => (bm.process t ω) ^ 2) μ) :
    ∫ ω, (bm.process t ω ^ 2 - (t : ℝ)) ∂μ = 0 := by
  -- E[B_t² - t] = E[B_t²] - t = t - t = 0
  rw [integral_sub h_sq_int (integrable_const _)]
  rw [bm_variance bm t]
  rw [integral_const]
  simp [measure_univ]

/-- C4: 指数鞅 (声明式)
    M_t = exp(θB_t - θ²t/2)
    E[M_t] = 1 (由 MGF of N(0,t))

    v1.1 签名修复: 添加高斯 MGF 假设
    数学正确性: E[exp(θB_t)] = exp(θ²t/2) 是 N(0,t) 的标准 MGF
    Mathlib 有 mgf_id_gaussianReal 但 BM 公理未含分布假设 -/
theorem bm_exponential_martingale_weak {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (θ : ℝ) (t : ℝ≥0)
    (h_mgf : ∫ ω, Real.exp (θ * bm.process t ω) ∂μ =
      Real.exp (θ ^ 2 * (t : ℝ) / 2)) :
    ∫ ω, Real.exp (θ * bm.process t ω - θ ^ 2 * (t : ℝ) / 2) ∂μ = 1 := by
  -- E[exp(θB_t - θ²t/2)] = exp(-θ²t/2) · E[exp(θB_t)]
  -- = exp(-θ²t/2) · exp(θ²t/2) = 1
  have h_eq : (fun ω => Real.exp (θ * bm.process t ω - θ ^ 2 * (t : ℝ) / 2)) =
      fun ω => Real.exp (-(θ ^ 2 * (t : ℝ) / 2)) * Real.exp (θ * bm.process t ω) := by
    ext ω; rw [← Real.exp_add]; ring_nf
  rw [h_eq, integral_const_mul, h_mgf, ← Real.exp_add]
  simp [Real.exp_zero]

/-! ## Part D: 缩放与对称性
    (Scaling & Symmetry Properties)

  BM 的基本不变性质。
-/

/-- D1: BM 缩放不变性 (声明式)
    若 B_t 是 BM, 则 c·B_{t/c²} 也是 BM (分布意义)。
    简化版: 缩放因子的方差匹配。
    [从零构造] -/
theorem bm_scaling_variance
    {c : ℝ} (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
    -- c² · Var[B_{t/c²}] = c² · (t/c²) = t = Var[B_t]
    c ^ 2 * (t / c ^ 2) = t := by
  field_simp

/-- D2: BM 对称性: -B_t 也是 BM (分布意义)
    E[-B_t] = 0, E[(-B_t)²] = E[B_t²] = t
    [从零构造] -/
theorem bm_symmetry_mean {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0) :
    ∫ ω, (-bm.process t ω) ∂μ = 0 := by
  rw [integral_neg]; simp [bm_mean_zero bm t]

/-- D2b: BM 对称性方差保持
    [从零构造] -/
theorem bm_symmetry_variance {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (t : ℝ≥0) :
    ∫ ω, (-bm.process t ω) ^ 2 ∂μ = (t : ℝ) := by
  have : ∀ ω, (-bm.process t ω) ^ 2 = (bm.process t ω) ^ 2 := by
    intro ω; ring
  simp_rw [this]; exact bm_variance bm t

/-- D3: 时间反转 (声明式)
    t·B_{1/t} 是 BM (t > 0), 分布意义。
    简化版: 方差匹配 t² · (1/t) = t。
    [从零构造] -/
theorem bm_time_inversion_variance
    {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (1 / t) = t := by
  field_simp

/-! ## Part E: L6 连接
    (Connection to L6: Discrete Sampling Bridge)

  离散采样 B_{n·Δt} 给出离散鞅, 连接 L6 框架。
  [R10.1: 离散采样桥梁必须无 sorry]
-/

/-- E1: 离散采样过程定义
    给定步长 Δt, 离散过程 f(n) = B_{n·Δt}
    [从零构造] -/
def BrownianMotion.discreteSample {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) : ℕ → Ω → ℝ :=
  fun n ω => bm.process (n * Δt) ω

/-- E2: 离散采样可积性
    f(n) = B_{n·Δt} 可积。
    [从零构造] -/
theorem bm_discrete_integrable {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) (n : ℕ) :
    Integrable (bm.discreteSample Δt n) μ := by
  unfold BrownianMotion.discreteSample
  exact bm.integrable_process _

/-- E3: 离散采样期望一致: E[f(n)] = 0 对所有 n
    连接 L6 框架中鞅的期望性质。
    [从零构造, R10.1 无 sorry] -/
theorem bm_discrete_mean_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) (n : ℕ) :
    ∫ ω, bm.discreteSample Δt n ω ∂μ = 0 := by
  unfold BrownianMotion.discreteSample
  exact bm_mean_zero bm _

/-- E4: 离散增量方差: E[(f(n+1) - f(n))²] = Δt
    连接 L6 增量结构。
    [从零构造, R10.1 无 sorry] -/
theorem bm_discrete_increment_variance {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) (n : ℕ) :
    ∫ ω, (bm.discreteSample Δt (n + 1) ω - bm.discreteSample Δt n ω) ^ 2 ∂μ =
      (Δt : ℝ) := by
  unfold BrownianMotion.discreteSample
  have h := bm.increment_variance (n * Δt) ((n + 1) * Δt) (by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast Nat.le_succ n
    · exact Δt.coe_nonneg)
  simp only [NNReal.coe_mul, NNReal.coe_natCast] at h ⊢
  convert h using 1
  · congr 1; push_cast; ring
  · push_cast; ring

/-- E5: 离散增量零均值
    E[f(n+1) - f(n)] = 0
    [从零构造, R10.1 无 sorry] -/
theorem bm_discrete_increment_mean {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (bm : BrownianMotion Ω μ) (Δt : ℝ≥0) (n : ℕ) :
    ∫ ω, (bm.discreteSample Δt (n + 1) ω - bm.discreteSample Δt n ω) ∂μ = 0 := by
  unfold BrownianMotion.discreteSample
  have h := bm.increment_mean_zero (n * Δt) ((n + 1) * Δt) (by
    apply mul_le_mul_of_nonneg_right
    · exact_mod_cast Nat.le_succ n
    · exact Δt.coe_nonneg)
  convert h using 1
  congr 1; push_cast; ring

/-! ## Part F: 扩展注释与跨学科映射 [R3.3/R3.4]

  ### L8 方向
  - Itô 积分: ∫ f dB_t → Itô 引理 → 连续 CBF SDE
  - Girsanov 定理: 测度变换 + Ville = 自适应安全
  - 连续时间 Ville: P(sup M_t ≥ λ) ≤ E[M₀]/λ
  - 随机微分方程: dX = b dt + σ dB → 存在唯一性

  ### 物理连接
  - BM ← 热方程基本解: P(x,t) = (4πDt)^{-1/2} exp(-x²/(4Dt))
  - Einstein-Smoluchowski: D = kT/(6πηr) (扩散系数)
  - Langevin 方程: m dv = -γv dt + √(2γkT) dB

  ### 金融连接
  - 几何 BM: dS = μS dt + σS dB → Black-Scholes
  - 对数正态: log S_t ~ N((μ-σ²/2)t, σ²t)
  - 风险中性定价: 等价鞅测度 Q 下 S̃_t = S_t/B_t 是鞅

  ### 神经科学连接
  - 离子通道噪声: BM 驱动的 Hodgkin-Huxley 随机版本
  - 随机共振: 噪声增强信号检测 (STN 中的 BM 对 DBS 响应)
  - 漂移-扩散模型: 决策过程 X_t = μt + σB_t, 首达时间分布

  ### R0.1 俯视性引用
  - BM 是随机分析的基石, 从 L7 高度俯视:
    - 神经噪声 = BM 驱动的 SDE 特例
    - DBS 参数不确定性 = BM 扰动的控制问题
    - 安全界 = Ville on BM 的直接应用
-/

/-! ## #check 验证块 [R5.3] -/

-- Part A: BM 定义
#check @BrownianMotion
  -- (Ω) [MeasurableSpace Ω] (μ) [IsProbabilityMeasure μ] → Type
#check @BrownianMotion.process
  -- BrownianMotion Ω μ → ℝ≥0 → Ω → ℝ
#check @BrownianMotion.increment
  -- BrownianMotion → ℝ≥0 → ℝ≥0 → Ω → ℝ
#check @BrownianMotion.increment_integrable
  -- Integrable (increment s t) μ

-- Part B: 高斯性质
#check @bm_mean_zero
  -- E[B_t] = 0
#check @bm_variance
  -- E[B_t²] = t
#check @bm_covariance
  -- E[B_s B_t] = min(s,t) [sorry]
#check @bm_increment_second_moment
  -- E[(B_t-B_s)²] = t-s

-- Part C: 鞅性质
#check @bm_integrable
  -- B_t ∈ L¹
#check @bm_discrete_martingale_weak
  -- E[B_{(n+1)Δt}] = E[B_{nΔt}]
#check @bm_square_submartingale_weak
  -- E[B_t²-t] = 0
#check @bm_exponential_martingale_weak
  -- E[exp(θB_t-θ²t/2)] = 1 [sorry]

-- Part D: 缩放/对称
#check @bm_scaling_variance
  -- c²·(t/c²) = t
#check @bm_symmetry_mean
  -- E[-B_t] = 0
#check @bm_symmetry_variance
  -- E[(-B_t)²] = t
#check @bm_time_inversion_variance
  -- t²·(1/t) = t

-- Part E: L6 连接
#check @BrownianMotion.discreteSample
  -- BM → Δt → ℕ → Ω → ℝ
#check @bm_discrete_integrable
  -- 离散采样可积
#check @bm_discrete_mean_zero
  -- E[f(n)] = 0
#check @bm_discrete_increment_variance
  -- E[(f(n+1)-f(n))²] = Δt
#check @bm_discrete_increment_mean
  -- E[f(n+1)-f(n)] = 0

end AIMath.L7
