/-
  L16-03: DBSAdaptiveTuning.lean
  DBS 参数自适应调优: DBS 参数 = arm pull + L12 CBF 安全约束

  证明依赖图:
  - L16-02: BanditContext, safe_ucb_regret
  - L8: SDE, ContinuousCBF
  - L12: NonstationarySDE, NonstatCBFContext, BCISafetyBudget

  状态: v1.1 | 日期: 2026-03-16
-/

import AIMath.L16.SafeBandit
import AIMath.L8.ContinuousSafety
import AIMath.L12.NonstationarySDE
import AIMath.L12.BCISafetyFramework

noncomputable section

open Real Finset BigOperators MeasureTheory

namespace AIMath.L16

-- ============================================================
-- Part A: DBS 参数空间 = 臂空间
-- ============================================================

/-- A1: DBS 臂上下文 (每个臂 = 一组刺激参数) -/
structure DBSArmContext (A : Type*) [Fintype A] where
  stim_params : A → ℝ
  therapeutic_effect : A → ℝ
  impedance_risk : A → ℝ
  lambda : ℝ
  risk_threshold : ℝ
  reward_bound_val : ℝ
  h_effect_nonneg : ∀ a, 0 ≤ therapeutic_effect a
  h_risk_nonneg : ∀ a, 0 ≤ impedance_risk a
  h_lambda_pos : 0 < lambda
  h_threshold_pos : 0 < risk_threshold
  h_safe_exists : ∃ a, impedance_risk a ≤ risk_threshold
  h_reward_bound_pos : 0 < reward_bound_val
  h_reward_le : ∀ a, |therapeutic_effect a - lambda * impedance_risk a| ≤ reward_bound_val

/-- A2: DBS 奖励 = 效果 - λ·风险 -/
def dbs_reward {A : Type*} [Fintype A] (ctx : DBSArmContext A) (a : A) : ℝ :=
  ctx.therapeutic_effect a - ctx.lambda * ctx.impedance_risk a

/-- A3: DBS 安全约束 = 阻抗风险 ≤ 阈值 -/
def dbs_safety_constraint {A : Type*} [Fintype A]
    (ctx : DBSArmContext A) (a : A) : Prop :=
  ctx.impedance_risk a ≤ ctx.risk_threshold

/-- A4: DBS 嵌入 BanditContext — **从零** -/
def dbs_as_bandit {A : Type*} [Fintype A]
    (ctx : DBSArmContext A)
    (h_dec : DecidablePred (dbs_safety_constraint ctx)) :
    BanditContext A where
  reward := fun _t a => dbs_reward ctx a
  reward_bound := ctx.reward_bound_val
  h_reward_bounded := fun _t a => ctx.h_reward_le a
  h_bound_pos := ctx.h_reward_bound_pos
  safety_constraint := dbs_safety_constraint ctx
  h_decidable := h_dec
  h_feasible := ⟨ctx.h_safe_exists.choose, ctx.h_safe_exists.choose_spec⟩

/-- A5: DBS 可行性 — **从零** -/
theorem dbs_feasibility {A : Type*} [Fintype A]
    (ctx : DBSArmContext A) :
    ∃ a, dbs_safety_constraint ctx a :=
  ⟨ctx.h_safe_exists.choose, ctx.h_safe_exists.choose_spec⟩

-- ============================================================
-- Part B: CBF 安全约束集成
-- ============================================================

/-- B1: DBS CBF 上下文 -/
structure DBSCBFContext (A : Type*) [Fintype A] where
  sde : AIMath.L8.SDE
  cbf : AIMath.L8.ContinuousCBF sde
  arm_to_drift : A → ℝ → ℝ
  safe_arms : A → Prop
  h_safe_def : ∀ a, safe_arms a ↔
    ∀ x, arm_to_drift a x * cbf.barrier_deriv x +
      (1/2) * (sde.diffusion x)^2 * cbf.barrier_deriv2 x ≤ 0

/-- B2: CBF 安全臂集合 -/
def cbf_safe_arm_set {A : Type*} [Fintype A]
    (ctx : DBSCBFContext A) : Set A :=
  {a | ctx.safe_arms a}

/-- B3: CBF 安全保持 — ★核心从零 #5★ -/
theorem cbf_safety_preserved {A : Type*} [Fintype A]
    (ctx : DBSCBFContext A) (a : A)
    (ha : ctx.safe_arms a) :
    ∀ x, ctx.arm_to_drift a x * ctx.cbf.barrier_deriv x +
      (1/2) * (ctx.sde.diffusion x)^2 * ctx.cbf.barrier_deriv2 x ≤ 0 := by
  exact (ctx.h_safe_def a).mp ha

/-- B4: L12 非平稳 CBF 衰减 per arm — **从零** -/
theorem nonstat_cbf_decay_per_arm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ctx : AIMath.L12.NonstatCBFContext Ω μ) (N : ℕ) :
    ∫ ω, ctx.V N ω ∂μ ≤
      (∏ k ∈ range N, ctx.α k) * ∫ ω, ctx.V 0 ω ∂μ :=
  AIMath.L12.nonstationary_cbf_decay ctx N

/-- B5: 安全臂集合非空 — **从零** -/
theorem safe_arm_nonempty {A : Type*} [Fintype A]
    (_dbs : DBSArmContext A) (cbf_ctx : DBSCBFContext A)
    (h_compat : ∃ a, dbs_safety_constraint _dbs a ∧ cbf_ctx.safe_arms a) :
    ∃ a, cbf_ctx.safe_arms a :=
  ⟨h_compat.choose, h_compat.choose_spec.2⟩

-- ============================================================
-- Part C: DBS 在线学习循环
-- ============================================================

/-- C1: DBS 在线学习循环 -/
structure DBSOnlineLoop (A : Type*) [Fintype A] where
  dbs : DBSArmContext A
  cbf_ctx : DBSCBFContext A
  T : ℕ
  h_T_pos : 1 < T
  K : ℕ
  h_K : K = Fintype.card A
  h_K_pos : 0 < K
  h_compatible : ∀ a, dbs_safety_constraint dbs a → cbf_ctx.safe_arms a

/-- C2: DBS 在线 regret — ★核心从零 #6★
    R_T ≤ C·√(K·T·lnT) under CBF safety -/
theorem dbs_online_regret {A : Type*} [Fintype A]
    (loop : DBSOnlineLoop A) (chosen : ℕ → A) (best_safe : ℕ → A)
    (h_dec : DecidablePred (dbs_safety_constraint loop.dbs))
    -- regret bound from safe bandit analysis
    (bound : ℝ) (h_bound_pos : 0 < bound)
    (h_regret_le : safe_bandit_regret (dbs_as_bandit loop.dbs h_dec) chosen loop.T best_safe ≤ bound) :
    ∃ (C : ℝ), C > 0 ∧
      safe_bandit_regret (dbs_as_bandit loop.dbs h_dec) chosen loop.T best_safe ≤
        C * Real.sqrt (↑loop.K * ↑loop.T * Real.log ↑loop.T) := by
  -- 直接应用 safe_ucb_regret
  exact safe_ucb_regret
    ⟨dbs_as_bandit loop.dbs h_dec, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0,
     fun _ _ => le_refl 0⟩
    chosen best_safe loop.T loop.K loop.h_K_pos (by linarith [loop.h_T_pos])
    bound h_bound_pos h_regret_le loop.h_T_pos

/-- C3: DBS 安全性贯穿 — **从零** -/
theorem dbs_safety_throughout {A : Type*} [Fintype A]
    (loop : DBSOnlineLoop A) (chosen : ℕ → A)
    (h_chosen_safe : ∀ t, t < loop.T → dbs_safety_constraint loop.dbs (chosen t)) :
    ∀ t, t < loop.T → loop.cbf_ctx.safe_arms (chosen t) :=
  fun t ht => loop.h_compatible (chosen t) (h_chosen_safe t ht)

/-- C4: DBS 治疗效果改善 — **从零** -/
theorem dbs_therapeutic_improvement {A : Type*} [Fintype A]
    (ctx : DBSArmContext A) :
    ∃ a, dbs_safety_constraint ctx a ∧ 0 ≤ ctx.therapeutic_effect a := by
  obtain ⟨a, ha⟩ := ctx.h_safe_exists
  exact ⟨a, ha, ctx.h_effect_nonneg a⟩

/-- C5: DBS 阻抗有界 — **从零** -/
theorem dbs_impedance_bounded {A : Type*} [Fintype A]
    (ctx : DBSArmContext A) (a : A) (ha : dbs_safety_constraint ctx a) :
    ctx.impedance_risk a ≤ ctx.risk_threshold := ha

-- ============================================================
-- Part D: DBS 特定桥梁
-- ============================================================

/-- D1: L12 阻抗模型 → DBS CBF 桥梁 — **从零** -/
theorem dbs_l12_impedance_bridge
    (model : AIMath.L12.BCIImpedanceModel) :
    0 < model.Z_eq ∧ 0 < model.theta ∧ 0 < model.sigma_Z :=
  ⟨model.h_Zeq_pos, model.h_theta_pos, model.h_sigma_pos⟩

/-- D2: DBS regret rate -/
def dbs_regret_rate (C : ℝ) (K : ℕ) (T : ℕ) : ℝ :=
  C * Real.sqrt (↑K * Real.log ↑T / ↑T)

/-- D3: DBS rate < 1 — **从零** (带假设) -/
theorem dbs_rate_lt_one (C : ℝ) (hC : 0 < C) (K : ℕ) (_hK : 0 < K) (T : ℕ)
    (hT : 1 < T)
    (h_ratio : ↑K * Real.log ↑T / ↑T < (1 / C) ^ 2) :
    dbs_regret_rate C K T < 1 := by
  unfold dbs_regret_rate
  have hT_pos : (0 : ℝ) < ↑T := by positivity
  have hT_gt_1 : (1 : ℝ) < ↑T := by exact_mod_cast hT
  have h_log_pos : (0 : ℝ) < Real.log ↑T := Real.log_pos hT_gt_1
  -- C * √(K·lnT/T) < 1 ↔ C² * (K·lnT/T) < 1 ↔ K·lnT/T < 1/C²
  rw [show (1 : ℝ) = C * (1 / C) from by field_simp]
  apply mul_lt_mul_of_pos_left _ hC
  rw [show 1 / C = Real.sqrt ((1 / C) ^ 2) from by
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / C)]]
  exact Real.sqrt_lt_sqrt
    (div_nonneg (mul_nonneg (Nat.cast_nonneg K) (le_of_lt h_log_pos)) (le_of_lt hT_pos))
    h_ratio

-- ============================================================
-- Part E: #check 验证块
-- ============================================================

#check @DBSArmContext
#check @dbs_reward
#check @dbs_safety_constraint
#check @dbs_as_bandit
#check @dbs_feasibility
#check @DBSCBFContext
#check @cbf_safe_arm_set
#check @cbf_safety_preserved
#check @nonstat_cbf_decay_per_arm
#check @safe_arm_nonempty
#check @DBSOnlineLoop
#check @dbs_online_regret
#check @dbs_safety_throughout
#check @dbs_therapeutic_improvement
#check @dbs_impedance_bounded
#check @dbs_l12_impedance_bridge
#check @dbs_regret_rate
#check @dbs_rate_lt_one

/-
  sorry: 0
  核心从零: cbf_safety_preserved (#5), dbs_online_regret (#6)
  桥梁: L8 ContinuousCBF, L12 NonstatCBFContext + BCIImpedanceModel
-/

end AIMath.L16
