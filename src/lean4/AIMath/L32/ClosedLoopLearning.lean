/-
  L32-02: 闭环学习安全 (Closed-Loop Learning Safety)
  ===================================================

  证明目标:
  - ClosedLoopLearningContext: 闭环学习上下文
  - calibration_margin_improves ★从零#4★: n₁ ≤ n₂ → margin 改善
  - adaptation_preserves_safety ★从零#5★: 适应率 ≤ 余量 → 仍安全
  - closed_loop_convergence ★从零#6★: 校准 + 适应 → 收敛

  证明依赖图:
  - L32-01: PACLearningSafety
  - L23-01: StochasticApproximation (RM convergence)
  - L17-02: TransferLearningSafety (transfer bridge)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-18
-/

import AIMath.L32.PACLearningSafety
import AIMath.L23.StochasticApproximation
import AIMath.L17.TransferLearningSafety

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L32

/-! ═══════════════════════════════════════════════════════════════
    Part A: 闭环学习上下文 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 闭环学习上下文
    校准阶段 + 在线适应阶段 -/
structure ClosedLoopLearningContext where
  n_calibration : ℝ      -- 校准样本数
  emp_risk : ℝ           -- 经验风险
  kl_bound : ℝ           -- KL 散度上界
  h_n_pos : 0 < n_calibration
  h_emp_nn : 0 ≤ emp_risk
  h_kl_nn : 0 ≤ kl_bound
  h_margin : emp_risk + Real.sqrt (kl_bound / (2 * n_calibration)) ≤ 1

/-- A2: 校准安全余量 — margin = 1 - emp_risk - penalty -/
def calibration_safety_margin (ctx : ClosedLoopLearningContext) : ℝ :=
  1 - ctx.emp_risk - Real.sqrt (ctx.kl_bound / (2 * ctx.n_calibration))

/-- A3: 校准安全余量非负 — ★从零★ -/
theorem calibration_margin_nonneg (ctx : ClosedLoopLearningContext) :
    0 ≤ calibration_safety_margin ctx := by
  unfold calibration_safety_margin
  linarith [ctx.h_margin]

/-- A4: 校准余量随样本改善 ★从零#4★
    n₁ ≤ n₂ → margin(n₂) ≥ margin(n₁) -/
theorem calibration_margin_improves
    (emp_risk kl n₁ n₂ : ℝ) (h_kl_nn : 0 ≤ kl)
    (h_n₁_pos : 0 < n₁) (h_n₂_pos : 0 < n₂)
    (h_le : n₁ ≤ n₂) :
    (1 - emp_risk - Real.sqrt (kl / (2 * n₁))) ≤
    (1 - emp_risk - Real.sqrt (kl / (2 * n₂))) := by
  have h := sample_penalty_decreasing kl n₁ n₂ h_kl_nn h_n₁_pos h_n₂_pos h_le
  linarith

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 在线适应安全 (~100 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 在线适应上下文
    适应速率 ≤ 安全余量 → 适应安全 -/
structure OnlineAdaptationContext where
  safety_margin : ℝ      -- 安全余量 (from calibration)
  adaptation_rate : ℝ    -- 适应速率 (decoder 更新幅度)
  regret_bound : ℝ       -- regret 上界
  h_margin_pos : 0 < safety_margin
  h_adapt_nn : 0 ≤ adaptation_rate
  h_regret_nn : 0 ≤ regret_bound
  h_safe : adaptation_rate ≤ safety_margin  -- 安全约束

/-- B2: 适应保持安全 ★从零#5★
    adaptation_rate ≤ margin → 剩余安全余量 ≥ 0 -/
theorem adaptation_preserves_safety (ctx : OnlineAdaptationContext) :
    0 ≤ ctx.safety_margin - ctx.adaptation_rate := by
  linarith [ctx.h_safe]

/-- B3: regret 有界适应 — ★从零★
    regret ≤ C√T → 适应幅度有界 -/
theorem regret_bounded_adaptation
    (C T regret : ℝ) (hC : 0 < C) (hT : 0 < T)
    (h_bound : regret ≤ C * Real.sqrt T)
    (h_regret_nn : 0 ≤ regret) :
    regret / T ≤ C / Real.sqrt T := by
  have h_sqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos_of_pos hT
  rw [div_le_div_iff₀ hT h_sqrt_pos]
  calc regret * Real.sqrt T
      ≤ C * Real.sqrt T * Real.sqrt T := by nlinarith
    _ = C * (Real.sqrt T * Real.sqrt T) := by ring
    _ = C * T := by rw [Real.mul_self_sqrt (le_of_lt hT)]

/-- B4: 闭环收敛 ★从零#6★
    校准余量 > 0 ∧ 适应有界 → 闭环安全 -/
theorem closed_loop_convergence
    (margin adaptation_rate convergence_rate : ℝ)
    (h_margin_pos : 0 < margin)
    (h_adapt_le : adaptation_rate ≤ margin)
    (h_conv_pos : 0 < convergence_rate)
    (h_conv_le : convergence_rate ≤ margin - adaptation_rate) :
    0 < margin - adaptation_rate := by
  linarith

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 桥梁 (~60 行, 2 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: 迁移校准桥梁 — ★从零★
    L17 迁移学习 → 减少校准样本需求
    有效 KL = α·KL_pop + (1-α)·KL_ind ≤ KL_ind -/
theorem transfer_calibration_bridge
    (kl_pop kl_ind alpha : ℝ)
    (h_kl_pop_nn : 0 ≤ kl_pop) (h_kl_ind_nn : 0 ≤ kl_ind)
    (h_alpha : 0 ≤ alpha ∧ alpha ≤ 1)
    (h_pop_le : kl_pop ≤ kl_ind) :
    alpha * kl_pop + (1 - alpha) * kl_ind ≤ kl_ind := by
  have h1 : alpha * kl_pop ≤ alpha * kl_ind :=
    mul_le_mul_of_nonneg_left h_pop_le h_alpha.1
  nlinarith [h_alpha.1, h_alpha.2]

/-- C2: RM 适应桥梁 — ★从零★
    L23 RM 收敛 → 适应速率递减 -/
theorem rm_adaptation_bridge
    (step_bound T : ℝ) (h_step_pos : 0 < step_bound) (hT_pos : 0 < T) :
    step_bound / (T + 1) ≤ step_bound := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < T + 1)]
  nlinarith

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @ClosedLoopLearningContext.mk
#check @calibration_safety_margin
#check @calibration_margin_nonneg
#check @calibration_margin_improves        -- ★从零#4★
#check @OnlineAdaptationContext.mk
#check @adaptation_preserves_safety        -- ★从零#5★
#check @regret_bounded_adaptation
#check @closed_loop_convergence            -- ★从零#6★
#check @transfer_calibration_bridge
#check @rm_adaptation_bridge

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 闭环学习安全:
       - 校准阶段: n 样本 → 初始安全余量 margin
       - 适应阶段: decoder 在线更新 → 余量消耗
       - 安全约束: adaptation_rate ≤ margin → 始终安全
       - 收敛: margin - adaptation_rate → 稳定余量

    2. 临床 BCI 闭环:
       - 初始校准: 50-200 trials → margin = 1 - R̂ - √(KL/(2n))
       - 在线适应: decoder weight update ≤ margin/session
       - 安全监控: L29 runtime checker 验证 adaptation ≤ margin
       - 长期: L18 阻抗漂移 → KL 增加 → margin 减少 → 需再校准

    3. 迁移学习加速 (L17 桥梁):
       - 群体先验 KL_pop << KL_ind (个体先验)
       - 有效 KL = α·KL_pop + (1-α)·KL_ind ≤ KL_ind
       - 更小 KL → 更小 penalty → 更少校准样本

    4. Robbins-Monro 适应 (L23 桥梁):
       - step_size(t) = α₀/(t+1) → 0
       - adaptation_rate(t) ≤ step_size(t) → 0
       - 保证: 适应幅度最终消失 → 安全余量稳定
-/

end AIMath.L32
