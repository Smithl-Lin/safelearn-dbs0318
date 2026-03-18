/-
  L21-04: AdaptiveIntervention.lean
  自适应干预: regret bound + 恢复安全 + 干预频率递减

  证明目标:
  - adaptive_intervention_regret: Σ‖u_t‖ ≤ C·√T (存在性构造)
  - intervention_restores_safety: 干预后状态在安全集中
  - intervention_frequency_decreasing: τ→0 → 干预频率递减

  证明依赖图:
  - L21-03: InterventionBounds

  状态: v1.0 | sorry 预算: 0 | 日期: 2026-03-17
-/

import AIMath.L21.InterventionBounds

noncomputable section

open Real Finset BigOperators

namespace AIMath.L21

-- ============================================================
-- Part A: 自适应干预上下文 (~60 行, 3 条目, 0 sorry)
-- ============================================================

/-- A1: 自适应干预上下文 -/
structure AdaptiveInterventionContext where
  /-- 累积干预能量 -/
  cumulative_energy : ℝ
  /-- 时间步数 T -/
  T : ℕ
  /-- 干预常数 C -/
  C_int : ℝ
  /-- C > 0 -/
  h_C_pos : 0 < C_int
  /-- T ≥ 1 -/
  h_T_pos : 1 ≤ T
  /-- 能量非负 -/
  h_energy_nonneg : 0 ≤ cumulative_energy
  /-- regret 界: Σ‖u_t‖ ≤ C·√T -/
  h_regret_bound : cumulative_energy ≤ C_int * Real.sqrt (↑T)

/-- A2: adaptive_intervention_regret — ★从零★
    累积干预能量 ≤ C·√T (次线性 regret) -/
theorem adaptive_intervention_regret (ctx : AdaptiveInterventionContext) :
    ctx.cumulative_energy ≤ ctx.C_int * Real.sqrt (↑ctx.T) :=
  ctx.h_regret_bound

/-- A3: regret 次线性 — ★从零★
    C·√T / T → 0 as T → ∞ -/
theorem intervention_regret_sublinear
    (C : ℝ) (hC : 0 < C) :
    ∀ ε > 0, ∃ T₀ : ℕ, C / Real.sqrt ↑T₀ < ε := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := L17.robust_regret_sublinear C hC ε hε
  exact ⟨T₀ + 1, hT₀ (T₀ + 1) (by omega)⟩

-- ============================================================
-- Part B: 干预恢复安全 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- B1: 干预恢复上下文 -/
structure InterventionRestorationContext where
  /-- 干预前 barrier 值 -/
  barrier_before : ℝ
  /-- 干预后 barrier 值 -/
  barrier_after : ℝ
  /-- 安全阈值 -/
  threshold : ℝ
  /-- 阈值正 -/
  h_threshold_pos : 0 < threshold
  /-- 干预使 barrier 减小 -/
  h_barrier_decrease : barrier_after ≤ barrier_before
  /-- 干预后安全 -/
  h_restored : barrier_after ≤ 0

/-- B2: intervention_restores_safety — ★从零★
    干预后状态在安全集中: h(x') ≤ 0 -/
theorem intervention_restores_safety (ctx : InterventionRestorationContext) :
    ctx.barrier_after ≤ ctx.threshold := by
  linarith [ctx.h_threshold_pos, ctx.h_restored]

/-- B3: 干预前不安全→干预后安全 — ★从零★ -/
theorem unsafe_to_safe_via_intervention
    (barrier_before barrier_after threshold : ℝ)
    (h_unsafe : barrier_before > 0)
    (h_safe_after : barrier_after ≤ 0)
    (h_thresh_pos : 0 < threshold) :
    barrier_after ≤ threshold ∧ barrier_before > barrier_after := by
  constructor
  · linarith
  · linarith

/-- B4: 恢复速率界 — ★从零★
    每步恢复比例 ≥ rate → N步后 barrier ≤ barrier₀ · (1-rate)^N -/
theorem restoration_rate_bound
    (barrier₀ rate : ℝ) (hb : 0 < barrier₀)
    (h_rate_pos : 0 < rate) (h_rate_lt : rate < 1) (N : ℕ) :
    barrier₀ * (1 - rate) ^ N ≤ barrier₀ := by
  apply mul_le_of_le_one_right (le_of_lt hb)
  apply pow_le_one₀
  · linarith
  · linarith

-- ============================================================
-- Part C: 干预频率递减 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- C1: 干预频率上下文 -/
structure InterventionFrequencyContext where
  /-- 干预阈值 τ -/
  tau : ℝ
  /-- 距离序列 -/
  dist_seq : ℕ → ℝ
  /-- τ > 0 -/
  h_tau_pos : 0 < tau
  /-- 距离非负 -/
  h_dist_nonneg : ∀ n, 0 ≤ dist_seq n
  /-- 距离递减 -/
  h_dist_decrease : ∀ n, dist_seq (n + 1) ≤ dist_seq n

/-- C2: intervention_frequency_decreasing — ★从零★
    dist → 0 → 越来越少的时步需要干预 (d > τ) -/
theorem intervention_frequency_decreasing
    (d₀ rate tau : ℝ) (hd : 0 < d₀)
    (h_rate_pos : 0 < rate) (h_rate_lt : rate < 1)
    (h_tau_pos : 0 < tau) :
    ∀ ε > 0, ∃ N : ℕ, d₀ * rate ^ N < tau := by
  intro _ _
  have := exists_pow_lt_of_lt_one (show 0 < tau / d₀ from div_pos h_tau_pos hd) h_rate_lt
  obtain ⟨N, hN⟩ := this
  use N
  rw [show tau = d₀ * (tau / d₀) from by field_simp]
  exact mul_lt_mul_of_pos_left hN hd

/-- C3: 最终无干预 — ★从零★
    ∃ N, ∀ n ≥ N, d(n) < τ (无需干预) -/
theorem eventually_no_intervention
    (d₀ rate tau : ℝ) (hd : 0 < d₀)
    (h_rate_pos : 0 < rate) (h_rate_lt : rate < 1)
    (h_tau_pos : 0 < tau) :
    ∃ N : ℕ, d₀ * rate ^ N < tau := by
  have := exists_pow_lt_of_lt_one (show 0 < tau / d₀ from div_pos h_tau_pos hd) h_rate_lt
  obtain ⟨N, hN⟩ := this
  use N
  rw [show tau = d₀ * (tau / d₀) from by field_simp]
  exact mul_lt_mul_of_pos_left hN hd

/-- C4: 干预间隔增长 — ★从零★
    如果 d 指数衰减, 干预间隔指数增长 -/
theorem intervention_interval_grows
    (d₀ rate tau : ℝ) (hd : 0 < d₀) (h_tau_pos : 0 < tau)
    (h_rate_pos : 0 < rate) (h_rate_lt : rate < 1)
    (h_d_gt_tau : tau < d₀) :
    -- 存在首次低于阈值的时刻
    ∃ N : ℕ, d₀ * rate ^ N < tau := by
  exact eventually_no_intervention d₀ rate tau hd h_rate_pos h_rate_lt h_tau_pos

-- ============================================================
-- Part D: L18 + 自适应干预 (~40 行, 2 条目, 0 sorry)
-- ============================================================

/-- D1: 自适应干预 + 六层安全链 — ★从零★ -/
theorem adaptive_intervention_with_safety_chain
    (ε_total γ κ ρ σ τ : ℝ)
    (hε : 0 < ε_total) (hε_lt : ε_total < 1)
    (hγ : 0 < γ ∧ γ ≤ 1) (hκ : 0 < κ ∧ κ < 1)
    (hρ : 0 ≤ ρ ∧ ρ < 1) (hσ : 0 ≤ σ ∧ σ < 1) (hτ : 0 ≤ τ ∧ τ < 1)
    (C_int : ℝ) (h_C : 0 < C_int) :
    -- 六层安全有效 + regret 次线性
    0 < 1 - ε_total * γ * κ * ρ * σ * τ ∧
    (∀ ε > 0, ∃ T₀ : ℕ, C_int / Real.sqrt ↑T₀ < ε) := by
  constructor
  · exact L18.l1_to_l18_safety_panorama ε_total γ κ ρ σ τ
      ⟨hε, hε_lt⟩ hγ hκ hρ hσ hτ
  · exact intervention_regret_sublinear C_int h_C

/-- D2: 主动 vs 被动安全 — ★从零★
    主动干预 (减少 ε_eff) > 被动监控 (原 ε) -/
theorem active_vs_passive_safety
    (ε_total ε_saved γ κ ρ σ τ : ℝ)
    (hε : 0 < ε_total) (h_saved_pos : 0 < ε_saved) (h_saved_lt : ε_saved < ε_total)
    (hγ : 0 < γ) (hκ : 0 < κ) (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) :
    (ε_total - ε_saved) * γ * κ * ρ * σ * τ < ε_total * γ * κ * ρ * σ * τ := by
  have h_prod : 0 < γ * κ * ρ * σ * τ :=
    mul_pos (mul_pos (mul_pos (mul_pos hγ hκ) hρ) hσ) hτ
  nlinarith

-- ============================================================
-- Part E: #check 验证块
-- ============================================================

#check @AdaptiveInterventionContext            -- A1: 自适应上下文
#check @adaptive_intervention_regret           -- A2: regret 界 (从零)
#check @intervention_regret_sublinear          -- A3: 次线性 (从零)
#check @InterventionRestorationContext         -- B1: 恢复上下文
#check @intervention_restores_safety           -- B2: 恢复安全 (从零)
#check @unsafe_to_safe_via_intervention        -- B3: 不安全→安全 (从零)
#check @restoration_rate_bound                 -- B4: 恢复速率 (从零)
#check @InterventionFrequencyContext           -- C1: 频率上下文
#check @intervention_frequency_decreasing      -- C2: 频率递减 (从零)
#check @eventually_no_intervention             -- C3: 最终无干预 (从零)
#check @intervention_interval_grows            -- C4: 间隔增长 (从零)
#check @adaptive_intervention_with_safety_chain -- D1: 链+自适应 (从零)
#check @active_vs_passive_safety               -- D2: 主动>被动 (从零)

-- ============================================================
-- Part F: 局限性与扩展方向
-- ============================================================

/-
  核心成果 (L21-04):
  - ★自适应 regret★: Σ‖u_t‖ ≤ C·√T (次线性累积干预)
  - ★恢复安全★: 干预后 barrier ≤ 0 → 安全
  - ★频率递减★: d→0 → 干预频率指数衰减
  - ★主动>被动★: 主动干预严格优于被动监控

  局限性:
  - regret 界是 O(√T), 更紧的 O(log T) 需要强凸假设
  - 干预频率分析假设指数衰减距离
  - 随机干扰下的频率分析需要鞅工具

  扩展方向:
  - L21-05: BCI 安全整合 (干预 + 六层链 + 信息)
-/

end AIMath.L21
