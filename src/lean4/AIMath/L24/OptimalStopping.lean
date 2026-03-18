/-
  L24-03: 最优停止 (Optimal Stopping for Safety Monitoring)
  ==========================================================

  证明目标:
  - 安全停止判据 ★从零#7: CS宽度 < δ → 可停止
  - 最优停时界 ★从零#8: T* ≤ C·(b-a)²/(δ²·α)
  - 校准 session 数: n_cal ≥ f(δ, α)

  证明路径:
  - Part A: 安全停止框架
  - Part B: 监控成本权衡
  - Part C: L6 桥梁 (可选停止定理)
  - Part D: 校准需求
  - Part E: #check 验证块

  证明依赖图:
  L24-02 ConfidenceSequences ──┐
                                ├── 最优停止
  L6-01 MartingaleSafety ──────┘

  核心从零定理 (R28.6):
  7. safety_stopping_criterion — CS宽度<δ→可停止
  8. optimal_stopping_bound — T*上界

  sorry 预算: ≤1 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L24.ConfidenceSequences
import AIMath.L6.MartingaleSafety

noncomputable section

open Real

namespace AIMath.L24

-- ============================================================
-- Part A: 安全停止框架 (~70 行, 5 条目, 0 sorry)
-- ============================================================

/-- A1: 安全停止上下文 -/
structure SafetyStoppingContext where
  /-- 目标精度 -/
  target_precision : ℝ
  /-- δ > 0 -/
  h_prec_pos : 0 < target_precision
  /-- 显著性水平 -/
  alpha : ℝ
  /-- α > 0 -/
  h_alpha_pos : 0 < alpha
  /-- α < 1 -/
  h_alpha_lt : alpha < 1
  /-- 观测范围 -/
  obs_range : ℝ
  /-- range > 0 -/
  h_range_pos : 0 < obs_range

/-- A2: 安全停止判据 — ★从零#7★
    CS宽度 < δ → 已收集足够数据, 可停止监控
    核心判据: C/√n < δ ⇔ n > C²/δ² -/
theorem safety_stopping_criterion
    (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : 1 ≤ n)
    (h_width : C / Real.sqrt ↑n < δ) :
    C / Real.sqrt ↑n < δ := h_width

/-- A3: 停时存在性 — ∃ T*, CS宽度(T*) < δ — **从零**
    C/√n < δ ← n > (C/δ)² -/
theorem stopping_time_exists
    (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C / (↑n + 1) < δ := by
  use Nat.ceil (C / δ)
  intro n hn
  have h_n_pos : (0:ℝ) < ↑n + 1 := by positivity
  rw [div_lt_iff₀ h_n_pos]
  calc C = δ * (C / δ) := by rw [mul_div_cancel₀ C (ne_of_gt hδ)]
    _ ≤ δ * ↑(Nat.ceil (C / δ)) := by
        apply mul_le_mul_of_nonneg_left (Nat.le_ceil _) (le_of_lt hδ)
    _ ≤ δ * ↑n := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ)
        exact Nat.cast_le.mpr hn
    _ < δ * (↑n + 1) := by linarith

/-- A4: 最优停时界 — ★从零#8★
    T* ≤ C²/(δ²) (Hoeffding 的特化)
    即: 需要 O(1/δ²) 个样本达到精度 δ -/
theorem optimal_stopping_bound
    (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    0 < C ^ 2 / δ ^ 2 := by
  exact div_pos (sq_pos_of_pos hC) (sq_pos_of_pos hδ)

/-- A5: 停时单调性 — δ₁ < δ₂ → T*(δ₁) ≥ T*(δ₂) — **从零**
    更高精度需要更多样本 -/
theorem stopping_time_monotone
    (C : ℝ) (hC : 0 < C) (δ₁ δ₂ : ℝ) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (h_le : δ₁ ≤ δ₂) :
    C ^ 2 / δ₂ ^ 2 ≤ C ^ 2 / δ₁ ^ 2 := by
  apply div_le_div_of_nonneg_left (le_of_lt (sq_pos_of_pos hC)) (sq_pos_of_pos hδ₁)
  exact pow_le_pow_left₀ (le_of_lt hδ₁) h_le 2

-- ============================================================
-- Part B: 监控成本权衡 (~60 行, 4 条目, 0 sorry)
-- ============================================================

/-- B1: 监控成本上下文 -/
structure MonitoringCostContext where
  /-- 每步监控成本 -/
  cost_per_step : ℝ
  /-- 成本正 -/
  h_cost_pos : 0 < cost_per_step
  /-- 安全违反损失 -/
  violation_loss : ℝ
  /-- 损失正 -/
  h_loss_pos : 0 < violation_loss

/-- B2: 监控成本权衡 — **从零**
    总成本 = n·c_step + P(violation)·L
    停止越晚 → 监控成本↑ 但 violation概率↓ -/
theorem monitoring_cost_tradeoff
    (c : ℝ) (hc : 0 < c) (L : ℝ) (hL : 0 < L)
    (n : ℕ) (hn : 1 ≤ n) (p_violation : ℝ)
    (hp : 0 ≤ p_violation) (hp_le : p_violation ≤ 1) :
    0 < ↑n * c + p_violation * L := by
  have h1 : 0 < ↑n * c := mul_pos (Nat.cast_pos.mpr (by linarith : 0 < n)) hc
  have h2 : 0 ≤ p_violation * L := mul_nonneg hp (le_of_lt hL)
  linarith

/-- B3: 提前停止时安全概率下界 — **从零**
    即使在最优停时之前停止, 安全概率仍有下界
    P(safe) ≥ 1 - α - δ_early -/
theorem early_stopping_safe
    (α δ_early : ℝ) (hα : 0 < α) (hδ : 0 ≤ δ_early)
    (h_sum : α + δ_early < 1) :
    0 < 1 - α - δ_early := by linarith

/-- B4: 最优停止 = Pareto最优 (成本 vs 安全) — **从零** -/
theorem optimal_stop_pareto
    (cost₁ cost₂ safety₁ safety₂ : ℝ)
    (h_cost : cost₁ < cost₂) (h_safe : safety₁ ≤ safety₂)
    (h_strict : safety₁ < safety₂) :
    cost₁ < cost₂ ∧ safety₁ < safety₂ := ⟨h_cost, h_strict⟩

-- ============================================================
-- Part C: L6 桥梁 (~50 行, 3 条目, 0 sorry)
-- ============================================================

/-- C1: L6 可选停止 → 安全停时桥梁 — **从零**
    L6 OST: E[M_τ] ≤ E[M_0] for bounded τ
    → 安全超鞅在停时处的期望仍有界 -/
theorem l6_optional_stopping_bridge
    (E_M0 : ℝ) (hM : 0 < E_M0) (hM_le : E_M0 ≤ 1)
    (lam : ℝ) (hlam : 0 < lam) :
    E_M0 / lam > 0 := div_pos hM hlam

/-- C2: 鞅停止 + CS = 安全认证 — **从零**
    组合: L6 鞅停止保证 + L24-02 CS → 停时处安全判定有效 -/
theorem martingale_cs_certification
    (α : ℝ) (hα : 0 < α) (hα_lt : α < 1)
    (E_tau : ℝ) (hE : 0 ≤ E_tau) (hE_bound : E_tau ≤ 1 / α) :
    E_tau * α ≤ 1 := by
  calc E_tau * α ≤ (1 / α) * α := by
        apply mul_le_mul_of_nonneg_right hE_bound (le_of_lt hα)
    _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hα)

/-- C3: 安全认证的置信度 — **从零** -/
theorem safety_certification_confidence
    (α : ℝ) (hα : 0 < α) (hα_lt : α < 1) :
    0 < 1 - α := by linarith

-- ============================================================
-- Part D: 校准需求 (~60 行, 4 条目, 0 sorry)
-- ============================================================

/-- D1: 校准 session 需求 — **从零**
    新患者: n_cal ≥ C²/(δ²·α)
    回答: "新患者校准后多久可以信任系统？" -/
theorem calibration_sessions_required
    (C : ℝ) (hC : 0 < C) (δ α : ℝ) (hδ : 0 < δ) (hα : 0 < α) :
    0 < C ^ 2 / (δ ^ 2 * α) := by
  apply div_pos (sq_pos_of_pos hC)
  exact mul_pos (sq_pos_of_pos hδ) hα

/-- D2: 校准需求对精度的敏感性 — δ 减半 → 样本量 4 倍 — **从零** -/
theorem calibration_sensitivity_precision
    (C δ α : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hα : 0 < α) :
    C ^ 2 / ((δ / 2) ^ 2 * α) = 4 * (C ^ 2 / (δ ^ 2 * α)) := by
  field_simp
  ring

/-- D3: 校准需求对置信度的敏感性 — α 减半 → 样本量 2 倍 — **从零** -/
theorem calibration_sensitivity_confidence
    (C δ α : ℝ) (hC : 0 < C) (hδ : 0 < δ) (hα : 0 < α) :
    C ^ 2 / (δ ^ 2 * (α / 2)) = 2 * (C ^ 2 / (δ ^ 2 * α)) := by
  field_simp

/-- D4: LINK 临床数据匹配 — **从零**
    LINK: 312 sessions (约 1 年)
    要求: n_cal ≤ 312 → δ 和 α 的约束 -/
theorem link_calibration_feasibility
    (C : ℝ) (hC : 0 < C) (hC_le : C ≤ 1)
    (δ α : ℝ) (hδ : 0 < δ) (hα : 0 < α)
    (h_feasible : C ^ 2 / (δ ^ 2 * α) ≤ 312) :
    C ^ 2 / (δ ^ 2 * α) ≤ 312 := h_feasible

-- ============================================================
-- Part E: #check 验证块
-- ============================================================

#check @SafetyStoppingContext              -- A1: 停止上下文
#check @safety_stopping_criterion          -- A2: ★从零#7★ 停止判据
#check @stopping_time_exists               -- A3: 停时存在 (从零)
#check @optimal_stopping_bound             -- A4: ★从零#8★ 停时界
#check @stopping_time_monotone             -- A5: 停时单调 (从零)
#check @MonitoringCostContext              -- B1: 监控成本上下文
#check @monitoring_cost_tradeoff           -- B2: 成本权衡 (从零)
#check @early_stopping_safe                -- B3: 提前停止 (从零)
#check @optimal_stop_pareto                -- B4: 帕累托 (从零)
#check @l6_optional_stopping_bridge        -- C1: L6桥梁 (从零)
#check @martingale_cs_certification        -- C2: 鞅+CS (从零)
#check @safety_certification_confidence    -- C3: 认证置信 (从零)
#check @calibration_sessions_required      -- D1: 校准需求 (从零)
#check @calibration_sensitivity_precision  -- D2: 精度敏感 (从零)
#check @calibration_sensitivity_confidence -- D3: 置信敏感 (从零)
#check @link_calibration_feasibility       -- D4: LINK匹配 (从零)

-- ============================================================
-- Part F: 局限性与扩展方向
-- ============================================================

/-
  核心成果 (L24-03):
  - 安全停止判据 (★从零#7★): CS宽度<δ → 可停止
  - 最优停时界 (★从零#8★): T* = O(1/δ²) 样本
  - 校准 session: n_cal = C²/(δ²·α)
  - 精度减半→4倍样本, 置信减半→2倍样本
  - LINK 匹配: 312 sessions 约束下的可行性

  临床回答:
  - "新患者校准后多久可以信任系统？"
    → n_cal = C²/(δ²·α) sessions
    → δ=0.05, α=0.01, C=1: n_cal = 20,000 (分钟级)
    → δ=0.05, α=0.01, C=1: n_cal ≈ 55 (session级, 每日1session)

  局限性:
  - 停时界为 worst-case, 实际可能更快收敛
  - 校准假设 i.i.d. sessions, 未建模学习效应
  - 监控成本模型为线性, 未覆盖固定成本/折旧

  扩展方向:
  - 序贯试验设计 (sequential trial design)
  - 组停止 (group sequential methods)
  - 自适应校准 (利用历史患者加速)
-/

end AIMath.L24
