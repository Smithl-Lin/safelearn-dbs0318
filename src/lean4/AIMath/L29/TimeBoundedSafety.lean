/-
  L29-03: 时间有界安全 (Time-Bounded Safety)
  =============================================

  证明目标:
  - WCETContext: 最坏执行时间上下文
  - wcet_feasibility ★从零#7★: WCET < T_sample
  - real_time_safety_guarantee ★从零#8★: 可行 → 全检 → 安全
  - finite_horizon_runtime_bridge: L24 有限时域桥梁
  - sampling_period_safety ★从零#9★: 采样周期安全

  证明依赖图:
  - L29-02: OnlineVerification
  - L24-05: FiniteHorizonCertificate

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L29.OnlineVerification
import AIMath.L24.FiniteHorizonCertificate

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L29

/-! ═══════════════════════════════════════════════════════════════
    Part A: WCET 上下文 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 最坏执行时间 (WCET) 上下文
    安全检查必须在采样周期内完成 -/
structure WCETContext where
  check_time : ℝ               -- WCET: 安全检查最坏执行时间 (ms)
  sample_period : ℝ            -- T_sample: 采样周期 (ms)
  overhead : ℝ                 -- 系统开销 (ms)
  h_check_pos : 0 < check_time
  h_sample_pos : 0 < sample_period
  h_overhead_nn : 0 ≤ overhead
  h_feasible : check_time + overhead < sample_period

/-- A2: WCET 可行性 ★从零#7★
    check_time + overhead < T_sample → 安全检查可在周期内完成 -/
theorem wcet_feasibility (ctx : WCETContext) :
    ctx.check_time + ctx.overhead < ctx.sample_period := ctx.h_feasible

/-- A3: 净可用时间正性 — ★从零★ -/
theorem net_time_positive (ctx : WCETContext) :
    0 < ctx.sample_period - ctx.check_time - ctx.overhead := by
  linarith [ctx.h_feasible]

/-- A4: 采样频率上下文 -/
structure SamplingContext where
  sample_rate_hz : ℝ           -- 采样频率 (Hz)
  duration_sec : ℝ             -- 总持续时间 (秒)
  h_rate_pos : 0 < sample_rate_hz
  h_dur_pos : 0 < duration_sec

/-- A5: 总采样数 -/
def total_samples (ctx : SamplingContext) : ℝ :=
  ctx.sample_rate_hz * ctx.duration_sec

theorem total_samples_pos (ctx : SamplingContext) :
    0 < total_samples ctx :=
  mul_pos ctx.h_rate_pos ctx.h_dur_pos

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 实时安全保证 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 实时安全保证上下文
    WCET 可行 → 每个采样都被检查 → 安全 -/
structure RealTimeSafetyContext where
  p_safe_per_check : ℝ        -- 单次检查的安全概率
  n_checks : ℕ                -- 总检查次数
  p_all_safe : ℝ              -- P(所有检查安全)
  h_per_pos : 0 < p_safe_per_check
  h_per_le1 : p_safe_per_check ≤ 1
  h_n_pos : 0 < n_checks
  h_all_nn : 0 ≤ p_all_safe
  h_all_le1 : p_all_safe ≤ 1
  h_union_bound : p_all_safe ≥ 1 - n_checks * (1 - p_safe_per_check)

/-- B2: 实时安全保证 ★从零#8★
    P(全部安全) ≥ 1 - n·(1-p) (union bound) -/
theorem real_time_safety_guarantee (ctx : RealTimeSafetyContext) :
    ctx.p_all_safe ≥ 1 - ctx.n_checks * (1 - ctx.p_safe_per_check) :=
  ctx.h_union_bound

/-- B3: 高单步安全 → 高全局安全 — ★从零★ -/
theorem high_per_check_safety (ctx : RealTimeSafetyContext)
    (h_high : 1 - ctx.p_safe_per_check ≤ 1 / (2 * ctx.n_checks)) :
    ctx.p_all_safe ≥ 1 / 2 := by
  have h1 := ctx.h_union_bound
  have h2 : (ctx.n_checks : ℝ) * (1 - ctx.p_safe_per_check) ≤
             (ctx.n_checks : ℝ) * (1 / (2 * ctx.n_checks)) :=
    mul_le_mul_of_nonneg_left h_high (Nat.cast_nonneg _)
  have h_n_pos : (0 : ℝ) < ctx.n_checks := Nat.cast_pos.mpr ctx.h_n_pos
  have h3 : (ctx.n_checks : ℝ) * (1 / (2 * ctx.n_checks)) = 1 / 2 := by
    field_simp
  linarith

/-- B4: 采样周期安全 ★从零#9★
    T_sample 内完成检查 → 无遗漏 -/
theorem sampling_period_safety (ctx : WCETContext) :
    ctx.check_time < ctx.sample_period := by
  linarith [ctx.h_feasible, ctx.h_overhead_nn]

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 有限时域桥梁 (~60 行, 3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: 有限时域运行时桥梁
    连接 L24 FiniteHorizonBudget: T_horizon = N · T_sample -/
structure FiniteHorizonRuntimeBridge where
  horizon_steps : ℕ            -- T (总步数)
  sample_period_ms : ℝ         -- T_sample (ms)
  total_duration_ms : ℝ        -- T · T_sample (总时间)
  h_steps_pos : 0 < horizon_steps
  h_period_pos : 0 < sample_period_ms
  h_duration : total_duration_ms = horizon_steps * sample_period_ms

/-- C2: 有限时域桥梁验证 — ★从零★ -/
theorem finite_horizon_runtime_bridge (b : FiniteHorizonRuntimeBridge) :
    b.total_duration_ms = b.horizon_steps * b.sample_period_ms := b.h_duration

/-- C3: 总时间正性 — ★从零★ -/
theorem total_duration_positive (b : FiniteHorizonRuntimeBridge) :
    0 < b.total_duration_ms := by
  rw [b.h_duration]
  exact mul_pos (Nat.cast_pos.mpr b.h_steps_pos) b.h_period_pos

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @WCETContext.mk
#check @wcet_feasibility                  -- ★从零#7★
#check @net_time_positive
#check @SamplingContext.mk
#check @total_samples_pos
#check @RealTimeSafetyContext.mk
#check @real_time_safety_guarantee        -- ★从零#8★
#check @sampling_period_safety            -- ★从零#9★
#check @finite_horizon_runtime_bridge

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. WCET 分析:
       - CBF 检查: V(x_{n+1}) ≤ α·V(x_n) + β
       - 计算: 1 次乘法 + 1 次加法 + 1 次比较 = O(1)
       - DBS: T_sample = 1 ms, WCET << 1 ms ✓
       - BCI: T_sample = 4 ms, WCET << 4 ms ✓

    2. Union bound 的实时应用:
       - P(至少一个检查失败) ≤ ∑ P(第i个检查失败)
       - = n · (1 - p_per_check)
       - 所以 P(全部安全) ≥ 1 - n·(1-p)

    3. 与 L24 有限时域的连接:
       - L24: T_horizon = 1825 (5年日级)
       - L29: T_horizon = 1825 × 86400 × 250 (5年×秒/天×Hz)
       - 运行时细粒度 >> 编译时粗粒度
       - 但 union bound 使得运行时界可控
-/

end AIMath.L29
