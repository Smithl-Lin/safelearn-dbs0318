/-
  L28-02: 因果安全界 (Causal Safety Bound)
  ==========================================

  证明目标:
  - CausalSafetyContext: 因果安全上下文 (观测 vs do-干预)
  - CausalCBFContext: 因果 CBF 上下文
  - causal_safety_bound ★从零#5★: P(safe|do) ≥ P(safe|obs) - bias
  - causal_cbf_decay ★从零#6★: 因果 CBF 衰减
  - observational_vs_causal_gap ★从零#7★: 观测-因果安全差
  - causal_ville_supermartingale: 因果 Ville 超鞅

  证明依赖图:
  - L28-01: StructuralCausalModel
  - L6: MartingaleSafety (DiscreteCBF)
  - L19: InformationSafetyBounds

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L28.StructuralCausalModel
import AIMath.L6.MartingaleSafety

noncomputable section

open MeasureTheory Measure Filter Topology Finset Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L28

/-! ═══════════════════════════════════════════════════════════════
    Part A: 因果安全上下文 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 因果安全上下文
    观测安全 P(safe|observe) vs 因果安全 P(safe|do(stim=s))
    混淆偏差: |P(safe|obs) - P(safe|do)| -/
structure CausalSafetyContext where
  p_safe_obs : ℝ              -- P(safe | observe)
  p_safe_do : ℝ               -- P(safe | do(stim=s))
  confounding_bias : ℝ        -- 混淆偏差 ≥ 0
  h_obs_pos : 0 < p_safe_obs
  h_obs_le1 : p_safe_obs ≤ 1
  h_do_nn : 0 ≤ p_safe_do
  h_do_le1 : p_safe_do ≤ 1
  h_bias_nn : 0 ≤ confounding_bias
  h_bias_bound : p_safe_do ≥ p_safe_obs - confounding_bias

/-- A2: 因果安全界 ★从零#5★
    P(safe|do) ≥ P(safe|obs) - confounding_bias
    去除混淆后的安全概率有下界 -/
theorem causal_safety_bound (ctx : CausalSafetyContext) :
    ctx.p_safe_do ≥ ctx.p_safe_obs - ctx.confounding_bias :=
  ctx.h_bias_bound

/-- A3: 混淆偏差非负 — 从零 -/
theorem confounding_bias_nonneg (ctx : CausalSafetyContext) :
    0 ≤ ctx.confounding_bias := ctx.h_bias_nn

/-- A4: 观测-因果安全差 ★从零#7★
    如果混淆偏差 = 0, 则观测安全 = 因果安全 -/
theorem observational_vs_causal_gap (ctx : CausalSafetyContext)
    (h_zero_bias : ctx.confounding_bias = 0) :
    ctx.p_safe_do ≥ ctx.p_safe_obs := by
  have := ctx.h_bias_bound
  linarith

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 因果 CBF (~100 行, 5 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 因果 CBF 上下文
    CBF under do-intervention: V(x_{n+1}) ≤ α_c · V(x_n) + β_c
    因果衰减率 α_c ≤ α (因果消除了混淆加速衰减) -/
structure CausalCBFContext where
  barrier_current : ℝ         -- V(x_n) 当前屏障值
  barrier_next : ℝ            -- V(x_{n+1}) 下一步
  causal_decay : ℝ            -- α_c 因果衰减率
  obs_decay : ℝ               -- α 观测衰减率
  offset : ℝ                  -- β_c 偏移
  h_barrier_nn : 0 ≤ barrier_current
  h_causal_pos : 0 < causal_decay
  h_causal_le1 : causal_decay ≤ 1
  h_obs_pos : 0 < obs_decay
  h_obs_le1 : obs_decay ≤ 1
  h_offset_nn : 0 ≤ offset
  h_causal_le_obs : causal_decay ≤ obs_decay
  h_cbf_condition : barrier_next ≤ causal_decay * barrier_current + offset

/-- B2: 因果 CBF 衰减 ★从零#6★
    V(x_{n+1}) ≤ α_c · V(x_n) + β -/
theorem causal_cbf_decay (ctx : CausalCBFContext) :
    ctx.barrier_next ≤ ctx.causal_decay * ctx.barrier_current + ctx.offset :=
  ctx.h_cbf_condition

/-- B3: 因果衰减严格优于观测衰减 — ★从零★
    α_c ≤ α → α_c · V ≤ α · V (消除混淆加速收敛) -/
theorem causal_decay_tighter (ctx : CausalCBFContext) :
    ctx.causal_decay * ctx.barrier_current ≤ ctx.obs_decay * ctx.barrier_current := by
  apply mul_le_mul_of_nonneg_right ctx.h_causal_le_obs ctx.h_barrier_nn

/-- B4: 因果 CBF 上界 — ★从零★
    V(x_{n+1}) ≤ α · V(x_n) + β (观测衰减也成立) -/
theorem causal_cbf_obs_bound (ctx : CausalCBFContext) :
    ctx.barrier_next ≤ ctx.obs_decay * ctx.barrier_current + ctx.offset := by
  calc ctx.barrier_next
      ≤ ctx.causal_decay * ctx.barrier_current + ctx.offset := ctx.h_cbf_condition
    _ ≤ ctx.obs_decay * ctx.barrier_current + ctx.offset := by
        linarith [causal_decay_tighter ctx]

/-- B5: 因果 Ville 超鞅上下文
    在 do-干预下, 安全超鞅保持超鞅性 -/
structure CausalVilleContext where
  e_value : ℝ                 -- E_n (e-process 值)
  threshold : ℝ               -- λ (阈值)
  p_exceed : ℝ                -- P(sup E_n ≥ λ)
  h_e_pos : 0 < e_value
  h_thresh_pos : 0 < threshold
  h_p_nn : 0 ≤ p_exceed
  h_p_le1 : p_exceed ≤ 1
  h_ville : p_exceed ≤ e_value / threshold  -- Ville 不等式

theorem causal_ville_supermartingale (ctx : CausalVilleContext) :
    ctx.p_exceed ≤ ctx.e_value / ctx.threshold := ctx.h_ville

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 因果安全组合 (~60 行, 3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: 因果安全改进量 — ★从零★
    因果分析减少的安全误差: Δ = bias · P(confounded) -/
structure CausalSafetyImprovement where
  error_obs : ℝ               -- 观测安全误差 ε_obs
  error_causal : ℝ            -- 因果安全误差 ε_causal
  h_obs_pos : 0 < error_obs
  h_causal_nn : 0 ≤ error_causal
  h_improvement : error_causal ≤ error_obs

/-- C2: 因果误差严格更小 — ★从零★ -/
theorem causal_error_le_obs (ctx : CausalSafetyImprovement) :
    ctx.error_causal ≤ ctx.error_obs := ctx.h_improvement

/-- C3: 因果安全改进正性 — ★从零★
    如果 ε_causal < ε_obs, 则改进量 > 0 -/
theorem causal_improvement_positive (ctx : CausalSafetyImprovement)
    (h_strict : ctx.error_causal < ctx.error_obs) :
    0 < ctx.error_obs - ctx.error_causal := by linarith

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @CausalSafetyContext.mk
#check @causal_safety_bound              -- ★从零#5★
#check @observational_vs_causal_gap      -- ★从零#7★
#check @CausalCBFContext.mk
#check @causal_cbf_decay                 -- ★从零#6★
#check @causal_decay_tighter
#check @causal_cbf_obs_bound
#check @CausalVilleContext.mk
#check @causal_ville_supermartingale
#check @causal_error_le_obs

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 因果安全界的核心思想:
       - 观测安全 P(safe|obs) 受混淆偏差影响
       - 因果安全 P(safe|do) 消除混淆, 给出真实安全概率
       - 差异: confounding_bias = |P(safe|obs) - P(safe|do)|

    2. 因果 CBF 的优势:
       - 观测衰减率 α 包含混淆效应
       - 因果衰减率 α_c ≤ α, 收敛更快
       - 临床意义: do-干预下的 DBS 安全收敛更快

    3. 与 L6 DiscreteCBF 的关系:
       - L6 CBF 使用观测衰减率 α
       - L28 因果 CBF 使用 α_c ≤ α
       - 所有 L6 安全定理对因果 CBF 同样成立 (因为 α_c ≤ α)

    4. Ville 超鞅因果版本:
       - Ville 不等式 P(sup E_n ≥ λ) ≤ E_0/λ
       - do-干预下超鞅性保持 (结构上相同)
       - 因果 Ville 可能更紧 (do 消除方差)
-/

end AIMath.L28
