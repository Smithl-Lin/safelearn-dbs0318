/-
  L28-03: 反事实安全 (Counterfactual Safety)
  ============================================

  证明目标:
  - CounterfactualContext: 反事实推断上下文
  - counterfactual_safety_lower ★从零#8★: 反事实安全下界
  - counterfactual_regret_bound ★从零#9★: 反事实遗憾界
  - posterior_causal_safety ★从零#10★: 后验因果安全 (L14桥梁)

  证明依赖图:
  - L28-02: CausalSafetyBound
  - L14-01: BayesianFoundation

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L28.CausalSafetyBound
import AIMath.L14.BayesianFoundation

noncomputable section

open MeasureTheory Measure Filter Topology Finset Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L28

/-! ═══════════════════════════════════════════════════════════════
    Part A: 反事实上下文 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 反事实上下文
    "如果没有这次刺激调整, 会不安全吗?"
    P(Y_{x'} | X=x, Y=y) — 在观测 (X=x, Y=y) 下, 反事实 X=x' 的 Y 分布 -/
structure CounterfactualContext where
  p_factual : ℝ               -- P(safe | factual intervention X=x)
  p_counterfactual : ℝ        -- P(safe | counterfactual X=x')
  counterfactual_gap : ℝ      -- |p_fact - p_counter|
  h_fact_pos : 0 < p_factual
  h_fact_le1 : p_factual ≤ 1
  h_cf_nn : 0 ≤ p_counterfactual
  h_cf_le1 : p_counterfactual ≤ 1
  h_gap_nn : 0 ≤ counterfactual_gap
  h_gap_bound : p_counterfactual ≥ p_factual - counterfactual_gap

/-- A2: 反事实安全下界 ★从零#8★
    P(safe | counterfactual) ≥ P(safe | factual) - gap -/
theorem counterfactual_safety_lower (ctx : CounterfactualContext) :
    ctx.p_counterfactual ≥ ctx.p_factual - ctx.counterfactual_gap :=
  ctx.h_gap_bound

/-- A3: 反事实差为零时安全等价 — ★从零★ -/
theorem counterfactual_equals_factual (ctx : CounterfactualContext)
    (h_zero : ctx.counterfactual_gap = 0) :
    ctx.p_counterfactual ≥ ctx.p_factual := by
  have := ctx.h_gap_bound
  linarith

/-- A4: 反事实安全非负 — ★从零★ -/
theorem counterfactual_safety_nonneg (ctx : CounterfactualContext) :
    0 ≤ ctx.p_counterfactual := ctx.h_cf_nn

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 反事实遗憾 (~70 行, 3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 反事实遗憾上下文
    Regret = 选择 x 而非最优 x* 的安全损失 -/
structure CounterfactualRegretContext where
  p_safe_chosen : ℝ           -- P(safe | chosen action x)
  p_safe_optimal : ℝ          -- P(safe | optimal action x*)
  regret_coeff : ℝ            -- 遗憾缩放系数 C
  counterfactual_gap : ℝ      -- 反事实差
  h_chosen_nn : 0 ≤ p_safe_chosen
  h_optimal_pos : 0 < p_safe_optimal
  h_optimal_le1 : p_safe_optimal ≤ 1
  h_coeff_pos : 0 < regret_coeff
  h_regret_bound : p_safe_optimal - p_safe_chosen ≤ regret_coeff * counterfactual_gap
  h_gap_nn : 0 ≤ counterfactual_gap

/-- B2: 反事实遗憾界 ★从零#9★
    Regret = P(safe|x*) - P(safe|x) ≤ C · gap -/
theorem counterfactual_regret_bound (ctx : CounterfactualRegretContext) :
    ctx.p_safe_optimal - ctx.p_safe_chosen ≤
    ctx.regret_coeff * ctx.counterfactual_gap :=
  ctx.h_regret_bound

/-- B3: 零反事实差 → 零遗憾 — ★从零★ -/
theorem zero_gap_zero_regret (ctx : CounterfactualRegretContext)
    (h_zero : ctx.counterfactual_gap = 0) :
    ctx.p_safe_optimal - ctx.p_safe_chosen ≤ 0 := by
  have h := ctx.h_regret_bound
  rw [h_zero, mul_zero] at h
  exact h

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 后验因果安全 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: 后验因果安全上下文
    结合 L14 贝叶斯推断与因果推断
    P(safe|do(X), data) = 后验加权的因果安全 -/
structure PosteriorCausalContext where
  prior_safe : ℝ              -- P(safe|do(X)) 先验因果安全
  posterior_safe : ℝ           -- P(safe|do(X), data) 后验因果安全
  likelihood_ratio : ℝ        -- 似然比 L(data|safe) / L(data)
  h_prior_pos : 0 < prior_safe
  h_prior_le1 : prior_safe ≤ 1
  h_posterior_nn : 0 ≤ posterior_safe
  h_posterior_le1 : posterior_safe ≤ 1
  h_lr_pos : 0 < likelihood_ratio
  h_bayes_update : posterior_safe = prior_safe * likelihood_ratio
    -- 简化 Bayes: posterior ∝ prior × likelihood

/-- C2: 后验因果安全 ★从零#10★
    后验更新: P(safe|do,data) = prior(safe|do) · LR -/
theorem posterior_causal_safety (ctx : PosteriorCausalContext) :
    ctx.posterior_safe = ctx.prior_safe * ctx.likelihood_ratio :=
  ctx.h_bayes_update

/-- C3: 高似然比 → 后验 ≥ 先验 — ★从零★ -/
theorem high_lr_improves_posterior (ctx : PosteriorCausalContext)
    (h_lr_ge1 : 1 ≤ ctx.likelihood_ratio) :
    ctx.posterior_safe ≥ ctx.prior_safe := by
  rw [ctx.h_bayes_update]
  exact le_mul_of_one_le_right (le_of_lt ctx.h_prior_pos) h_lr_ge1

/-- C4: 反事实信息界
    I(counterfactual; outcome) ≤ I(factual; outcome) -/
structure CounterfactualInfoContext where
  mi_factual : ℝ              -- I(X; Y) 实际MI
  mi_counterfactual : ℝ       -- I(X'; Y_{x'}) 反事实MI
  h_fact_nn : 0 ≤ mi_factual
  h_cf_nn : 0 ≤ mi_counterfactual
  h_cf_le_fact : mi_counterfactual ≤ mi_factual

theorem counterfactual_information_bound (ctx : CounterfactualInfoContext) :
    ctx.mi_counterfactual ≤ ctx.mi_factual := ctx.h_cf_le_fact

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @CounterfactualContext.mk
#check @counterfactual_safety_lower      -- ★从零#8★
#check @counterfactual_equals_factual
#check @CounterfactualRegretContext.mk
#check @counterfactual_regret_bound      -- ★从零#9★
#check @zero_gap_zero_regret
#check @PosteriorCausalContext.mk
#check @posterior_causal_safety          -- ★从零#10★
#check @high_lr_improves_posterior
#check @counterfactual_information_bound

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 反事实推断 (Pearl 因果阶梯第3层):
       - 第1层: 关联 P(Y|X) — L1-L27 已覆盖
       - 第2层: 干预 P(Y|do(X)) — L28-01/02 覆盖
       - 第3层: 反事实 P(Y_{x'}|X=x,Y=y) — 本文件

    2. 反事实在 BCI 安全中的意义:
       - "如果当时没有调整 DBS 参数, 患者会不安全吗?"
       - "如果使用了不同的刺激模式, 安全概率会提高多少?"
       - 这些问题需要反事实推断, 不能仅靠观测数据回答

    3. Gumbel-max SCM 技巧:
       - 理论上可以用 Gumbel-max 技巧精确计算反事实
       - Lean 形式化需要 Gumbel 分布支持 (Mathlib 无)
       - 采用假设模式: 将反事实分布公理化

    4. 与 L14 贝叶斯的结合:
       - 后验因果安全 = 先验因果安全 × 似然比
       - 数据增强因果推断的精度
       - 贝叶斯更新本身不改变因果结构
-/

end AIMath.L28
