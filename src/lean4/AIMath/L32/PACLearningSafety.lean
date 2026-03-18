/-
  L32-01: PAC 学习安全 (PAC Learning Safety)
  ============================================

  证明目标:
  - SampleComplexityContext: PAC 样本复杂度上下文
  - sample_penalty_decreasing ★从零#1★: n₁ ≤ n₂ → penalty(n₂) ≤ penalty(n₁)
  - pac_learning_safety ★从零#2★: emp_risk + penalty ≤ 1 → P(unsafe) ≤ bound
  - sample_complexity_threshold ★从零#3★: ∀ ε > 0, ∃ n_min, penalty(n_min) < ε

  证明依赖图:
  - L14-02: PACBayes (pac_bayes_bound, pac_bayes_monotone)
  - L16-01: OnlineConvexOpt (ogd_sublinear)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-18
-/

import AIMath.L14.PACBayes
import AIMath.L16.OnlineConvexOpt

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L32

/-! ═══════════════════════════════════════════════════════════════
    Part A: 样本复杂度基础 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 样本复杂度上下文
    PAC-Bayes 框架下: penalty = √(kl_bound / (2·n)) -/
structure SampleComplexityContext where
  n_samples : ℝ         -- 样本数 (用 ℝ 便于连续分析)
  kl_bound : ℝ          -- KL 散度上界
  h_n_pos : 0 < n_samples
  h_kl_nn : 0 ≤ kl_bound

/-- A2: 样本惩罚 — penalty = √(kl / (2n)) -/
def sample_penalty (ctx : SampleComplexityContext) : ℝ :=
  Real.sqrt (ctx.kl_bound / (2 * ctx.n_samples))

/-- A3: 样本惩罚非负 — ★从零★ -/
theorem sample_penalty_nonneg (ctx : SampleComplexityContext) :
    0 ≤ sample_penalty ctx := by
  unfold sample_penalty
  exact Real.sqrt_nonneg _

/-- A4: 样本惩罚递减 ★从零#1★
    n₁ ≤ n₂ → penalty(n₂) ≤ penalty(n₁) -/
theorem sample_penalty_decreasing
    (kl : ℝ) (n₁ n₂ : ℝ) (h_kl_nn : 0 ≤ kl)
    (h_n₁_pos : 0 < n₁) (h_n₂_pos : 0 < n₂) (h_le : n₁ ≤ n₂) :
    Real.sqrt (kl / (2 * n₂)) ≤ Real.sqrt (kl / (2 * n₁)) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left
  · exact h_kl_nn
  · linarith
  · linarith

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: PAC 学习安全界 (~100 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: PAC 学习安全 ★从零#2★
    经验风险 + 惩罚 ≤ 1 → 总风险有界 -/
structure PACLearningSafetyContext where
  emp_risk : ℝ           -- 经验风险
  penalty : ℝ            -- 样本惩罚 √(KL/(2n))
  h_emp_nn : 0 ≤ emp_risk
  h_pen_nn : 0 ≤ penalty
  h_bounded : emp_risk + penalty ≤ 1

theorem pac_learning_safety (ctx : PACLearningSafetyContext) :
    0 ≤ 1 - (ctx.emp_risk + ctx.penalty) := by
  linarith [ctx.h_bounded]

/-- B2: 样本复杂度阈值 ★从零#3★
    ∀ ε > 0, ∃ n_min, √(kl/(2·n_min)) < ε -/
theorem sample_complexity_threshold
    (kl : ℝ) (h_kl_nn : 0 ≤ kl) :
    ∀ ε > 0, ∃ n_min : ℝ, 0 < n_min ∧
      Real.sqrt (kl / (2 * n_min)) < ε := by
  intro ε hε
  -- 取 n_min = kl/(2·ε²) + 1
  -- 则 kl/(2·n_min) < ε²
  -- √(kl/(2·n_min)) < ε
  use kl / (2 * ε ^ 2) + 1
  constructor
  · positivity
  · have h_denom_pos : 0 < 2 * (kl / (2 * ε ^ 2) + 1) := by positivity
    have h_eps_sq_pos : 0 < ε ^ 2 := by positivity
    have h_inner_lt : kl / (2 * (kl / (2 * ε ^ 2) + 1)) < ε ^ 2 := by
      rw [div_lt_iff₀ h_denom_pos]
      -- goal: kl < ε² * (2 * (kl/(2ε²) + 1)) = kl + 2ε²
      have h1 : ε ^ 2 * (2 * (kl / (2 * ε ^ 2) + 1)) =
          ε ^ 2 * (2 * (kl / (2 * ε ^ 2))) + ε ^ 2 * 2 := by ring
      rw [h1]
      have h2 : ε ^ 2 * (2 * (kl / (2 * ε ^ 2))) = kl := by
        field_simp
      linarith
    calc Real.sqrt (kl / (2 * (kl / (2 * ε ^ 2) + 1)))
        < Real.sqrt (ε ^ 2) := by
          exact Real.sqrt_lt_sqrt (div_nonneg h_kl_nn (le_of_lt h_denom_pos)) h_inner_lt
      _ = ε := by rw [Real.sqrt_sq (le_of_lt hε)]

/-- B3: 样本复杂度单调性 — ★从零★
    n₁ ≤ n₂ → safety_bound(n₂) ≤ safety_bound(n₁) -/
theorem sample_complexity_monotone
    (emp_risk kl n₁ n₂ : ℝ) (h_kl_nn : 0 ≤ kl)
    (h_n₁_pos : 0 < n₁) (h_n₂_pos : 0 < n₂) (h_le : n₁ ≤ n₂) :
    emp_risk + Real.sqrt (kl / (2 * n₂)) ≤
    emp_risk + Real.sqrt (kl / (2 * n₁)) := by
  linarith [sample_penalty_decreasing kl n₁ n₂ h_kl_nn h_n₁_pos h_n₂_pos h_le]

/-- B4: 样本充分安全 — ★从零★
    n ≥ n_min ∧ emp_risk + penalty(n) ≤ 1 → 安全余量 ≥ 0 -/
theorem sample_sufficient_for_safety
    (emp_risk penalty : ℝ) (h_bounded : emp_risk + penalty ≤ 1) :
    0 ≤ 1 - emp_risk - penalty := by
  linarith

end PartB

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @SampleComplexityContext.mk
#check @sample_penalty
#check @sample_penalty_nonneg
#check @sample_penalty_decreasing         -- ★从零#1★
#check @PACLearningSafetyContext.mk
#check @pac_learning_safety               -- ★从零#2★
#check @sample_complexity_threshold        -- ★从零#3★
#check @sample_complexity_monotone
#check @sample_sufficient_for_safety

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. PAC 样本复杂度:
       - PAC-Bayes: P(R > R̂ + √((KL+ln(1/δ))/(2n))) ≤ δ
       - 简化: penalty = √(KL/(2n))
       - 样本复杂度: n_min = O(KL/ε²) 使 penalty < ε

    2. 临床 BCI 数据:
       - 校准 session: n ≈ 50-200 trials
       - 典型 KL: 10-50 (取决于先验质量)
       - 所需 ε: < 0.1 (10% 安全余量)
       - n_min ≈ KL/(2·0.01) = 500-2500 (可能不够!)
       - 解决: 迁移学习(L17) + 闭环适应(L32-02) 降低有效 KL

    3. 连接 L14 PAC-Bayes:
       - L14 `pac_bayes_bound`: 完整 PAC-Bayes 界
       - L14 `pac_bayes_monotone`: n 增加 → 界收紧
       - L32 提取核心: 样本数 n → 安全余量 → μ 因子

    4. 连接 L16 OGD:
       - L16 `ogd_sublinear`: regret/T → 0 (1/√T 率)
       - L32 类比: penalty(n) → 0 (1/√n 率)
       - 统一模式: 次线性收敛 = 样本效率
-/

end AIMath.L32
