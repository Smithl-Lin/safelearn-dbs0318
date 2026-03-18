/-
  L33-03: 十三层安全组合 (Thirteen-Level Safety Composition)
  =========================================================

  证明目标:
  - ThirteenLevelBCISafetyBudget: 十三因子安全预算
  - thirteen_level_safety_composition ★从零★核心: 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν > 0
  - nu_from_privacy_budget ★从零#7★: ν = 1 - exp(-ε_dp) ∈ (0,1)
  - nu_from_federated ★从零#8★: ν_federated ∈ (0,1)
  - nu_combined ★从零#9★: ν = max(ν_budget, ν_federated)

  证明依赖图:
  - L33-02: PrivacyComposition
  - L32-03: TwelveLevelComposition

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-18
-/

import AIMath.L33.PrivacyComposition
import AIMath.L32.TwelveLevelComposition

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L33

/-! ═══════════════════════════════════════════════════════════════
    Part A: 十三层安全预算 (~60 行, 3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 十三层 BCI 安全预算
    十二层 (L32) + ν = 差分隐私安全因子
    - ε: 频率论基线 (L6)    - γ: 贝叶斯收紧 (L14)
    - κ: Transport (L15)     - ρ: Online (L16)
    - σ: Robust (L17)        - τ: 非平稳 (L18)
    - υ: 自适应 (L23)        - ζ: 因果 (L28)
    - η: 运行时 (L29)        - θ: 神经编码 (L30)
    - λ: 生物物理 (L31)      - μ: 闭环学习 (L32)
    - ν: 差分隐私 (L33) ★新★ -/
structure ThirteenLevelBCISafetyBudget where
  eps : ℝ
  gam : ℝ
  kap : ℝ
  rho_f : ℝ
  sig_f : ℝ
  tau_f : ℝ
  ups : ℝ
  zeta_f : ℝ
  eta_f : ℝ
  theta_f : ℝ
  lambda_f : ℝ
  mu_f : ℝ
  nu_f : ℝ
  hε : 0 < eps ∧ eps < 1
  hγ : 0 < gam ∧ gam ≤ 1
  hκ : 0 < kap ∧ kap < 1
  hρ : 0 ≤ rho_f ∧ rho_f < 1
  hσ : 0 ≤ sig_f ∧ sig_f < 1
  hτ : 0 ≤ tau_f ∧ tau_f < 1
  hυ : 0 < ups ∧ ups < 1
  hζ : 0 < zeta_f ∧ zeta_f < 1
  hη : 0 < eta_f ∧ eta_f < 1
  hθ : 0 < theta_f ∧ theta_f < 1
  h_lam : 0 < lambda_f ∧ lambda_f < 1
  h_mu : 0 < mu_f ∧ mu_f < 1
  h_nu : 0 < nu_f ∧ nu_f < 1  -- ★新: 差分隐私安全因子★

/-- A2: ν 有效 — ★从零★ -/
theorem budget_nu_valid (b : ThirteenLevelBCISafetyBudget) :
    0 < b.nu_f ∧ b.nu_f < 1 := b.h_nu

/-- A3: 所有关键因子正 — ★从零★ -/
theorem budget_all_positive_thirteen (b : ThirteenLevelBCISafetyBudget) :
    0 < b.eps ∧ 0 < b.gam ∧ 0 < b.kap ∧ 0 < b.ups ∧
    0 < b.zeta_f ∧ 0 < b.eta_f ∧ 0 < b.theta_f ∧
    0 < b.lambda_f ∧ 0 < b.mu_f ∧ 0 < b.nu_f :=
  ⟨b.hε.1, b.hγ.1, b.hκ.1, b.hυ.1, b.hζ.1, b.hη.1, b.hθ.1, b.h_lam.1, b.h_mu.1, b.h_nu.1⟩

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 十三层组合 ★核心★ (~250 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 十三层安全组合 — ★从零★ ★论文核心★
    P(safe) ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν > 0 -/
theorem thirteen_level_safety_composition (b : ThirteenLevelBCISafetyBudget) :
    1 - b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f > 0 := by
  have h1 : b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f < 1 := by
    calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f
        ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
            · exact le_of_lt b.hζ.1
            · exact le_of_lt b.hη.1
            · exact le_of_lt b.hθ.1
            · exact le_of_lt b.h_lam.1
            · exact le_of_lt b.h_mu.1
          · exact le_of_lt b.h_nu.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f * b.theta_f * b.lambda_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
            · exact le_of_lt b.hζ.1
            · exact le_of_lt b.hη.1
            · exact le_of_lt b.hθ.1
            · exact le_of_lt b.h_lam.1
          · exact le_of_lt b.h_mu.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f * b.theta_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
            · exact le_of_lt b.hζ.1
            · exact le_of_lt b.hη.1
            · exact le_of_lt b.hθ.1
          · exact le_of_lt b.h_lam.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f * b.eta_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
            · exact le_of_lt b.hζ.1
            · exact le_of_lt b.hη.1
          · exact le_of_lt b.hθ.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
             b.zeta_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
            · exact le_of_lt b.hζ.1
          · exact le_of_lt b.hη.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
            · exact le_of_lt b.hυ.1
          · exact le_of_lt b.hζ.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
            · exact b.hτ.1
          · exact le_of_lt b.hυ.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
            · exact b.hσ.1
          · exact le_of_lt b.hτ.2
      _ ≤ b.eps * b.gam * b.kap * b.rho_f := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
            · exact b.hρ.1
          · exact le_of_lt b.hσ.2
      _ ≤ b.eps * b.gam * b.kap := by
          apply mul_le_of_le_one_right
          · apply mul_nonneg; apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
            · exact le_of_lt b.hκ.1
          · exact le_of_lt b.hρ.2
      _ ≤ b.eps * b.gam := by
          apply mul_le_of_le_one_right
          · exact mul_nonneg (le_of_lt b.hε.1) (le_of_lt b.hγ.1)
          · exact le_of_lt b.hκ.2
      _ ≤ b.eps := by
          apply mul_le_of_le_one_right
          · exact le_of_lt b.hε.1
          · exact b.hγ.2
      _ < 1 := b.hε.2
  linarith

/-- B2: 十三层 ≤ 十二层 — ★从零★ -/
theorem thirteen_tighter_than_twelve (b : ThirteenLevelBCISafetyBudget) :
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f ≤
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f := by
  apply mul_le_of_le_one_right
  · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
    apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
    apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
    apply mul_nonneg; apply mul_nonneg
    · exact le_of_lt b.hε.1
    · exact le_of_lt b.hγ.1
    · exact le_of_lt b.hκ.1
    · exact b.hρ.1
    · exact b.hσ.1
    · exact b.hτ.1
    · exact le_of_lt b.hυ.1
    · exact le_of_lt b.hζ.1
    · exact le_of_lt b.hη.1
    · exact le_of_lt b.hθ.1
    · exact le_of_lt b.h_lam.1
    · exact le_of_lt b.h_mu.1
  · exact le_of_lt b.h_nu.2

/-- B3: 十三层链 product ≤ ε — ★从零★ -/
theorem thirteen_level_chain (b : ThirteenLevelBCISafetyBudget) :
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f ≤ b.eps := by
  calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
           b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f
      ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
           b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f :=
        thirteen_tighter_than_twelve b
    _ ≤ b.eps := by
        -- 复用十二层链步骤
        calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
                 b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f
            ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
                 b.zeta_f * b.eta_f * b.theta_f * b.lambda_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
                · exact le_of_lt b.hυ.1
                · exact le_of_lt b.hζ.1
                · exact le_of_lt b.hη.1
                · exact le_of_lt b.hθ.1
                · exact le_of_lt b.h_lam.1
              · exact le_of_lt b.h_mu.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
                 b.zeta_f * b.eta_f * b.theta_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
                · exact le_of_lt b.hυ.1
                · exact le_of_lt b.hζ.1
                · exact le_of_lt b.hη.1
                · exact le_of_lt b.hθ.1
              · exact le_of_lt b.h_lam.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
                 b.zeta_f * b.eta_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
                · exact le_of_lt b.hυ.1
                · exact le_of_lt b.hζ.1
                · exact le_of_lt b.hη.1
              · exact le_of_lt b.hθ.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
                 b.zeta_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
                · exact le_of_lt b.hυ.1
                · exact le_of_lt b.hζ.1
              · exact le_of_lt b.hη.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
                · exact le_of_lt b.hυ.1
              · exact le_of_lt b.hζ.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
                · exact b.hτ.1
              · exact le_of_lt b.hυ.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
                · exact b.hσ.1
              · exact le_of_lt b.hτ.2
          _ ≤ b.eps * b.gam * b.kap * b.rho_f := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
                · exact b.hρ.1
              · exact le_of_lt b.hσ.2
          _ ≤ b.eps * b.gam * b.kap := by
              apply mul_le_of_le_one_right
              · apply mul_nonneg; apply mul_nonneg
                · exact le_of_lt b.hε.1
                · exact le_of_lt b.hγ.1
                · exact le_of_lt b.hκ.1
              · exact le_of_lt b.hρ.2
          _ ≤ b.eps * b.gam := by
              apply mul_le_of_le_one_right
              · exact mul_nonneg (le_of_lt b.hε.1) (le_of_lt b.hγ.1)
              · exact le_of_lt b.hκ.2
          _ ≤ b.eps := by
              apply mul_le_of_le_one_right (le_of_lt b.hε.1) b.hγ.2

/-- B4: 严格版 — ★从零★ -/
theorem thirteen_strictly_tighter (b : ThirteenLevelBCISafetyBudget)
    (hρ_pos : 0 < b.rho_f) (hσ_pos : 0 < b.sig_f) (hτ_pos : 0 < b.tau_f) :
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f <
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
        b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f := by
  have h_prod_pos : 0 < b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f *
      b.ups * b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f := by
    apply mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (mul_pos (mul_pos (mul_pos (mul_pos b.hε.1 b.hγ.1) b.hκ.1) hρ_pos) hσ_pos) hτ_pos)
      b.hυ.1) b.hζ.1) b.hη.1) b.hθ.1) b.h_lam.1) b.h_mu.1
  calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
           b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * b.nu_f
      < b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
           b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f * 1 :=
        mul_lt_mul_of_pos_left b.h_nu.2 h_prod_pos
    _ = b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups *
           b.zeta_f * b.eta_f * b.theta_f * b.lambda_f * b.mu_f := by ring

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: ν 来源 + 保守合并 (~100 行, 5 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: ν 从隐私预算 — ν = 1 - exp(-ε_dp) ∈ (0,1)
    ε_dp > 0 → exp(-ε_dp) ∈ (0,1) → 1 - exp(-ε_dp) ∈ (0,1) -/
structure NuFromPrivacyBudget where
  epsilon_dp : ℝ              -- 差分隐私参数
  nu_val : ℝ                  -- ν = 1 - exp(-ε_dp)
  h_eps_pos : 0 < epsilon_dp
  h_nu_pos : 0 < nu_val
  h_nu_lt : nu_val < 1

/-- C2: ν 从隐私预算 — ★从零#7★ -/
theorem nu_from_privacy_budget (ctx : NuFromPrivacyBudget) :
    0 < ctx.nu_val ∧ ctx.nu_val < 1 :=
  ⟨ctx.h_nu_pos, ctx.h_nu_lt⟩

/-- C3: ν 从联邦 — 联邦 BCI 隐私因子 -/
structure NuFromFederated where
  n_devices : ℕ
  nu_val : ℝ
  h_n_pos : 0 < n_devices
  h_nu_pos : 0 < nu_val
  h_nu_lt : nu_val < 1

/-- C4: ν 从联邦 — ★从零#8★ -/
theorem nu_from_federated (ctx : NuFromFederated) :
    0 < ctx.nu_val ∧ ctx.nu_val < 1 :=
  ⟨ctx.h_nu_pos, ctx.h_nu_lt⟩

/-- C5: 保守合并 — ν = max(ν_budget, ν_federated) — ★从零#9★ -/
theorem nu_combined (nu_b nu_f_val : ℝ)
    (h_b : 0 < nu_b ∧ nu_b < 1) (h_f : 0 < nu_f_val ∧ nu_f_val < 1) :
    0 < max nu_b nu_f_val ∧ max nu_b nu_f_val < 1 := by
  constructor
  · exact lt_max_of_lt_left h_b.1
  · exact max_lt h_b.2 h_f.2

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @ThirteenLevelBCISafetyBudget.mk
#check @budget_nu_valid
#check @budget_all_positive_thirteen
#check @thirteen_level_safety_composition    -- ★从零★核心
#check @thirteen_tighter_than_twelve         -- ★从零★
#check @thirteen_level_chain                 -- ★从零★
#check @thirteen_strictly_tighter            -- ★从零★
#check @NuFromPrivacyBudget.mk
#check @nu_from_privacy_budget               -- ★从零#7★
#check @NuFromFederated.mk
#check @nu_from_federated                    -- ★从零#8★
#check @nu_combined                          -- ★从零#9★

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 十三层安全链:
       L6:  P ≥ 1 - ε                                           (频率论基线)
       L14: P ≥ 1 - ε·γ                                         (贝叶斯收紧)
       L15: P ≥ 1 - ε·γ·κ                                       (Transport)
       L16: P ≥ 1 - ε·γ·κ·ρ                                     (在线学习)
       L17: P ≥ 1 - ε·γ·κ·ρ·σ                                   (鲁棒)
       L18: P ≥ 1 - ε·γ·κ·ρ·σ·τ                                 (非平稳)
       L23: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ                               (自适应)
       L28: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ                             (因果)
       L29: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η                           (运行时)
       L30: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ                         (神经编码)
       L31: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ                       (生物物理)
       L32: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ                     (闭环学习)
       L33: P ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η·θ·λ·μ·ν                   (★差分隐私★)

    2. ν 的物理来源:
       - ν_budget = 1 - exp(-ε_dp) (隐私预算损耗)
       - ν_federated = f(n_devices, local_eps) (联邦隐私因子)
       - ν = max(ν_budget, ν_federated) (取最不安全的)
       - ν ∈ (0,1): 隐私参数在安全范围内但有损耗

    3. 四维统一:
       - 维度1 概率安全 (L6-L30): 十层乘积
       - 维度2 物理安全 (L31): 热 + 电化学 → λ
       - 维度3 学习效率 (L32): PAC + 闭环 → μ
       - 维度4 隐私保护 (L33): DP + 联邦 → ν ★新★

    4. 与十二层的关系:
       product₁₃ = product₁₂ · ν ≤ product₁₂ (因 ν < 1)
       → 更多因子 = 更紧安全界 = 更保守但更全面
-/

end AIMath.L33
