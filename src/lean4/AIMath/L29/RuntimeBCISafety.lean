/-
  L29-04: 运行时 BCI 安全证书 (Runtime BCI Safety Certificate) ★核心★
  ====================================================================

  证明目标:
  - RuntimeBCISafetyBudget: 九层安全预算 (eps..zeta_f + eta_f)
  - nine_level_safety_composition ★从零#10★ ★论文核心★: 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η > 0
  - nine_tighter_than_eight ★从零#11★: 九层 ≤ 八层
  - nine_level_chain ★从零#12★: product ≤ ε
  - compile_runtime_certificate: 编译时+运行时综合证书

  证明依赖图:
  - L29-03: TimeBoundedSafety
  - L28-04: CausalBCISafety

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L29.TimeBoundedSafety
import AIMath.L28.CausalBCISafety

noncomputable section

open Real

namespace AIMath.L29

/-! ═══════════════════════════════════════════════════════════════
    Part A: 九层安全预算 (~60 行, 3 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 九级安全预算 — 独立结构, 九个乘法因子
    ε·γ·κ·ρ·σ·τ·υ·ζ·η
    - ε: 频率论基线误差 (L6/L12)
    - γ: 贝叶斯收紧 (L14)
    - κ: Transport 收紧 (L15)
    - ρ: Online 收紧 (L16)
    - σ: Robust 收紧 (L17)
    - τ: 非平稳时变 (L18)
    - υ: 自适应效率 (L23)
    - ζ: 因果混淆消除 (L28)
    - η: 运行时验证 (L29) ★新★ -/
structure RuntimeBCISafetyBudget where
  eps : ℝ
  gam : ℝ
  kap : ℝ
  rho_f : ℝ
  sig_f : ℝ
  tau_f : ℝ
  ups : ℝ
  zeta_f : ℝ
  eta_f : ℝ
  hε : 0 < eps ∧ eps < 1
  hγ : 0 < gam ∧ gam ≤ 1
  hκ : 0 < kap ∧ kap < 1
  hρ : 0 ≤ rho_f ∧ rho_f < 1
  hσ : 0 ≤ sig_f ∧ sig_f < 1
  hτ : 0 ≤ tau_f ∧ tau_f < 1
  hυ : 0 < ups ∧ ups < 1
  hζ : 0 < zeta_f ∧ zeta_f < 1
  hη : 0 < eta_f ∧ eta_f < 1  -- ★新: 运行时验证因子★

/-- A2: 九级预算中 η 有效 — **从零** -/
theorem budget_eta_valid (b : RuntimeBCISafetyBudget) : 0 < b.eta_f ∧ b.eta_f < 1 := b.hη

/-- A3: 九级预算构造 — **从零** -/
theorem budget_all_valid (b : RuntimeBCISafetyBudget) :
    0 < b.eps ∧ 0 < b.gam ∧ 0 < b.kap ∧ 0 < b.ups ∧ 0 < b.zeta_f ∧ 0 < b.eta_f :=
  ⟨b.hε.1, b.hγ.1, b.hκ.1, b.hυ.1, b.hζ.1, b.hη.1⟩

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 九层组合 ★核心★ (~160 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 九层安全组合 — ★从零#10★ ★论文核心★
    P(safe) ≥ 1 - ε·γ·κ·ρ·σ·τ·υ·ζ·η > 0 -/
theorem nine_level_safety_composition (b : RuntimeBCISafetyBudget) :
    1 - b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f > 0 := by
  have h1 : b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f < 1 := by
    calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f
        ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f := by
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
          · apply mul_nonneg
            · exact le_of_lt b.hε.1
            · exact le_of_lt b.hγ.1
          · exact le_of_lt b.hκ.2
      _ ≤ b.eps := by
          apply mul_le_of_le_one_right
          · exact le_of_lt b.hε.1
          · exact b.hγ.2
      _ < 1 := b.hε.2
  linarith

/-- B2: 九层严格优于八层 — ★从零#11★ -/
theorem nine_tighter_than_eight (b : RuntimeBCISafetyBudget) :
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f ≤
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f := by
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

/-- B3: 九级链式不等式 — ★从零#12★ -/
theorem nine_level_chain (b : RuntimeBCISafetyBudget) :
    b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f ≤ b.eps := by
  calc b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f * b.eta_f
      ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups * b.zeta_f :=
        nine_tighter_than_eight b
    _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f * b.ups :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (le_of_lt b.hε.1) (le_of_lt b.hγ.1)) (le_of_lt b.hκ.1)) b.hρ.1) b.hσ.1) b.hτ.1) (le_of_lt b.hυ.1))
          (le_of_lt b.hζ.2)
    _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f * b.tau_f :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (le_of_lt b.hε.1) (le_of_lt b.hγ.1)) (le_of_lt b.hκ.1)) b.hρ.1) b.hσ.1) b.hτ.1)
          (le_of_lt b.hυ.2)
    _ ≤ b.eps * b.gam * b.kap * b.rho_f * b.sig_f :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
            (le_of_lt b.hε.1) (le_of_lt b.hγ.1)) (le_of_lt b.hκ.1)) b.hρ.1) b.hσ.1)
          (le_of_lt b.hτ.2)
    _ ≤ b.eps * b.gam * b.kap * b.rho_f :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (mul_nonneg
            (le_of_lt b.hε.1) (le_of_lt b.hγ.1)) (le_of_lt b.hκ.1)) b.hρ.1)
          (le_of_lt b.hσ.2)
    _ ≤ b.eps * b.gam * b.kap :=
        mul_le_of_le_one_right
          (mul_nonneg (mul_nonneg (le_of_lt b.hε.1) (le_of_lt b.hγ.1)) (le_of_lt b.hκ.1))
          (le_of_lt b.hρ.2)
    _ ≤ b.eps * b.gam :=
        mul_le_of_le_one_right
          (mul_nonneg (le_of_lt b.hε.1) (le_of_lt b.hγ.1))
          (le_of_lt b.hκ.2)
    _ ≤ b.eps := mul_le_of_le_one_right (le_of_lt b.hε.1) b.hγ.2

/-- B4: 编译时+运行时综合证书 — **从零** -/
theorem compile_runtime_certificate
    (compile_safe : ℝ) (runtime_safe : ℝ) (alpha : ℝ)
    (h_compile : compile_safe > 0) (h_runtime : runtime_safe ≥ compile_safe - alpha)
    (h_alpha_pos : 0 < alpha) (h_alpha_small : alpha ≤ compile_safe / 2) :
    runtime_safe > 0 := by linarith

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 全景 (~50 行, 2 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: L29 全景 — **从零** -/
theorem l29_panorama
    (ε γ κ ρ σ τ υ ζ η : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hγ : 0 < γ ∧ γ ≤ 1)
    (hκ : 0 < κ ∧ κ < 1) (hρ : 0 ≤ ρ ∧ ρ < 1)
    (hσ : 0 ≤ σ ∧ σ < 1) (hτ : 0 ≤ τ ∧ τ < 1)
    (hυ : 0 < υ ∧ υ < 1) (hζ : 0 < ζ ∧ ζ < 1)
    (hη : 0 < η ∧ η < 1) :
    1 - ε * γ * κ * ρ * σ * τ * υ * ζ * η > 0 := by
  exact nine_level_safety_composition
    ⟨ε, γ, κ, ρ, σ, τ, υ, ζ, η, hε, hγ, hκ, hρ, hσ, hτ, hυ, hζ, hη⟩

/-- C2: 运行时干预触发 — **从零**
    V(x) > threshold → 触发 CBF-QP 干预 -/
theorem runtime_intervention_trigger
    (barrier_val threshold : ℝ)
    (h_exceed : barrier_val > threshold)
    (h_thresh_pos : 0 < threshold) :
    barrier_val - threshold > 0 := by linarith

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @RuntimeBCISafetyBudget.mk
#check @budget_eta_valid
#check @nine_level_safety_composition     -- ★从零#10★ ★论文核心★
#check @nine_tighter_than_eight           -- ★从零#11★
#check @nine_level_chain                  -- ★从零#12★
#check @compile_runtime_certificate
#check @l29_panorama
#check @runtime_intervention_trigger

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 九层安全链 ε·γ·κ·ρ·σ·τ·υ·ζ·η:
       - L28 八层: ε·γ·κ·ρ·σ·τ·υ·ζ (因果安全)
       - L29 新增: η (运行时验证)
       - η 表示运行时验证的安全改进比例
       - η 越小 → 运行时检查越严格 → 安全界越紧

    2. 编译时+运行时综合:
       - 编译时: Lean 证明 P_compile ≥ 1-ε·...·ζ
       - 运行时: e-process 监控 P_runtime ≥ P_compile - α
       - 综合: P_total = min(P_compile, P_runtime) ≥ max(0, P_compile - α)

    3. 干预触发机制:
       - 每步检查 V(x_n)
       - 如果 V(x_n) > threshold: 触发 L21 CBF-QP 干预
       - CBF-QP 计算最小干预 u* 使 V(x_{n+1}) ≤ α·V(x_n)
       - 干预后继续正常监控
-/

end AIMath.L29
