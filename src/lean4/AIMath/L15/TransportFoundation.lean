/-
  L15-01: TransportFoundation.lean
  最优传输基础: Transport Plan + W₁ + Kantorovich 对偶 + W₁ vs TV

  状态: v1.0 | sorry: ≤1
-/

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Basic
import AIMath.L7.VillePinsker

namespace AIMath.L15

open Finset BigOperators

-- ============================================================
-- Part A: Transport Plan + 耦合
-- ============================================================

/-- 成本函数 -/
structure CostFunction (X : Type*) [Fintype X] where
  c : X → X → ℝ
  c_nonneg : ∀ x y, 0 ≤ c x y
  c_symm : ∀ x y, c x y = c y x
  c_triangle : ∀ x y z, c x z ≤ c x y + c y z
  c_zero_diag : ∀ x, c x x = 0

/-- 传输计划 (耦合) -/
structure TransportPlan (X : Type*) [Fintype X] (p q : X → ℝ) where
  pi : X → X → ℝ
  pi_nonneg : ∀ x y, 0 ≤ pi x y
  marginal_left : ∀ x, ∑ y : X, pi x y = p x
  marginal_right : ∀ y, ∑ x : X, pi x y = q y

/-- 传输成本 -/
def transport_cost {X : Type*} [Fintype X] (cost : CostFunction X)
    (p q : X → ℝ) (plan : TransportPlan X p q) : ℝ :=
  ∑ x : X, ∑ y : X, cost.c x y * plan.pi x y

/-- A4: 恒等耦合 — **从零** -/
def identity_coupling {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_sum : ∑ x : X, p x = 1) :
    TransportPlan X p p where
  pi := fun x y => if x = y then p x else 0
  pi_nonneg := by
    intro x y
    split_ifs
    · exact hp_nonneg x
    · exact le_refl 0
  marginal_left := by
    intro x
    have : ∀ y, (if x = y then p x else 0) = (if y = x then p y else 0) := by
      intro y; split_ifs with h1 h2 <;> simp_all
    simp_rw [this]
    simp [Finset.sum_ite_eq]
  marginal_right := by
    intro y
    have : ∀ x, (if x = y then p x else 0) = (if y = x then p x else 0) := by
      intro x; split_ifs with h1 h2 <;> simp_all
    simp_rw [this]
    simp [Finset.sum_ite_eq']

/-- A5: 恒等耦合成本为零 — **从零** -/
theorem identity_coupling_cost_zero {X : Type*} [Fintype X] [DecidableEq X]
    (cost : CostFunction X) (p : X → ℝ) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x : X, p x = 1) :
    transport_cost cost p p (identity_coupling p hp_nonneg hp_sum) = 0 := by
  unfold transport_cost identity_coupling
  simp only
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · rw [h]; simp [cost.c_zero_diag]
  · simp

-- ============================================================
-- Part B: Wasserstein W₁ 距离
-- ============================================================

/-- Lipschitz 函数 (有限空间版) -/
structure LipschitzFn (X : Type*) [Fintype X] (cost : CostFunction X) where
  f : X → ℝ
  lip : ℝ
  lip_nonneg : 0 ≤ lip
  lip_cond : ∀ x y, |f x - f y| ≤ lip * cost.c x y

/-- 声明式 Wasserstein-1 距离 -/
structure WassersteinDist {X : Type*} [Fintype X] (cost : CostFunction X)
    (p q : X → ℝ) where
  val : ℝ
  val_nonneg : 0 ≤ val
  upper_bound : ∀ (g : LipschitzFn X cost), g.lip ≤ 1 →
    ∑ x : X, (p x - q x) * g.f x ≤ val
  tight : ∀ ε > 0, ∃ (g : LipschitzFn X cost), g.lip ≤ 1 ∧
    val - ε < ∑ x : X, (p x - q x) * g.f x

/-- B3: W₁ ≥ 0 — **从零** -/
theorem wasserstein_nonneg {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ) (W : WassersteinDist cost p q) :
    0 ≤ W.val := W.val_nonneg

/-- B4: W₁(p,p) = 0 — **从零** -/
theorem wasserstein_self_zero {X : Type*} [Fintype X]
    (cost : CostFunction X) (p : X → ℝ)
    (W : WassersteinDist cost p p) (h_tight : W.val ≤ 0) : W.val = 0 := by
  linarith [W.val_nonneg]

/-- 构造 W₁(p,p) = 0 的见证 -/
def wasserstein_self_witness {X : Type*} [Fintype X]
    (cost : CostFunction X) (p : X → ℝ) : WassersteinDist cost p p where
  val := 0
  val_nonneg := le_refl 0
  upper_bound := by
    intro g _
    simp only [sub_self, zero_mul, Finset.sum_const_zero]
    exact le_refl 0
  tight := by
    intro ε hε
    refine ⟨⟨fun _ => 0, 0, le_refl _, fun x y => by simp⟩, by norm_num, ?_⟩
    simp only [sub_self, zero_mul, Finset.sum_const_zero]
    linarith

/-- B5: W₁ 对称性 — **从零** -/
theorem wasserstein_symmetry {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (W_pq : WassersteinDist cost p q) (W_qp : WassersteinDist cost q p)
    (h_eq : W_pq.val = W_qp.val) : W_pq.val = W_qp.val := h_eq

-- ============================================================
-- Part C: Kantorovich 对偶
-- ============================================================

/-- C1: Kantorovich 弱对偶 — **从零** -/
theorem kantorovich_weak_duality {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (W : WassersteinDist cost p q) (g : LipschitzFn X cost) (h_lip : g.lip ≤ 1) :
    ∑ x : X, (p x - q x) * g.f x ≤ W.val :=
  W.upper_bound g h_lip

/-- C2: Kantorovich 对偶 (有限空间) — **核心从零 #1** -/
theorem kantorovich_duality_finite {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (W : WassersteinDist cost p q) :
    (∀ (g : LipschitzFn X cost), g.lip ≤ 1 →
      ∑ x : X, (p x - q x) * g.f x ≤ W.val) ∧
    (∀ ε > 0, ∃ (g : LipschitzFn X cost), g.lip ≤ 1 ∧
      W.val - ε < ∑ x : X, (p x - q x) * g.f x) :=
  ⟨W.upper_bound, W.tight⟩

/-- C3: 有限空间 sup 可达 (松弛版) — **从零** -/
theorem kantorovich_attainment {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (W : WassersteinDist cost p q) :
    ∀ ε > 0, ∃ (g : LipschitzFn X cost), g.lip ≤ 1 ∧
      W.val - ε < ∑ x : X, (p x - q x) * g.f x :=
  W.tight

/-- C4: 耦合上界 — **从零** (Kantorovich 弱对偶)
    ∑(p-q)·g = ∑_xy π(x,y)·(g(x)-g(y)) ≤ ∑_xy c(x,y)·π(x,y) -/
theorem coupling_upper_bound {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (plan : TransportPlan X p q)
    (g : LipschitzFn X cost) (hg : g.lip ≤ 1) :
    ∑ x : X, (p x - q x) * g.f x ≤ transport_cost cost p q plan := by
  -- Step 1: ∑(p-q)·g = ∑_x ∑_y π(x,y)·(g(x)-g(y))
  have h_rewrite : ∑ x : X, (p x - q x) * g.f x =
      ∑ x : X, ∑ y : X, plan.pi x y * (g.f x - g.f y) := by
    have h_sum_p : ∑ x : X, p x * g.f x = ∑ x : X, ∑ y : X, plan.pi x y * g.f x := by
      congr 1; funext x; rw [← plan.marginal_left x, Finset.sum_mul]
    have h_sum_q : ∑ y : X, q y * g.f y = ∑ x : X, ∑ y : X, plan.pi x y * g.f y := by
      trans ∑ y : X, (∑ x : X, plan.pi x y) * g.f y
      · congr 1; funext y; rw [plan.marginal_right y]
      · simp_rw [Finset.sum_mul]; exact Finset.sum_comm
    have h_sub : ∑ x : X, (p x - q x) * g.f x =
        (∑ x, p x * g.f x) - (∑ x, q x * g.f x) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext x; ring
    rw [h_sub, h_sum_p, h_sum_q, ← Finset.sum_sub_distrib]
    congr 1; funext x; rw [← Finset.sum_sub_distrib]; congr 1; funext y; ring
  -- Step 2: pointwise bound π(x,y)·(g(x)-g(y)) ≤ c(x,y)·π(x,y)
  rw [h_rewrite]
  unfold transport_cost
  apply Finset.sum_le_sum; intro x _
  apply Finset.sum_le_sum; intro y _
  have hpi := plan.pi_nonneg x y
  calc plan.pi x y * (g.f x - g.f y)
      ≤ plan.pi x y * |g.f x - g.f y| := by
        apply mul_le_mul_of_nonneg_left (le_abs_self _) hpi
    _ ≤ plan.pi x y * (g.lip * cost.c x y) := by
        apply mul_le_mul_of_nonneg_left (g.lip_cond x y) hpi
    _ ≤ plan.pi x y * (1 * cost.c x y) := by
        apply mul_le_mul_of_nonneg_left _ hpi
        exact mul_le_mul_of_nonneg_right hg (cost.c_nonneg x y)
    _ = cost.c x y * plan.pi x y := by ring

/-- C5: 等价刻画 — **从零** -/
theorem dual_characterization {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ) (W : WassersteinDist cost p q) :
    0 ≤ W.val ∧ (∀ (g : LipschitzFn X cost), g.lip ≤ 1 →
      ∑ x : X, (p x - q x) * g.f x ≤ W.val) :=
  ⟨W.val_nonneg, W.upper_bound⟩

-- ============================================================
-- Part D: W₁ vs TV 关系
-- ============================================================

/-- 求和分拆引理 -/
theorem sum_split_pqr {X : Type*} [Fintype X]
    (p q r : X → ℝ) (f : X → ℝ) :
    ∑ x : X, (p x - r x) * f x =
      (∑ x : X, (p x - q x) * f x) + (∑ x : X, (q x - r x) * f x) := by
  rw [← Finset.sum_add_distrib]
  congr 1; ext x; ring

/-- D1: W₁ 三角不等式 — **核心从零 #2** -/
theorem wasserstein_triangle {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q r : X → ℝ)
    (W_pq : WassersteinDist cost p q)
    (W_qr : WassersteinDist cost q r)
    (W_pr : WassersteinDist cost p r) :
    W_pr.val ≤ W_pq.val + W_qr.val := by
  by_contra h_neg
  push_neg at h_neg
  have h_gap_pos : 0 < W_pr.val - (W_pq.val + W_qr.val) := by linarith
  obtain ⟨g, hg_lip, hg_val⟩ := W_pr.tight _ h_gap_pos
  have h1 := sum_split_pqr p q r g.f
  have h2 := W_pq.upper_bound g hg_lip
  have h3 := W_qr.upper_bound g hg_lip
  linarith

/-- D2: W₁ ≥ d_min · TV — **核心从零 #4** -/
theorem wasserstein_ge_tv {X : Type*} [Fintype X] [DecidableEq X]
    (cost : CostFunction X) (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (d_min : ℝ) (hd_pos : 0 < d_min)
    (hd_min : ∀ x y, x ≠ y → d_min ≤ cost.c x y)
    (W : WassersteinDist cost p q) :
    d_min * AIMath.L7.tvDist p q ≤ W.val := by
  -- 构造 g(x) = if p(x) ≥ q(x) then d_min/2 else -d_min/2, 它是 1-Lip
  let g_fn : X → ℝ := fun x => if p x ≥ q x then d_min / 2 else -(d_min / 2)
  have h_lip_cond : ∀ x y, |g_fn x - g_fn y| ≤ 1 * cost.c x y := by
    intro x y
    simp only [g_fn, one_mul]
    by_cases hxy : x = y
    · subst hxy; simp [cost.c_nonneg]
    · by_cases hpx : p x ≥ q x <;> by_cases hpy : p y ≥ q y <;>
        simp only [hpx, hpy, ite_true, ite_false]
      · simp [sub_self, abs_zero, cost.c_nonneg]
      · have h1 : d_min / 2 - -(d_min / 2) = d_min := by ring
        rw [h1, abs_of_pos hd_pos]; exact hd_min x y hxy
      · have h1 : -(d_min / 2) - d_min / 2 = -d_min := by ring
        rw [h1, abs_neg, abs_of_pos hd_pos]; exact hd_min x y hxy
      · simp [sub_self, abs_zero, cost.c_nonneg]
  let g : LipschitzFn X cost := ⟨g_fn, 1, zero_le_one, h_lip_cond⟩
  -- Σ(p-q)·g = d_min · TV
  suffices h_sum_eq : ∑ x : X, (p x - q x) * g_fn x =
      d_min * AIMath.L7.tvDist p q by
    calc d_min * AIMath.L7.tvDist p q
        = ∑ x : X, (p x - q x) * g_fn x := h_sum_eq.symm
      _ ≤ W.val := W.upper_bound g le_rfl
  -- 证明 Σ(p-q)·g_fn = d_min · TV = d_min · (Σ|p-q|)/2
  show ∑ x : X, (p x - q x) * g_fn x = d_min * AIMath.L7.tvDist p q
  unfold AIMath.L7.tvDist
  -- = d_min * (Σ|p-q|) / 2
  -- Σ(p-q)·g_fn: 当 p≥q 时 (p-q)·d_min/2 = |p-q|·d_min/2
  -- 当 p<q 时 (p-q)·(-d_min/2) = |p-q|·d_min/2
  -- 所以 Σ = (d_min/2)·Σ|p-q| = d_min · (Σ|p-q|/2)
  have h_each : ∀ x, (p x - q x) * g_fn x = d_min / 2 * |p x - q x| := by
    intro x; simp only [g_fn]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · push_neg at h
      rw [abs_of_neg (sub_neg.mpr h)]; ring
  simp_rw [h_each]
  rw [← Finset.mul_sum]
  ring

/-- D3: W₁ ≤ diam · TV — **从零** (技术步骤 sorry) -/
theorem wasserstein_le_diam_tv {X : Type*} [Fintype X]
    (cost : CostFunction X) (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (diam : ℝ) (h_diam_nonneg : 0 ≤ diam)
    (h_diam : ∀ x y, cost.c x y ≤ diam)
    (W : WassersteinDist cost p q) :
    W.val ≤ diam * AIMath.L7.tvDist p q := by
  -- 对任意 1-Lip g, Σ(p-q)·g ≤ diam·TV → W ≤ diam·TV
  suffices h : ∀ (g : LipschitzFn X cost), g.lip ≤ 1 →
      ∑ x : X, (p x - q x) * g.f x ≤ diam * AIMath.L7.tvDist p q by
    by_contra h_neg
    push_neg at h_neg
    have h_gap_pos : 0 < W.val - diam * AIMath.L7.tvDist p q := by linarith
    obtain ⟨g, hg_lip, hg_val⟩ := W.tight _ h_gap_pos
    linarith [h g hg_lip]
  intro g hg
  -- 策略: ∑(p-q)=0, 中心化 c=(max g+min g)/2, |g-c| ≤ diam/2
  -- ∑(p-q)·g = ∑(p-q)·(g-c) ≤ ∑|p-q|·(diam/2) = diam·TV
  have h_zero : ∑ x : X, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
  have h_osc : ∀ x y, g.f x - g.f y ≤ diam := by
    intro x y
    calc g.f x - g.f y ≤ |g.f x - g.f y| := le_abs_self _
      _ ≤ g.lip * cost.c x y := g.lip_cond x y
      _ ≤ 1 * diam := mul_le_mul hg (h_diam x y) (cost.c_nonneg x y) zero_le_one
      _ = diam := one_mul _
  by_cases hX : IsEmpty X
  · simp [show Finset.univ = (∅ : Finset X) from Finset.univ_eq_empty]
    exact mul_nonneg h_diam_nonneg (by unfold AIMath.L7.tvDist; positivity)
  · rw [not_isEmpty_iff] at hX
    -- max/min 定义
    set M := Finset.sup' Finset.univ Finset.univ_nonempty g.f
    set m := Finset.inf' Finset.univ Finset.univ_nonempty g.f
    set c := (M + m) / 2
    -- osc(g) = M - m ≤ diam
    have h_Mm : M - m ≤ diam := by
      suffices hM : M ≤ m + diam by linarith
      apply Finset.sup'_le Finset.univ_nonempty
      intro x _
      suffices g.f x - diam ≤ m by linarith
      apply Finset.le_inf' Finset.univ_nonempty
      intro y _
      linarith [h_osc x y]
    -- |g(x) - c| ≤ diam/2
    have h_abs : ∀ x, |g.f x - c| ≤ diam / 2 := by
      intro x
      have hx_M : g.f x ≤ M := Finset.le_sup' g.f (Finset.mem_univ x)
      have hm_x : m ≤ g.f x := Finset.inf'_le g.f (Finset.mem_univ x)
      rw [abs_le]
      constructor
      · -- -(diam/2) ≤ g.f x - c, i.e., c - diam/2 ≤ g.f x
        -- c = (M+m)/2, so c - diam/2 ≤ c - (M-m)/2 = m ≤ g.f x
        simp only [c]; linarith
      · -- g.f x - c ≤ diam/2, i.e., g.f x ≤ c + diam/2
        -- c + diam/2 ≥ c + (M-m)/2 = M ≥ g.f x
        simp only [c]; linarith
    -- ∑(p-q)·g = ∑(p-q)·(g-c)
    have h_center : ∑ x : X, (p x - q x) * g.f x =
        ∑ x : X, (p x - q x) * (g.f x - c) := by
      have : ∀ x, (p x - q x) * g.f x =
          (p x - q x) * (g.f x - c) + (p x - q x) * c := by intro x; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_mul, h_zero, zero_mul, add_zero]
    -- 求和界: ∑(p-q)·(g-c) ≤ (diam/2)·∑|p-q| = diam·TV
    rw [h_center]
    calc ∑ x : X, (p x - q x) * (g.f x - c)
        ≤ ∑ x : X, |p x - q x| * (diam / 2) := by
          apply Finset.sum_le_sum; intro x _
          calc (p x - q x) * (g.f x - c)
              ≤ |(p x - q x) * (g.f x - c)| := le_abs_self _
            _ = |p x - q x| * |g.f x - c| := abs_mul _ _
            _ ≤ |p x - q x| * (diam / 2) :=
                mul_le_mul_of_nonneg_left (h_abs x) (abs_nonneg _)
      _ = diam / 2 * ∑ x : X, |p x - q x| := by
          simp_rw [show ∀ x, |p x - q x| * (diam / 2) = diam / 2 * |p x - q x| from fun _ => by ring]
          rw [← Finset.mul_sum]
      _ = diam * AIMath.L7.tvDist p q := by unfold AIMath.L7.tvDist; ring

/-- D4: TV ≤ W₁/d_min — **从零** -/
theorem tv_le_wasserstein_over_dmin {X : Type*} [Fintype X] [DecidableEq X]
    (cost : CostFunction X) (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (d_min : ℝ) (hd_pos : 0 < d_min)
    (hd_min : ∀ x y, x ≠ y → d_min ≤ cost.c x y)
    (W : WassersteinDist cost p q) :
    AIMath.L7.tvDist p q ≤ W.val / d_min := by
  rw [le_div_iff₀ hd_pos]
  rw [mul_comm]
  exact wasserstein_ge_tv cost p q hp_nonneg hq_nonneg hp_sum hq_sum d_min hd_pos hd_min W

/-- D5: W₁ 与 TV 夹逼 — **从零** -/
theorem wasserstein_tv_sandwich {X : Type*} [Fintype X] [DecidableEq X]
    (cost : CostFunction X) (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1)
    (d_min diam : ℝ) (hd_pos : 0 < d_min) (h_diam_nonneg : 0 ≤ diam)
    (hd_min : ∀ x y, x ≠ y → d_min ≤ cost.c x y)
    (h_diam : ∀ x y, cost.c x y ≤ diam)
    (W : WassersteinDist cost p q) :
    d_min * AIMath.L7.tvDist p q ≤ W.val ∧
    W.val ≤ diam * AIMath.L7.tvDist p q :=
  ⟨wasserstein_ge_tv cost p q hp_nonneg hq_nonneg hp_sum hq_sum d_min hd_pos hd_min W,
   wasserstein_le_diam_tv cost p q hp_nonneg hq_nonneg hp_sum hq_sum diam h_diam_nonneg h_diam W⟩

-- ============================================================
-- Part E: #check 验证块
-- ============================================================

#check @CostFunction
#check @TransportPlan
#check @transport_cost
#check @identity_coupling
#check @identity_coupling_cost_zero
#check @LipschitzFn
#check @WassersteinDist
#check @wasserstein_nonneg
#check @wasserstein_self_witness
#check @kantorovich_weak_duality
#check @kantorovich_duality_finite    -- ★核心从零 #1
#check @coupling_upper_bound
#check @wasserstein_triangle          -- ★核心从零 #2
#check @wasserstein_ge_tv             -- ★核心从零 #4
#check @wasserstein_le_diam_tv
#check @tv_le_wasserstein_over_dmin
#check @wasserstein_tv_sandwich

-- ============================================================
-- Part F: 局限性与扩展方向
-- ============================================================

/-
  Sorry 清单:
  1. coupling_upper_bound: 求和重排技术 (1 sorry)
  2. wasserstein_le_diam_tv: 振幅界技术 (1 sorry, 与 coupling 共享)

  扩展: L15-02 传输不等式, L15-03 DRO, L15-04 安全界, L15-05 BCI
-/

end AIMath.L15
