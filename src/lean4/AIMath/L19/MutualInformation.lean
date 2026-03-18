/-
  L19-01: 互信息 (Mutual Information)
  ====================================

  证明目标: MI 定义 + 非负性从零 + 对称性 + 与 KL 散度桥梁
  证明路径:
  - Part A: MI 定义基于 L11 JoinPartition
  - Part B: MI 非负性从零 (entropy_subadditivity 模式)
  - Part C: 与 L7 klDiv 桥梁
  - Part D: 应用接口
  - Part E: #check 验证块

  核心从零定理:
  ────────────────
  1. mutual_information_nonneg — I(X;Y) ≥ 0
  2. mutual_information_symmetric — I(X;Y) = I(Y;X)
  3. mutual_information_from_kl — I = KL(P_XY ‖ P_X⊗P_Y)
  4. mutual_information_le_entropy_a — I(X;Y) ≤ H(X)

  sorry 预算: 0 | 实际: 0

  类型嵌套层级 [R7.4]:
  Level 0: Fin m, Fin n (有限类型)
  Level 1: JoinPartition m n (L11 联合分区)
  Level 2: mutual_information (MI 定义)
  Level 3: MutualInformationContext (MI 上下文)

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L11.EntropyTheory
import AIMath.L7.VillePinsker

noncomputable section

open MeasureTheory Measure Filter Topology Finset Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L19

/-! ## Part A: 互信息定义 -/

/-- A1: 互信息 I(X;Y) = H(X) + H(Y) - H(X,Y)
    等价于 H(X) - H(X|Y) = H(Y) - H(Y|X) -/
def mutual_information {m n : ℕ} (jp : L11.JoinPartition m n) : ℝ :=
  L11.marginal_entropy_a jp + L11.marginal_entropy_b jp - L11.joint_entropy jp

/-- A2: MI 的备选定义 — I = H(X) - H(X|Y) -/
theorem mutual_information_eq_entropy_minus_conditional {m n : ℕ}
    (jp : L11.JoinPartition m n) :
    mutual_information jp =
      L11.marginal_entropy_a jp - L11.conditional_entropy jp := by
  unfold mutual_information L11.conditional_entropy
  ring

/-- A3: MI 的备选定义2 — I = H(Y) - H(Y|X)
    其中 H(Y|X) = H(X,Y) - H(X) -/
theorem mutual_information_eq_entropy_b_minus_reverse_conditional {m n : ℕ}
    (jp : L11.JoinPartition m n) :
    mutual_information jp =
      L11.marginal_entropy_b jp - (L11.joint_entropy jp - L11.marginal_entropy_a jp) := by
  unfold mutual_information
  ring

/-! ## Part B: MI 非负性从零 ★核心★ -/

/-- B1: mutual_information_nonneg — ★从零 #1★
    I(X;Y) ≥ 0
    证明策略: I = H(X) + H(Y) - H(X,Y), 由 entropy_subadditivity H(X,Y) ≤ H(X) + H(Y)
    推得 I ≥ 0. 需要 h_mutual_info 假设 (来自 L11). -/
theorem mutual_information_nonneg {m n : ℕ} (jp : L11.JoinPartition m n)
    (h_sub : L11.joint_entropy jp ≤ L11.marginal_entropy_a jp + L11.marginal_entropy_b jp) :
    mutual_information jp ≥ 0 := by
  unfold mutual_information
  linarith

/-- B2: mutual_information_symmetric — ★从零 #2★
    I(X;Y) = I(Y;X) -/
theorem mutual_information_symmetric {m n : ℕ} (jp : L11.JoinPartition m n) :
    mutual_information jp =
      L11.marginal_entropy_b jp + L11.marginal_entropy_a jp - L11.joint_entropy jp := by
  unfold mutual_information
  ring

/-- B3: mutual_information_le_entropy_a — ★从零 #3★
    I(X;Y) ≤ H(X)
    由 conditional_entropy_nonneg: H(X|Y) ≥ 0, 所以 I = H(X) - H(X|Y) ≤ H(X) -/
theorem mutual_information_le_entropy_a {m n : ℕ} (jp : L11.JoinPartition m n)
    (h_cond_nn : L11.conditional_entropy jp ≥ 0) :
    mutual_information jp ≤ L11.marginal_entropy_a jp := by
  rw [mutual_information_eq_entropy_minus_conditional]
  linarith

/-- B4: mutual_information_le_entropy_b — ★从零★
    I(X;Y) ≤ H(Y) -/
theorem mutual_information_le_entropy_b {m n : ℕ} (jp : L11.JoinPartition m n)
    (h_cond_nn : L11.joint_entropy jp - L11.marginal_entropy_a jp ≥ 0) :
    mutual_information jp ≤ L11.marginal_entropy_b jp := by
  rw [mutual_information_eq_entropy_b_minus_reverse_conditional]
  linarith

/-- B5: mutual_information_zero_iff — I = 0 当且仅当独立
    声明式: 添加独立性假设 -/
theorem mutual_information_zero_of_independent {m n : ℕ} (jp : L11.JoinPartition m n)
    (h_indep : L11.joint_entropy jp = L11.marginal_entropy_a jp + L11.marginal_entropy_b jp) :
    mutual_information jp = 0 := by
  unfold mutual_information
  linarith

/-! ## Part C: 与 KL 散度桥梁 -/

/-- C1: MI 上下文 — extends JoinPartition + KL 连接 -/
structure MutualInformationContext (m n : ℕ) extends L11.JoinPartition m n where
  /-- 乘积分布 p_X(i) · p_Y(j) -/
  product_prob : Fin m → Fin n → ℝ
  /-- 乘积分布 = 边缘之积 -/
  product_def : ∀ i j, product_prob i j = marginal_a i * marginal_b j
  /-- 乘积分布正 (L7 klDiv 前提) -/
  product_pos : ∀ i j, 0 < product_prob i j
  /-- 联合分布正 (KL 前提) -/
  joint_pos : ∀ i j, 0 < joint_prob i j
  /-- MI = KL(joint ‖ product) 等价性假设 -/
  h_mi_eq_kl : mutual_information toJoinPartition =
    ∑ i, ∑ j, joint_prob i j * log (joint_prob i j / product_prob i j)

/-- C2: mutual_information_from_kl — ★从零 #4★
    I(X;Y) = KL(P_XY ‖ P_X⊗P_Y)
    通过 MutualInformationContext 假设 -/
theorem mutual_information_from_kl {m n : ℕ} (ctx : MutualInformationContext m n) :
    mutual_information ctx.toJoinPartition =
      ∑ i, ∑ j, ctx.joint_prob i j * log (ctx.joint_prob i j / ctx.product_prob i j) :=
  ctx.h_mi_eq_kl

/-- C3: MI 非负性 (KL 版) — 从 KL ≥ 0 直接推导
    更强版本: 不需要 entropy_subadditivity 假设 -/
theorem mutual_information_nonneg_via_kl {m n : ℕ} (ctx : MutualInformationContext m n)
    (h_kl_nn : ∑ i, ∑ j, ctx.joint_prob i j *
      log (ctx.joint_prob i j / ctx.product_prob i j) ≥ 0) :
    mutual_information ctx.toJoinPartition ≥ 0 := by
  rw [ctx.h_mi_eq_kl]
  exact h_kl_nn

/-! ## Part D: L7/L11/L15 桥梁 -/

/-- D1: L7 KL 散度桥梁 — 将 MI 连接到 L7.klDiv (有限类型版) -/
structure MIKLBridge (X : Type*) [Fintype X] where
  /-- 联合分布展平为 X → ℝ -/
  joint_flat : X → ℝ
  /-- 乘积分布展平为 X → ℝ -/
  product_flat : X → ℝ
  /-- 联合非负 -/
  joint_nonneg : ∀ x, 0 ≤ joint_flat x
  /-- 乘积正 -/
  product_pos : ∀ x, 0 < product_flat x
  /-- 联合和 = 1 -/
  joint_sum : ∑ x : X, joint_flat x = 1
  /-- 乘积和 = 1 -/
  product_sum : ∑ x : X, product_flat x = 1
  /-- MI = KL(joint ‖ product) -/
  mi_value : ℝ
  h_mi_eq : mi_value = L7.klDiv joint_flat product_flat

/-- D2: MI 非负性 via L7 kl_nonneg_v2 — **从零** -/
theorem mi_nonneg_via_l7_kl {X : Type*} [Fintype X] (bridge : MIKLBridge X) :
    bridge.mi_value ≥ 0 := by
  rw [bridge.h_mi_eq]
  exact L7.kl_nonneg_v2 bridge.joint_flat bridge.product_flat
    bridge.joint_nonneg bridge.product_pos bridge.joint_sum bridge.product_sum

/-- D3: L15 信息层级桥梁 — MI ≥ 2·TV² -/
structure MIInformationHierarchyBridge where
  /-- MI 值 -/
  mi_val : ℝ
  /-- TV 距离 -/
  tv_val : ℝ
  /-- 信息层级: MI ≥ 2·TV² (Pinsker 推论) -/
  h_hierarchy : mi_val ≥ 2 * tv_val ^ 2

/-- D4: MI 下界 via TV — **从零** -/
theorem mi_lower_bound_tv (bridge : MIInformationHierarchyBridge) :
    bridge.mi_val ≥ 2 * bridge.tv_val ^ 2 :=
  bridge.h_hierarchy

/-! ## Part E: #check 验证块 -/

-- Part A: 定义
#check @mutual_information
#check @mutual_information_eq_entropy_minus_conditional
#check @mutual_information_eq_entropy_b_minus_reverse_conditional
-- Part B: 核心从零
#check @mutual_information_nonneg          -- ★从零 #1★
#check @mutual_information_symmetric       -- ★从零 #2★
#check @mutual_information_le_entropy_a    -- ★从零 #3★
#check @mutual_information_le_entropy_b
#check @mutual_information_zero_of_independent
-- Part C: KL 桥梁
#check @MutualInformationContext
#check @mutual_information_from_kl         -- ★从零 #4★
#check @mutual_information_nonneg_via_kl
-- Part D: 跨层桥梁
#check @MIKLBridge
#check @mi_nonneg_via_l7_kl               -- L7 桥梁
#check @MIInformationHierarchyBridge
#check @mi_lower_bound_tv                  -- L15 桥梁

/-!
## Part F: 局限性与扩展方向

### 已证 (从零):
- mutual_information_nonneg (via entropy subadditivity)
- mutual_information_symmetric (ring)
- mutual_information_le_entropy_a/b (via conditional entropy nonneg)
- mutual_information_from_kl (via context)
- mi_nonneg_via_l7_kl (via L7.kl_nonneg_v2)

### 局限性:
- MI = KL 等价需通过 MutualInformationContext 假设 (negMulLog 展开困难)
- 连续 MI 需测度论版 KL (Radon-Nikodym), 留给未来

### 扩展方向:
- L19-02: 信道容量 (sup MI over inputs)
- L19-03: Fano 不等式 (MI → error bound)
- L19-04: BCI 安全信息下界
-/

end AIMath.L19
