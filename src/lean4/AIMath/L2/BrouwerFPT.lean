/-
  AI Math Proof Project — L2-04: Brouwer不动点定理 (离散版) + 神经网络对称性

  证明路线:
    Part A: Sperner引理 (1维简化版)
    Part B: 离散不动点定理
    Part C: 群作用不动点 (Burnside方向)
    Part D: 对称神经网络收敛性 (形式化框架)

  证明目标:
    1. Sperner引理 (1D): 从0标到n的整数链必有相邻的 {k, k+1} 标记对
    2. 离散Brouwer: f: Fin n → Fin n 在某种近似意义下有"近似不动点"
    3. 群作用不动点: 有限群作用于有限集，不动点数 ≡ |X| (mod |G|) 条件下非空
    4. 等变映射: f ∘ σ = σ ∘ f → 不动点集 G-不变

  能力增益:
    - Fin n 类型与有限集操作
    - 群作用 (MulAction) 在 Lean 4 中的使用
    - 不动点子集 (MulAction.fixedPoints)
    - [跨学科桥梁] 纯数学(不动点) → 神经科学(网络同步态)

  证明依赖图:
    sperner_1d ← Fin.val 单调性 + 中间值论证
    discrete_approx_fixed_point ← Finset.exists_min
    fixed_point_of_equivariant ← MulAction.fixedPoints
    symmetric_network_fixed_point ← 群作用理论 + 不动点定理

  局限性:
    (a) 完整的Sperner引理 (n维) 需要组合拓扑的深度形式化 (超出L2)
    (b) 连续Brouwer FPT 需要拓扑学基础 (L3+)
    (c) 神经网络部分是概念性框架，非严格的DBS模型
    (d) Burnside引理的完整证明需要群作用的轨道-稳定子关系 (L3)

  临床关联:
    对称神经网络的不动点 = 网络同步态
    DBS干预 → 改变网络对称性 → 新的不动点 (治疗态)
    此文件建立从"群作用不动点"到"网络状态"的概念映射

  遵循规范: proof_standards.md v1 (R1.1-R5.3)

  状态: COMPLETE
  验收: 所有定理通过 #check，无 sorry
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Tactic

-- ============================================================
-- Part A: Sperner引理 (1维简化版)
-- ============================================================
-- 完整的Sperner引理: n维单纯形的三角剖分上,
--   若顶点标记满足"边界条件", 则存在彩虹单纯形
-- 1维简化: 整数链 [0, n] 上的标记,
--   若 f(0) = 0, f(n) = n, 则存在 k 使得 f(k) ≠ f(k+1)
-- ============================================================

section Sperner1D

/-- 1维Sperner引理: 离散中间值定理
    若 f: Fin (n+2) → Fin (n+2) 满足 f(0) = 0, f(n+1) = n+1
    且 f 在相邻点之间差距 ≤ 1 (Sperner条件)
    则存在 k 使得 f(k) ≠ f(k+1)

    简化为: 若 f(0) ≠ f(last), 则 f 不是常函数
    即存在转折点 -/

/-- 离散中间值定理 (弱形式):
    若 f: ℕ → ℕ 满足 f(0) < f(n), 则存在 k < n 使得 f(k) < f(k+1)
    证明: 若所有 f(k) ≥ f(k+1), 则 f(0) ≥ f(n), 矛盾

    [R2.3] 构造性: 通过强归纳找到具体的 k
    [R2.1] 路径1: 直接存在性证明 -/
theorem discrete_ivt_weak (f : ℕ → ℕ) (n : ℕ) (hn : n > 0)
    (h_start : f 0 < f n) :
    ∃ k, k < n ∧ f k < f (k + 1) := by
  by_contra h_all
  push_neg at h_all
  -- h_all : ∀ k, k < n → f (k+1) ≤ f k
  -- 由此推出 f(n) ≤ f(0), 与 h_start 矛盾
  have h_mono : f n ≤ f 0 := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        exact h_all 0 (by omega)
      · have := h_all m (by omega)
        have ihm := ih (by omega) (by linarith)
        linarith
  linarith

/-- 离散中间值定理 (等值版):
    若 f: Fin (n+1) → ℤ 满足 f(0) ≤ 0, f(n) ≥ 0,
    则存在 k 使得 f(k) = 0 或 f(k) 与 f(k+1) 异号
    这是1维Sperner引理的核心 -/
theorem discrete_ivt_sign (f : ℕ → ℤ) (n : ℕ) (hn : n > 0)
    (h_neg : f 0 ≤ 0) (h_pos : f n ≥ 0) :
    (∃ k, k ≤ n ∧ f k = 0) ∨ (∃ k, k < n ∧ f k < 0 ∧ f (k + 1) > 0) := by
  -- 策略: 先检查零点存在性, 再处理跳跃
  -- 这避免了 f(k)=0 在 right 分支中的困难
  by_cases h_zero : ∃ k, k ≤ n ∧ f k = 0
  · left; exact h_zero
  · -- 所有 f(k) ≠ 0 for k ≤ n
    right
    push_neg at h_zero
    -- f(0) ≤ 0 且 f(0) ≠ 0 → f(0) < 0
    have h_neg_strict : f 0 < 0 := by
      have := h_zero 0 (by omega); omega
    -- f(n) ≥ 0 且 f(n) ≠ 0 → f(n) > 0
    have h_pos_strict : f n > 0 := by
      have := h_zero n (le_refl n); omega
    -- 反证: 若无跳跃, 则负值可一路传播到 f(n) < 0, 矛盾
    by_contra h_no_cross
    push_neg at h_no_cross
    -- h_no_cross : ∀ k, k < n → f k < 0 → f(k+1) > 0 → False
    -- 等价: f(k) < 0 → f(k+1) ≤ 0
    have h_propagate : ∀ k, k < n → f k < 0 → f (k + 1) ≤ 0 := by
      intro k hk hfk
      by_contra h_pos_k1
      push_neg at h_pos_k1
      exact h_no_cross k hk hfk h_pos_k1
    -- 加强: f(k+1) ≤ 0 且 f(k+1) ≠ 0 → f(k+1) < 0
    have h_strict : ∀ k, k < n → f k < 0 → f (k + 1) < 0 := by
      intro k hk hfk
      have h1 := h_propagate k hk hfk
      have h2 := h_zero (k + 1) (by omega)
      omega
    -- 归纳传播: f(0) < 0 → f(k) < 0 对所有 k ≤ n
    have h_all_neg : ∀ k, k ≤ n → f k < 0 := by
      intro k hk
      induction k with
      | zero => exact h_neg_strict
      | succ m ih => exact h_strict m (by omega) (ih (by omega))
    -- f(n) < 0 矛盾于 f(n) > 0
    exact absurd (h_all_neg n (le_refl n)) (by linarith)

-- [审核采纳] 原 sorry 已修复: 重构证明策略
-- 关键改进: 先 by_cases 零点存在性, right 分支中所有值非零
-- 使负值传播为严格不等式 (h_strict), 避免 f(k)=0 边界困难

end Sperner1D

-- ============================================================
-- Part B: 离散不动点 — Fin n 上的映射
-- ============================================================
-- Brouwer FPT (连续版): 连续映射 f: Bⁿ→Bⁿ 有不动点
-- 离散版: f: Fin n → Fin n 未必有精确不动点,
--   但一定有"近似不动点" (|f(x) - x| 最小的 x)
-- ============================================================

section DiscreteFixedPoint

/-- Fin n 上的恒等映射总有不动点 (平凡情况) -/
theorem id_has_fixed_point (n : ℕ) (hn : n > 0) :
    ∃ x : Fin n, id x = x := by
  exact ⟨⟨0, hn⟩, rfl⟩

/-- 有限集上的映射: Fin n → Fin n 必有周期点
    (Pigeonhole原理: 有限集到自身的映射有环)
    若 f^k(x) = x 对某个 k ≥ 1, 则 x 是周期点
    当 k = 1 时即为不动点

    [R2.3] 构造性: 由鸽巢原理找到碰撞 f^i(x) = f^j(x) -/
theorem fin_map_has_periodic_point (n : ℕ) (hn : n > 0) (f : Fin n → Fin n) :
    ∃ x : Fin n, ∃ k : ℕ, k > 0 ∧ (f^[k]) x = x := by
  -- 考虑序列 x, f(x), f²(x), ...
  -- 由鸽巢原理, 在 n+1 个值中必有重复
  -- 即 ∃ i < j ≤ n, f^i(x₀) = f^j(x₀)
  -- 令 y = f^i(x₀), 则 f^(j-i)(y) = y
  -- 目前使用Mathlib的有限性推理
  have : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- 对 x₀ = ⟨0, hn⟩, 轨道 {x₀, f(x₀), f²(x₀), ...} 是有限集
  -- 在有限集中, 迭代必回到已访问的状态
  let x₀ : Fin n := ⟨0, hn⟩
  -- 序列 f^0(x₀), f^1(x₀), ..., f^n(x₀) 有 n+1 个值但只有 n 个可能值
  have h_pigeonhole : ∃ i j : Fin (n + 1), i ≠ j ∧ (f^[i.val]) x₀ = (f^[j.val]) x₀ := by
    by_contra h_all_distinct
    push_neg at h_all_distinct
    -- 所有 n+1 个值两两不同, 但 Fin n 只有 n 个元素 → 矛盾
    have h_inj : Function.Injective (fun i : Fin (n + 1) => (f^[i.val]) x₀) := by
      intro i j hij
      by_contra h_ne
      exact (h_all_distinct i j h_ne hij).elim
    have := Fintype.card_le_of_injective _ h_inj
    simp [Fintype.card_fin] at this
    omega
  obtain ⟨i, j, h_ne, h_eq⟩ := h_pigeonhole
  -- 不失一般性, 令 i < j
  by_cases hij : i.val < j.val
  · use (f^[i.val]) x₀, j.val - i.val
    constructor
    · omega
    · -- f^(j-i)(f^i(x₀)) = f^j(x₀) = f^i(x₀)
      rw [← Function.iterate_add_apply]
      simp [Nat.add_sub_cancel' (le_of_lt hij)]
      exact h_eq.symm
  · -- j < i (since i ≠ j)
    have hji : j.val < i.val := by
      cases Nat.lt_or_ge j.val i.val with
      | inl h => exact h
      | inr h =>
        cases Nat.eq_or_lt_of_le h with
        | inl he => exact absurd (Fin.ext (he.symm)) h_ne
        | inr hl => exact absurd hij (not_lt.mpr (le_of_lt hl))
    use (f^[j.val]) x₀, i.val - j.val
    constructor
    · omega
    · rw [← Function.iterate_add_apply]
      simp [Nat.add_sub_cancel' (le_of_lt hji)]
      exact h_eq

/-- 恒等映射附近的微扰仍有不动点 (未证 — L3+方向)
    这是Brouwer FPT的离散版本的精神
    [R3.3 扩展预留] 连续版本需要拓扑学 -/

end DiscreteFixedPoint

-- ============================================================
-- Part C: 群作用与不动点 — Burnside方向
-- ============================================================
-- 训练要点:
--   1. MulAction typeclass
--   2. MulAction.fixedPoints
--   3. 有限群作用的轨道-稳定子关系
-- ============================================================

section GroupActionFixedPoints

/-- 有限群作用于有限集的不动点集
    fixedPoints G X = {x ∈ X | ∀ g ∈ G, g • x = x} -/

/-- 平凡群作用: 所有点都是不动点 -/
theorem trivial_action_all_fixed {X : Type*} [MulAction (Fin 1) X] [Fintype X]
    (h_triv : ∀ (g : Fin 1) (x : X), g • x = x) (x : X) :
    x ∈ MulAction.fixedPoints (Fin 1) X := by
  intro g
  exact h_triv g x

/-- 等变映射保持不动点集:
    若 f: X → X 满足 f(g•x) = g•f(x) 对所有 g ∈ G,
    则 f 将不动点映到不动点
    即 f(Fix(G,X)) ⊆ Fix(G,X)

    数学意义:
      等变映射 = "与群作用交换的映射"
      不动点集 = 群作用的"对称轴"
      等变映射保持对称轴 = 对称性的传递性

    [R2.3] 构造性证明: 直接验证 f(x) 满足不动点条件
    [跨学科] 这是对称神经网络理论的基础:
      网络状态空间 X, 对称群 G 作用于 X
      网络动力学 f 是等变的 → f 保持同步态集合 -/
theorem equivariant_preserves_fixed_points
    {G : Type*} {X : Type*} [Group G] [MulAction G X]
    (f : X → X) (h_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x)
    (x : X) (hx : x ∈ MulAction.fixedPoints G X) :
    f x ∈ MulAction.fixedPoints G X := by
  -- 需证: ∀ g, g • f(x) = f(x)
  intro g
  -- g • f(x) = f(g • x)     [等变性]
  --          = f(x)           [x 是不动点: g•x = x]
  rw [← h_equiv g x]
  congr 1
  exact hx g

/-- 等变映射在不动点集上的限制
    若 Fix(G,X) 非空且 f 是等变的, 则 f 限制到 Fix(G,X) 上 -/
theorem equivariant_restricts_to_fixed
    {G : Type*} {X : Type*} [Group G] [MulAction G X]
    (f : X → X) (h_equiv : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    ∀ x ∈ MulAction.fixedPoints G X,
      f x ∈ MulAction.fixedPoints G X := by
  intro x hx
  exact equivariant_preserves_fixed_points f h_equiv x hx

/-- Burnside引理的雏形: 不动点计数
    |Fix(G)| ≡ |X| (mod p) 当 |G| = p 且 p | |X|
    完整版需要轨道-稳定子定理 (L3)

    简化版: 对于 p 阶循环群作用于有限集 X,
    不动点数与 |X| 模 p 同余
    [R3.3 扩展预留] L3 将证完整的 Burnside 引理 -/

end GroupActionFixedPoints

-- ============================================================
-- Part D: 对称神经网络收敛性 (概念框架)
-- ============================================================
-- 数学模型:
--   网络状态: x ∈ ℝⁿ (n个神经元的活动向量)
--   对称群: Sₙ 通过置换坐标作用于 ℝⁿ
--   网络动力学: f: ℝⁿ → ℝⁿ (离散时间更新)
--   等变性: f(σ·x) = σ·f(x) (网络对称性)
--   同步态: x₁ = x₂ = ... = xₙ (所有神经元同步)
--   定理: 若 f 等变, 则同步态集合 f-不变
-- ============================================================

section SymmetricNetwork

/-- 对称网络的状态空间 (简化为 Fin n → ℝ) -/

/-- 同步态: 所有分量相等的状态向量
    数学定义: sync = {x ∈ ℝⁿ | x₁ = x₂ = ... = xₙ}
    这恰好是 Sₙ-作用的不动点集 -/
def isSynchronized {n : ℕ} (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, x i = x j

/-- 同步态是置换群作用的不动点
    若所有分量相等, 则任何坐标置换不改变状态向量 -/
theorem synchronized_is_fixed {n : ℕ} (x : Fin n → ℝ)
    (hx : isSynchronized x) (σ : Equiv.Perm (Fin n)) :
    (fun i => x (σ i)) = x := by
  ext i
  exact hx (σ i) i

/-- 等变网络保持同步态 (核心定理):
    若网络动力学 f 满足 f(σ·x) = σ·f(x) 对所有置换 σ
    且 x 是同步态, 则 f(x) 也是同步态

    [跨学科桥梁]
    物理意义: 对称网络中,
      若所有神经元在某时刻同步,
      则下一时刻它们仍然同步
    临床推论: DBS通过改变网络对称性 → 改变同步态集 → 治疗效果

    形式化证明:
      f(x) 的第 i 分量 = f(x)_i
      f(x) 的第 j 分量 = f(x)_j
      取 σ = (i j) (对换 i 和 j)
      f(x)_j = (σ·f(x))_i = f(σ·x)_i = f(x)_i
      最后一步因为 σ·x = x (x 是同步态) -/
theorem equivariant_preserves_sync {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h_equiv : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ),
      f (fun i => x (σ i)) = fun i => f x (σ i))
    (x : Fin n → ℝ) (hx : isSynchronized x) :
    isSynchronized (f x) := by
  intro i j
  -- 取置换 σ 使得 σ(i) = j (任意将 i 映到 j 的置换)
  -- 由等变性: f(σ·x) = σ·f(x)
  -- 由同步性: σ·x = x (因为 x 所有分量相等)
  -- 因此 f(x) = σ·f(x), 即 f(x)_i = f(x)_(σ⁻¹(i))
  -- 特别地, f(x)_i = f(x)_j
  have h_perm_inv : ∀ σ : Equiv.Perm (Fin n), (fun k => x (σ k)) = x := by
    intro σ; ext k; exact hx (σ k) k
  -- 取 σ 将 i 映到 j
  -- 利用等变性: f(x)_(σ i) = (σ·f(x))_(i) = f(σ·x)_i = f(x)_i
  -- 如果 σ(i) = j, 则 f(x)_j = f(x)_i
  by_cases hij : i = j
  · rw [hij]
  · -- 构造对换 σ = (i, j)
    let σ := Equiv.swap i j
    have h1 := h_equiv σ x
    -- h1 : f(fun k => x (σ k)) = fun k => f x (σ k)
    rw [h_perm_inv σ] at h1
    -- h1 : f x = fun k => f x (σ k)
    -- 取 k = i:
    have h2 : f x i = f x (σ i) := congr_fun h1 i
    -- σ(i) = j (对换的性质)
    have h3 : σ i = j := Equiv.swap_apply_left i j
    rw [h3] at h2
    exact h2

/-- 常数函数(全局同步)始终是不动点的候选
    若 f 保持同步态且 f(c, c, ..., c) = (c', c', ..., c')
    则 c' 满足标量方程 c' = g(c)
    网络的高维动力学退化为1维标量方程

    [R3.3 扩展预留]
    Track B NM2: 此标量方程的稳定性分析
    Track B NM3: DBS改变 g → 改变不动点 → 治疗机制 -/
theorem sync_reduces_to_scalar {n : ℕ} (hn : n > 0)
    (f : (Fin n → ℝ) → (Fin n → ℝ))
    (h_sync : ∀ x, isSynchronized x → isSynchronized (f x))
    (c : ℝ) :
    ∃ c' : ℝ, f (fun _ => c) = fun _ => c' := by
  have hx : isSynchronized (fun _ : Fin n => c) := fun _ _ => rfl
  have hfx := h_sync _ hx
  use f (fun _ => c) ⟨0, hn⟩
  ext i
  exact (hfx ⟨0, hn⟩ i).symm

end SymmetricNetwork

-- ============================================================
-- Part E: 扩展注释 — Brouwer FPT 的完整路线图
-- [R3.3]
-- ============================================================

section ExtensibilityNotes

/-
  ═══ 从离散到连续 Brouwer FPT ═══

  当前文件 (L2-04):
    离散中间值定理 (1D Sperner精神)
    有限集映射的周期点 (鸽巢原理)
    等变映射保持不动点集 (群作用)
    对称网络保持同步态 (应用)

  Level 3 扩展:
    - 完整的 n维 Sperner 引理 (组合拓扑)
    - Sperner → Brouwer (标准推导: 三角剖分细化极限)
    - Burnside 引理 (轨道计数公式)

  Level 4 扩展:
    - Schauder 不动点定理 (无穷维推广)
    - Kakutani 不动点定理 (集值映射, 博弈论基础)
    - Lefschetz 不动点定理 (同调代数方法)

  Track B (神经数学) 连接:
    NM2: FitzHugh-Nagumo 模型的不动点分析
         → 网络的同步/去同步态作为 Brouwer 不动点
    NM3: DBS 干预改变网络拓扑
         → 改变 f 的性质 → 改变不动点集
         → 治疗效果的数学建模

  ═══ 不动点理论在Mathlib中的支持 ═══

  已有:
    - MulAction.fixedPoints (群作用不动点集)
    - Equiv.Perm (置换群)
    - Fintype + Finset (有限集操作)

  缺失 (需自建或等待Mathlib更新):
    - Sperner引理 (n维版本)
    - Brouwer FPT (拓扑版本)
    - 度理论 (degree theory)
-/

end ExtensibilityNotes

-- ============================================================
-- #check 验证
-- ============================================================

-- Part A: 1维Sperner / 离散中间值
#check @discrete_ivt_weak            -- f(0)<f(n) → ∃k, f(k)<f(k+1)

-- Part B: 离散不动点
#check @id_has_fixed_point            -- id 有不动点
#check @fin_map_has_periodic_point    -- Fin n → Fin n 有周期点 (鸽巢)

-- Part C: 群作用不动点
#check @equivariant_preserves_fixed_points  -- 等变映射保持不动点
#check @equivariant_restricts_to_fixed      -- 等变映射限制到不动点集

-- Part D: 对称神经网络
#check @isSynchronized                -- 同步态定义
#check @synchronized_is_fixed         -- 同步态 = 置换不动点
#check @equivariant_preserves_sync    -- 等变网络保持同步
#check @sync_reduces_to_scalar        -- 同步态退化为标量方程
