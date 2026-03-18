/-
  AI Math Proof Project — L3-01: FTA 分步训练文件

  本文件基于已验证的 FTA.lean，将证明拆解为 6 个 Training Unit (TU)。
  训练者先读"思考题"独立尝试，再对照 FTA.lean 检验方案。

  参考文件: AIMath/L3/FTA.lean (已验证, 只读参考, 655 行, 0 sorry)

  训练路线图:
    TU-1 (Part A: 基础) ──→ TU-2 (Part B: Coercivity) ──→ TU-3 (Part C: exists_ball_bound)
                                                                │
                                                                ▼
                                                           TU-4 (Part C: poly_has_global_min) ★起点
                                                                │
                                                                ▼
                                                           TU-5 (Part D: Steps 1-3 平移+因子+根)
                                                                │
                                                                ▼
                                                           TU-6 (Part D: Steps 4-6 连续性+步长+三角)

  推荐训练顺序: TU-4 → TU-3 → TU-5 → TU-6 → TU-1 → TU-2
  (按审核建议: 先 Part C 最清晰, 再 Part D 最复杂, 最后补基础)

  状态: TRAINING SCAFFOLD (sorry 占位, 逐 TU 填充)
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

-- ============================================================
-- Part A: 多项式基础性质 — 度数与连续性
-- [TU-1] 难度 ★ (热身, 训练顺序: 第5)
-- ============================================================
-- ┌─────────────────────────────────────────────────────┐
-- │ TU-1 思考题:                                        │
-- │ Q1: 零多项式的 degree 是什么? natDegree 呢?          │
-- │     → degree = ⊥ (WithBot ℕ), natDegree = 0        │
-- │ Q2: 如何从 0 < p.degree 推出 p ≠ 0?                │
-- │     → Polynomial.ne_zero_of_degree_gt               │
-- │ Q3: exact_mod_cast 何时使用?                         │
-- │     → ↑n 与 n 之间的 WithBot 提升/下降              │
-- │                                                     │
-- │ Mathlib 武器库:                                     │
-- │   Polynomial.degree_eq_natDegree : p ≠ 0 → ...     │
-- │   Polynomial.ne_zero_of_degree_gt : 0 < degree → ..│
-- │   Polynomial.leadingCoeff_ne_zero : ... ↔ p ≠ 0    │
-- │   p.continuous : Continuous (fun z => p.eval z)     │
-- │   continuous_norm : Continuous (fun x => ‖x‖)      │
-- │                                                     │
-- │ 技能点: WithBot ↔ ℕ, exact_mod_cast, p.continuous  │
-- │ 参考: FTA.lean:100-133                              │
-- └─────────────────────────────────────────────────────┘
-- ============================================================

section PolynomialBasics_Train

/-- 非零多项式的度数是自然数 [TU-1]
    [AC-2] WithBot ↔ ℕ 的关键桥梁 -/
theorem degree_eq_natDegree_of_pos_train {p : Polynomial ℂ} (hp : 0 < p.degree) :
    p.degree = ↑p.natDegree := by
  -- 0 < p.degree → p ≠ 0 (ne_zero_of_degree_gt)
  -- p ≠ 0 → degree = ↑natDegree (degree_eq_natDegree)
  exact Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_degree_gt hp)

/-- 度数 > 0 的多项式 natDegree ≥ 1 [TU-1] -/
theorem natDegree_pos_of_degree_pos_train {p : Polynomial ℂ} (hp : 0 < p.degree) :
    1 ≤ p.natDegree := by
  -- degree = ↑natDegree, 代入 0 < degree 得 0 < ↑natDegree
  -- exact_mod_cast 处理 WithBot ℕ ↔ ℕ 的类型转换
  have h := degree_eq_natDegree_of_pos_train hp
  rw [h] at hp
  exact_mod_cast hp

/-- 度数 > 0 的多项式首项系数非零 [TU-1] -/
theorem leadingCoeff_ne_zero_of_degree_pos_train {p : Polynomial ℂ} (hp : 0 < p.degree) :
    p.leadingCoeff ≠ 0 := by
  -- leadingCoeff_ne_zero : leadingCoeff ≠ 0 ↔ p ≠ 0
  exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_degree_gt hp)

/-- 多项式求值函数是连续的 [TU-1] -/
theorem poly_eval_continuous_train (p : Polynomial ℂ) :
    Continuous (fun z => p.eval z) :=
  -- Polynomial 自带 .continuous 实例
  p.continuous

/-- 多项式模长函数 ‖p(·)‖ 是连续的 [TU-1] -/
theorem poly_abs_continuous_train (p : Polynomial ℂ) :
    Continuous (fun z => ‖p.eval z‖) :=
  -- continuous_norm.comp: ‖·‖ ∘ p.eval 的连续性
  continuous_norm.comp (poly_eval_continuous_train p)

end PolynomialBasics_Train

-- ============================================================
-- Part B: Lemma 1 — 无穷远处的强制增长 (Coercivity)
-- [TU-2] 难度 ★★ (训练顺序: 第6/最后)
-- ============================================================
-- ┌─────────────────────────────────────────────────────┐
-- │ TU-2 思考题:                                        │
-- │ Q1: cocompact filter 在 ℂ 上意味着什么?             │
-- │     → 补集为紧集的开集族 ≈ "‖z‖足够大"             │
-- │ Q2: Polynomial.tendsto_norm_atTop 需要哪些前提?     │
-- │     → 0 < p.degree + 某个趋势条件                  │
-- │ Q3: 为什么 ℂ 上 cocompact = cobounded?              │
-- │     → ℂ 是 ProperSpace (有限维范数空间)             │
-- │                                                     │
-- │ Mathlib 武器库:                                     │
-- │   p.tendsto_norm_atTop : 0 < degree → ...           │
-- │   tendsto_norm_cocompact_atTop : Tendsto ‖·‖ ...    │
-- │   Metric.cobounded_eq_cocompact : ProperSpace →     │
-- │                                                     │
-- │ 技能点: Filter.Tendsto 组合, cocompact/cobounded    │
-- │ 参考: FTA.lean:154-186                              │
-- └─────────────────────────────────────────────────────┘
-- ============================================================

section Coercivity_Train

/-- Coercivity 引理: 多项式在无穷远处发散 [TU-2]
    当 ‖z‖ → ∞ 时, ‖p(z)‖ → ∞ -/
theorem poly_coercive_train (p : Polynomial ℂ) (hp : 0 < p.degree) :
    Filter.Tendsto (fun z => ‖p.eval z‖)
      (Filter.cocompact ℂ) Filter.atTop := by
  -- ℂ 是 ProperSpace (有限维) → cocompact 上 ‖z‖ → ∞
  -- Mathlib 内部编码了首项因式分解链 (Step 1-3 of 推理链)
  -- tendsto_norm_cocompact_atTop: Tendsto ‖·‖ (cocompact ℂ) atTop
  -- p.tendsto_norm_atTop: 0 < degree → Tendsto ‖p(·)‖ 跟随 ‖·‖→∞
  exact p.tendsto_norm_atTop hp tendsto_norm_cocompact_atTop

end Coercivity_Train

-- ============================================================
-- Part C: Lemma 2 — 全局极小值的存在性 (Global Minimum)
-- [TU-3] exists_ball_bound — 难度 ★★ (训练顺序: 第2)
-- [TU-4] poly_has_global_min — 难度 ★★★ (训练顺序: 第1 ★起点)
-- ============================================================

section GlobalMinimum_Train

-- ┌─────────────────────────────────────────────────────────┐
-- │ TU-3: exists_ball_bound [难度 ★★, 训练顺序: 第2]        │
-- │                                                         │
-- │ 目标: Filter.Tendsto → 显式半径提取                     │
-- │                                                         │
-- │ 思考题:                                                 │
-- │ Q1: cocompact 上 Tendsto 如何提取显式 R?                │
-- │     → Filter 展开三连:                                  │
-- │       1. Filter.tendsto_atTop 展开 Tendsto              │
-- │       2. cobounded_eq_cocompact 转换 (ProperSpace)      │
-- │       3. hasBasis_cobounded_compl_closedBall 提取 R₀    │
-- │ Q2: 为什么需要 cobounded_eq_cocompact?                  │
-- │     → ℂ 是 ProperSpace: 闭球紧 ↔ cocompact = cobounded │
-- │ Q3: R = max(R₀+1, 1) 的原因?                           │
-- │     → 需要 R > 0 (positivity) 且 R₀ < ‖z‖ (linarith)  │
-- │                                                         │
-- │ Mathlib 武器库:                                         │
-- │   Filter.tendsto_atTop : Tendsto f l atTop ↔ ...        │
-- │   Metric.cobounded_eq_cocompact : cobounded = cocompact │
-- │   Metric.hasBasis_cobounded_compl_closedBall :          │
-- │     cobounded 以闭球补集为基                             │
-- │   Set.mem_compl_iff, Metric.mem_closedBall, not_le      │
-- │   dist_zero_right : dist z 0 = ‖z‖                     │
-- │                                                         │
-- │ 技能点: Filter 展开, max/positivity, Set.mem_compl_iff  │
-- │ 参考: FTA.lean:201-222                                  │
-- └─────────────────────────────────────────────────────────┘

/-- 存在半径 R 使得闭球外 ‖p(z)‖ 超过 ‖p(0)‖ [TU-3]
    由 Coercivity 引理直接推出 -/
theorem exists_ball_bound_train (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      ‖p.eval 0‖ ≤ ‖p.eval z‖ := by
  -- ── Step 1: 由 Coercivity 得 cocompact 上 ‖p(z)‖ → ∞ ──
  have h := poly_coercive_train p hp
  -- ── Step 2: Filter 展开 — tendsto_atTop 将 Tendsto 转为 Eventually ──
  -- Tendsto f l atTop ↔ ∀ b, ∀ᶠ z in l, b ≤ f z
  rw [Filter.tendsto_atTop] at h
  -- 取阈值 M = ‖p(0)‖: 最终 ‖p(z)‖ ≥ ‖p(0)‖
  have h_ev := h ‖p.eval 0‖
  -- ── Step 3: Filter 展开三连 — cocompact → cobounded → 闭球补集基 ──
  -- [Q2] ℂ 是 ProperSpace → cocompact = cobounded (Metric.cobounded_eq_cocompact)
  rw [show Filter.cocompact ℂ = Bornology.cobounded ℂ from
    Metric.cobounded_eq_cocompact.symm] at h_ev
  -- cobounded 以 (closedBall 0 R₀)ᶜ 为基 → 提取显式 R₀
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at h_ev
  obtain ⟨R₀, _, hR₀⟩ := h_ev
  -- hR₀ : ∀ z ∈ (closedBall 0 R₀)ᶜ, ‖p(0)‖ ≤ ‖p(z)‖
  -- ── Step 4: 构造 R = max(R₀+1, 1) ──
  -- [Q3] 需要 R > 0 (positivity 解决) 且 R₀ < R ≤ ‖z‖ → R₀ < ‖z‖
  refine ⟨max (R₀ + 1) 1, by positivity, fun z hz => ?_⟩
  -- ── Step 5: 证明 z ∈ (closedBall 0 R₀)ᶜ ──
  -- 即 R₀ < ‖z‖ (不在闭球内)
  apply hR₀
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le]
  rw [dist_zero_right]
  -- max(R₀+1, 1) ≤ ‖z‖ → R₀+1 ≤ ‖z‖ → R₀ < ‖z‖
  linarith [le_max_left (R₀ + 1) 1]

-- ┌─────────────────────────────────────────────────────────┐
-- │ TU-4: poly_has_global_min [难度 ★★★, 训练顺序: 第1]     │
-- │ ★★★ 推荐起点 — 结构最清晰的训练单元 ★★★                │
-- │                                                         │
-- │ 目标: Heine-Borel + 紧集极值定理                        │
-- │                                                         │
-- │ 思考题:                                                 │
-- │ Q1: 如何证闭球非空?                                     │
-- │     → ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩│
-- │     即 0 ∈ B(0,R) 因为 dist(0,0) = 0 ≤ R              │
-- │ Q2: IsCompact.exists_isMinOn 的三个前提?                │
-- │     → (1) 紧性: isCompact_closedBall                    │
-- │       (2) 非空: hne                                     │
-- │       (3) 连续性: Continuous.continuousOn               │
-- │ Q3: 如何论证球外也 ≥ z₀?                               │
-- │     → by_cases 分情况:                                  │
-- │       球内: 直接由 exists_isMinOn 得                     │
-- │       球外: ‖p(z)‖ ≥ ‖p(0)‖ ≥ ‖p(z₀)‖ (calc 链)       │
-- │                                                         │
-- │ Mathlib 武器库:                                         │
-- │   isCompact_closedBall : IsCompact (closedBall x r)     │
-- │   IsCompact.exists_isMinOn :                            │
-- │     IsCompact K → K.Nonempty → ContinuousOn f K → ...  │
-- │   Metric.mem_closedBall_self : dist x x ≤ r → ...      │
-- │   Continuous.continuousOn : Continuous f → ...          │
-- │   by_cases : 分情况讨论                                 │
-- │                                                         │
-- │ 技能点: 紧集非空性构造, ContinuousOn, by_cases, calc   │
-- │ 参考: FTA.lean:232-258                                  │
-- └─────────────────────────────────────────────────────────┘

/-- 全局极小值存在性: ‖p(z)‖ 在 ℂ 上取到最小值 [TU-4]
    这是 d'Alembert 路径的拓扑核心

    证明链:
      1. 由 exists_ball_bound_train 取闭球 B(0, R)
      2. B(0, R) 在 ℂ 中是紧集 (isCompact_closedBall)
      3. ‖p(·)‖ 在紧集上连续 → 取到极小 (IsCompact.exists_isMinOn)
      4. 球外的值都 ≥ ‖p(0)‖ ≥ 球内极小值 → 球内极小 = 全局极小 -/
theorem poly_has_global_min_train (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z₀ : ℂ, ∀ z : ℂ, ‖p.eval z₀‖ ≤ ‖p.eval z‖ := by
  -- ── Step 1: 取 R > 0 使球外 ‖p(z)‖ ≥ ‖p(0)‖ (Coercivity 推论) ──
  obtain ⟨R, hR_pos, hR_bound⟩ := exists_ball_bound_train p hp
  -- ── Step 2: B(0, R) 是紧集 (ℂ 是 ProperSpace → Heine-Borel) ──
  -- [Q2-(1)] isCompact_closedBall: ℂ 是 ProperSpace → 闭球紧
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  -- [Q1] 闭球非空: 0 ∈ B(0,R) 因为 dist(0,0) = 0 ≤ R
  have hne : (Metric.closedBall (0 : ℂ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  -- ── Step 3: ‖p(·)‖ 在紧集上连续 → 取到极小 (极值定理) ──
  -- [Q2-(2)(3)] exists_isMinOn 三前提: 紧性 hK + 非空 hne + 连续性
  -- Continuous → ContinuousOn: poly_abs_continuous_train 提供全局连续,
  -- .continuousOn 限制到紧集上
  obtain ⟨z₀, hz₀_in, hz₀_min⟩ := hK.exists_isMinOn hne
    (poly_abs_continuous_train p).continuousOn
  -- ── Step 4: z₀ 是全局极小 (球内 + 球外 两种情况) ──
  use z₀
  intro z
  -- [Q3] by_cases 分情况: z 在球内还是球外
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
  · -- 情况 1: z 在球内 → 由极值定理直接得
    exact hz₀_min hz
  · -- 情况 2: z 在球外 → ‖p(z)‖ ≥ ‖p(0)‖ ≥ ‖p(z₀)‖
    -- 展开 mem_closedBall 的否定: dist(0, z) > R, 即 R < ‖z‖
    simp only [Metric.mem_closedBall, not_le] at hz
    have hz_norm : R ≤ ‖z‖ := by
      rw [← dist_zero_right]; linarith
    -- calc 链: z₀ 是球内极小 ≤ ‖p(0)‖ (0 在球内), 球外 ≥ ‖p(0)‖
    calc ‖p.eval z₀‖
        ≤ ‖p.eval 0‖ :=
          hz₀_min (Metric.mem_closedBall_self (le_of_lt hR_pos))
      _ ≤ ‖p.eval z‖ := hR_bound z hz_norm

end GlobalMinimum_Train

-- ============================================================
-- Part D: Lemma 3 — 局部反证法 (Local Contradiction)
-- [TU-5] Steps 1-3: 平移+因子分解+k次根 — 难度 ★★★★ (训练顺序: 第3)
-- [TU-6] Steps 4-6: 连续性+步长+三角不等式 — 难度 ★★★★★ (训练顺序: 第4)
-- ============================================================

section LocalContradiction_Train

-- ┌─────────────────────────────────────────────────────────┐
-- │ TU-5 辅助: exists_kth_root [难度 ★★★]                   │
-- │                                                         │
-- │ 目标: ℂ 中 k 次根存在性 (非圆论证, exp/log 构造)       │
-- │                                                         │
-- │ 思考题:                                                 │
-- │ Q1: 如何用 exp/log 构造 w 的 k 次根?                   │
-- │     → u = exp(log(w)/k), 则 u^k = exp(k·log(w)/k)     │
-- │       = exp(log(w)) = w                                 │
-- │ Q2: 为什么需要 w ≠ 0?                                  │
-- │     → Complex.exp_log 需要 w ≠ 0                       │
-- │ Q3: (↑k : ℂ) ≠ 0 如何证?                              │
-- │     → Nat.cast_ne_zero.mpr (by omega)                  │
-- │                                                         │
-- │ Mathlib 武器库:                                         │
-- │   Complex.exp_nat_mul : exp(n * z) = (exp z)^n         │
-- │   Complex.exp_log : w ≠ 0 → exp(log w) = w            │
-- │   Nat.cast_ne_zero : (↑n : α) ≠ 0 ↔ n ≠ 0            │
-- │   field_simp : 消除分母                                 │
-- │                                                         │
-- │ 技能点: exp/log 代数, field_simp, cast                  │
-- │ 参考: FTA.lean:280-288                                  │
-- └─────────────────────────────────────────────────────────┘

/-- 辅助引理: ℂ 中 k 次根存在性 (非圆论证) [TU-5 辅助] -/
private lemma exists_kth_root_train (w : ℂ) (hw : w ≠ 0) (k : ℕ) (hk : 0 < k) :
    ∃ u : ℂ, u ^ k = w := by
  -- TODO [TU-5 辅助]: exp(log(w)/k) 构造
  -- [Q1] u = exp(log(w)/k), 则 u^k = exp(k·log(w)/k) = exp(log(w)) = w
  refine ⟨Complex.exp (Complex.log w / ↑k), ?_⟩
  -- 目标: (exp(log w / k))^k = w
  -- 改写: exp(k * (log w / k)) = exp(log w)
  rw [← Complex.exp_nat_mul]
  -- [Q2] exp(log w) = w (需要 w ≠ 0)
  conv_rhs => rw [← Complex.exp_log hw]
  congr 1
  -- [Q3] (↑k : ℂ) ≠ 0, 然后 field_simp 消除分母: k * (log w / k) = log w
  have : (↑k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

-- ┌─────────────────────────────────────────────────────────────┐
-- │ TU-5: local_decrease Steps 1-3 [难度 ★★★★, 训练顺序: 第3]  │
-- │                                                             │
-- │ 目标: 多项式平移 + rootMultiplicity 因子分解 + k次根方向    │
-- │                                                             │
-- │ 思考题:                                                     │
-- │ Q1: 平移 q(w) = p(z₀+w) 用哪个操作?                       │
-- │     → q = p.comp (X + C z₀)                                │
-- │     → q.eval w = p.eval (z₀ + w) (由 eval_comp + add_comm) │
-- │     → natDegree_comp + natDegree_X_add_C 保持度数           │
-- │                                                             │
-- │ Q2: g ≠ 0 如何证?                                          │
-- │     → 反证: g = 0 → q = C c (常数)                         │
-- │     → 但 deg q = deg p ≥ 1 → 矛盾 (natDegree_C = 0)       │
-- │     → 关键: natDegree_comp + natDegree_X_add_C + mul_one    │
-- │                                                             │
-- │ Q3: X^k | g 怎么得到?                                      │
-- │     → g.pow_rootMultiplicity_dvd 0                          │
-- │     → simp [map_zero, sub_zero] 化简 (X - C 0)^k → X^k    │
-- │                                                             │
-- │ Q4: h(0) ≠ 0 如何证?                                      │
-- │     → 反证: h(0) = 0 → X | h → X^(k+1) | g                │
-- │     → 但 rootMultiplicity = k → X^(k+1) 不整除 g           │
-- │     → 关键: pow_rootMultiplicity_not_dvd                    │
-- │                                                             │
-- │ Q5: u^k 的方向如何选?                                      │
-- │     → target_uk = -(‖a‖/a)·(c/‖c‖)                         │
-- │     → 使得 u^k · a = -(‖a‖·c/‖c‖) (与 c 反向)             │
-- │     → ‖target_uk‖ = 1 (方向单位化)                          │
-- │                                                             │
-- │ Mathlib 武器库:                                             │
-- │   Polynomial.comp, eval_comp : eval (comp p q) = eval p .. │
-- │   Polynomial.natDegree_comp : natDegree (comp p q) = ...   │
-- │   Polynomial.natDegree_X_add_C : natDegree (X + C a) = 1  │
-- │   Polynomial.natDegree_C : natDegree (C a) = 0             │
-- │   Polynomial.rootMultiplicity_pos : ... ↔ IsRoot            │
-- │   Polynomial.pow_rootMultiplicity_dvd :                     │
-- │     (X - C a)^(rootMultiplicity a p) ∣ p                   │
-- │   Polynomial.pow_rootMultiplicity_not_dvd :                 │
-- │     p ≠ 0 → ¬((X - C a)^(rootMultiplicity a p + 1) ∣ p)   │
-- │   Polynomial.dvd_iff_isRoot : (X - C a) ∣ p ↔ IsRoot p a  │
-- │   Complex.exp, Complex.log : k次根构造                      │
-- │   norm_pos_iff : 0 < ‖x‖ ↔ x ≠ 0                          │
-- │   div_ne_zero, div_self, one_mul : 范数化简                 │
-- │                                                             │
-- │ 技能点: 多项式平移, rootMultiplicity 整除矛盾,              │
-- │         exp/log k次根, field_simp 处理除法                  │
-- │ 参考: FTA.lean:280-369                                      │
-- └─────────────────────────────────────────────────────────────┘

-- ┌─────────────────────────────────────────────────────────────┐
-- │ TU-6: local_decrease Steps 4-6 [难度 ★★★★★, 训练顺序: 第4] │
-- │ ★★★★★ 最难训练单元 — ε-δ + 三角不等式 calc 链 ★★★★★       │
-- │                                                             │
-- │ 目标: ε-δ 连续性 + 步长选择 + 三角不等式终结               │
-- │                                                             │
-- │ 思考题:                                                     │
-- │ Q1: 连续性 → ε-δ?                                          │
-- │     → Metric.continuousAt_iff 展开:                         │
-- │       ∀ ε > 0, ∃ δ > 0, dist w 0 < δ → dist (h w) (h 0) < ε│
-- │     → 取 ε = ‖a‖/2 (a = h(0))                              │
-- │                                                             │
-- │ Q2: t 的三个分量各有什么用?                                 │
-- │     → t = min(min(δ/(‖u‖+1)/2, ‖c‖/(2‖a‖)), 1)            │
-- │       分量1: δ/(‖u‖+1)/2 → 保证 t·‖u‖ < δ (连续性半径内)  │
-- │       分量2: ‖c‖/(2‖a‖) → 保证 t^k·‖a‖ ≤ ‖c‖/2 (主项界)  │
-- │       分量3: 1 → 保证 t^k ≤ t (因为 k ≥ 1)                 │
-- │                                                             │
-- │ Q3: ‖↑(t^k)‖ → t^k 怎么化简?                              │
-- │     → Complex.norm_real : ‖(↑r : ℂ)‖ = ‖r‖ (ℝ→ℂ 范数)    │
-- │     → Real.norm_of_nonneg : 0 ≤ r → ‖r‖ = r               │
-- │     → 组合: ‖↑(t^k)‖ = ‖t^k‖ = t^k (因 t > 0 → t^k ≥ 0) │
-- │                                                             │
-- │ Q4: calc 链 ≤ 和 < 混合?                                   │
-- │     → Lean 4 的 calc 支持 ≤ = < 混合传递                   │
-- │     → 但 gcongr 只处理 ≤, 不处理 < → 用 norm_add_le (≤)    │
-- │     → 严格 < 步骤用 mul_lt_mul_of_pos_left                 │
-- │     → 最终: ≤ + = + < + = + < = 完整 calc 链               │
-- │                                                             │
-- │ Mathlib 武器库 (ℝ↔ℂ 范数三件套):                           │
-- │   Complex.norm_real : ‖(↑r : ℂ)‖ = ‖r‖                    │
-- │   Real.norm_of_nonneg : 0 ≤ r → ‖r‖ = r                   │
-- │   Real.norm_eq_abs : ‖r‖ = |r|                             │
-- │                                                             │
-- │ Mathlib 武器库 (不等式):                                    │
-- │   norm_add_le : ‖a + b‖ ≤ ‖a‖ + ‖b‖                       │
-- │   gcongr : 广义放缩 (同向不等式叠加)                        │
-- │   mul_lt_mul_of_pos_left : b < c → 0 < a → a*b < a*c      │
-- │   pow_le_pow_of_le_one : 0 ≤ t → t ≤ 1 → n ≤ m → t^m ≤..│
-- │   mul_le_mul_of_nonneg_right : a ≤ b → 0 ≤ c → a*c ≤ b*c │
-- │                                                             │
-- │ Mathlib 武器库 (代数):                                      │
-- │   push_cast : 将 ↑(a*b) 展开为 ↑a * ↑b                    │
-- │   field_simp : 消除分母                                     │
-- │   Complex.ofReal_ne_zero : (↑r : ℂ) ≠ 0 ↔ r ≠ 0          │
-- │   abs_of_nonneg : 0 ≤ r → |r| = r                         │
-- │   sub_nonneg, div_le_one : 化简 1 - x/y ≥ 0               │
-- │                                                             │
-- │ 技能点: ε-δ 提取, min 三分量约束提取, ℝ→ℂ 范数化简链,     │
-- │         因式分解 push_cast;field_simp;ring,                 │
-- │         calc 链 (≤ = < 混合)                                │
-- │ 参考: FTA.lean:370-500                                      │
-- └─────────────────────────────────────────────────────────────┘

/-- 局部下降引理: 若 p(z₀) ≠ 0, 则存在 δz 使 ‖p(z₀+δz)‖ < ‖p(z₀)‖
    [TU-5 + TU-6]

    [R2.3] 从零构造 + [AC-3] 显式 δz 构造:
    1. q(w) = p(z₀ + w), c = q(0) ≠ 0                    ← TU-5
    2. g(w) = q(w) - c = X^k · h(w), h(0) ≠ 0, k ≥ 1    ← TU-5
    3. 取 u: u^k · h(0) 与 c 方向相反 (k 次根)           ← TU-5
    4. 连续性: ∃ δ, ‖w‖ < δ → ‖h(w)-a‖ < ‖a‖/2          ← TU-6
    5. 步长: t = min(min(δ/(‖u‖+1)/2, ‖c‖/(2‖a‖)), 1)   ← TU-6
    6. 三角不等式: ‖p(z₀+tu)‖ < ‖p(z₀)‖                  ← TU-6

    [跨学科 R3.4] 步骤 3 = 梯度方向, 步骤 5 = 学习率 -/
theorem local_decrease_train (p : Polynomial ℂ) (z₀ : ℂ) (hz : p.eval z₀ ≠ 0)
    (hp : 0 < p.degree) :
    ∃ w : ℂ, ‖p.eval (z₀ + w)‖ < ‖p.eval z₀‖ := by
  -- ╔═══════════════════════════════════════════════════════╗
  -- ║ TU-5 区域: Steps 1-3 (多项式平移 + 因子分解 + k次根) ║
  -- ╚═══════════════════════════════════════════════════════╝
  --
  -- ====== Step 1: 多项式平移 ======
  -- q(w) = p(z₀ + w), c = p(z₀) ≠ 0
  set c := p.eval z₀ with hc_def
  have hc_ne : c ≠ 0 := hz
  have hc_abs_pos : (0 : ℝ) < ‖c‖ := norm_pos_iff.mpr hc_ne
  -- [Q1] q = p.comp (X + C z₀): 平移操作
  set q := p.comp (Polynomial.X + Polynomial.C z₀) with hq_def
  -- q(w) = p(z₀ + w) (由 eval_comp + add_comm)
  have hq_eval : ∀ w, q.eval w = p.eval (z₀ + w) := by
    intro w; simp [hq_def, Polynomial.eval_comp, add_comm]
  have hq0 : q.eval 0 = c := by simp [hq_eval, hc_def]
  -- g(w) = q(w) - c, 则 g(0) = q(0) - c = 0
  set g := q - Polynomial.C c with hg_def
  have hg_eval : ∀ w, g.eval w = q.eval w - c := by
    intro w; simp [hg_def]
  have hg0 : Polynomial.IsRoot g 0 := by
    rw [Polynomial.IsRoot.def]; simp [hg_eval, hq0]
  -- [Q2] g ≠ 0: 反证法 — g = 0 → q = C c (常数) → deg q = 0, 但 deg q = deg p ≥ 1
  have hg_ne : g ≠ 0 := by
    intro hg_zero
    have hq_const : q = Polynomial.C c := sub_eq_zero.mp hg_zero
    have : q.natDegree = 0 := by rw [hq_const]; exact Polynomial.natDegree_C c
    have : 0 < q.natDegree := by
      -- natDegree_comp: deg(p∘(X+C z₀)) = deg p · deg(X+C z₀)
      -- natDegree_X_add_C: deg(X+C z₀) = 1
      have hq_deg : q.natDegree = p.natDegree * (Polynomial.X + Polynomial.C z₀).natDegree := by
        exact Polynomial.natDegree_comp
      rw [hq_deg, Polynomial.natDegree_X_add_C, mul_one]
      exact natDegree_pos_of_degree_pos_train hp
    omega
  --
  -- ====== Step 2: 因子分解 g = X^k · h, h(0) ≠ 0 ======
  -- k = rootMultiplicity 0 g ≥ 1 (因为 g(0) = 0 且 g ≠ 0)
  set k := g.rootMultiplicity 0 with hk_def
  have hk_pos : 0 < k :=
    (Polynomial.rootMultiplicity_pos hg_ne).mpr hg0
  -- [Q3] X^k | g: 由 pow_rootMultiplicity_dvd 得 (X - C 0)^k | g
  -- simp 化简 (X - C 0) → X
  have hg_dvd : (Polynomial.X : Polynomial ℂ) ^ k ∣ g := by
    have := g.pow_rootMultiplicity_dvd 0
    simp only [map_zero, sub_zero] at this; exact this
  obtain ⟨h_poly, hh_eq⟩ := hg_dvd
  -- h(0) = a ≠ 0: 反证 — h(0)=0 → X|h → X^(k+1)|g → 超过 rootMultiplicity, 矛盾
  set a := h_poly.eval 0 with ha_def
  -- [Q4] ha_ne 的反证法: 假设 a = 0 → X | h_poly → X^(k+1) | g
  -- 但 pow_rootMultiplicity_not_dvd 说 X^(k+1) 不整除 g
  have ha_ne : a ≠ 0 := by
    intro ha_zero
    -- h(0) = 0 → (X - C 0) | h_poly, 即 X | h_poly
    have hXdvd : (Polynomial.X - Polynomial.C (0 : ℂ)) ∣ h_poly :=
      Polynomial.dvd_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr ha_zero)
    simp only [map_zero, sub_zero] at hXdvd
    obtain ⟨h2, hh2⟩ := hXdvd
    -- 构造 X^(k+1) | g: g = X^k · h = X^k · (X · h2) = X^(k+1) · h2
    have : (Polynomial.X - Polynomial.C (0 : ℂ)) ^ (k + 1) ∣ g := by
      simp only [map_zero, sub_zero]
      rw [hh_eq, hh2, pow_succ]; ring_nf; exact dvd_mul_right _ _
    -- 但 rootMultiplicity = k → X^(k+1) 不整除 g (矛盾!)
    have hmax := Polynomial.pow_rootMultiplicity_not_dvd hg_ne (0 : ℂ)
    exact absurd this hmax
  have ha_abs_pos : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha_ne
  --
  -- ====== Step 3: 构造方向 u (k次根) [AC-3 显式构造] ======
  -- [Q5] 目标: u^k · a 与 c 反向
  -- 取 target_uk = -(‖a‖/a)·(c/‖c‖), 则 u^k·a = -(‖a‖·c/‖c‖)
  -- |target_uk| = (‖a‖/‖a‖)·(‖c‖/‖c‖) = 1 (单位化方向)
  set target_uk := -(↑‖a‖ / a) * (c / ↑‖c‖) with htarget_def
  -- target_uk ≠ 0: 两个因子都非零 (‖a‖/a ≠ 0, c/‖c‖ ≠ 0)
  have htarget_ne : target_uk ≠ 0 := by
    simp only [htarget_def, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
    exact ⟨div_ne_zero (by exact_mod_cast ha_abs_pos.ne') ha_ne,
           div_ne_zero hc_ne (by exact_mod_cast hc_abs_pos.ne')⟩
  -- 用 exists_kth_root_train 取 u: u^k = target_uk
  obtain ⟨u, hu⟩ := exists_kth_root_train target_uk htarget_ne k hk_pos
  -- 验证方向性质: u^k · a = -(‖a‖ · c / ‖c‖)
  have hu_prop : u ^ k * a = -(↑‖a‖ * c / ↑‖c‖) := by
    rw [hu, htarget_def]; field_simp
  -- 验证模长: ‖u^k‖ = |-(‖a‖/a)·(c/‖c‖)| = 1
  have hu_abs : ‖u ^ k‖ = 1 := by
    rw [hu, htarget_def]
    simp only [norm_neg, norm_mul, norm_div, Complex.norm_real, norm_norm]
    rw [div_self (ne_of_gt ha_abs_pos), div_self (ne_of_gt hc_abs_pos), one_mul]
  --
  -- ╔═══════════════════════════════════════════════════════╗
  -- ║ TU-6 区域: Steps 4-6 (连续性 + 步长 + 三角不等式)    ║
  -- ╚═══════════════════════════════════════════════════════╝
  --
  -- ====== Step 4: 连续性界限 ======
  -- h_poly 在 0 处连续 → ε-δ: ∃ δ > 0, ‖w‖ < δ → ‖h(w) - a‖ < ‖a‖/2
  have h_cont : Continuous (fun w => h_poly.eval w) := h_poly.continuous
  have h_near : ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w‖ < δ →
      ‖h_poly.eval w - a‖ < ‖a‖ / 2 := by
    -- [Q1] Metric.continuousAt_iff 展开连续性为 ε-δ 形式
    have hca := h_cont.continuousAt (x := (0 : ℂ))
    rw [Metric.continuousAt_iff] at hca
    -- 取 ε = ‖a‖/2 > 0 (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := hca (‖a‖ / 2) (by positivity)
    exact ⟨δ, hδ_pos, fun w hw => by
      have := hδ (by simp; exact hw)
      simp [Complex.dist_eq, ha_def] at this; exact this⟩
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := h_near
  --
  -- ====== Step 5: 选择步长 t, 构造 w = tu ======
  -- [Q2] t = min(min(δ/(‖u‖+1)/2, ‖c‖/(2‖a‖)), 1) 的三个分量:
  --   分量1: δ/(‖u‖+1)/2 → 保证 t·‖u‖ < δ (在连续性半径内)
  --   分量2: ‖c‖/(2‖a‖) → 保证 t^k·‖a‖ ≤ ‖c‖/2 (缩减因子非负)
  --   分量3: 1 → 保证 t^k ≤ t (因为 0 < t ≤ 1 且 k ≥ 1)
  set t := min (min (δ / (‖u‖ + 1) / 2) (‖c‖ / (2 * ‖a‖))) 1
    with ht_def
  -- t > 0: positivity 瞬间解决 (δ>0, ‖c‖>0, ‖a‖>0 → 各分量>0)
  have ht_pos : 0 < t := by
    apply lt_min (lt_min _ _) one_pos <;> positivity
  have ht_le_one : t ≤ 1 := min_le_right _ _
  -- 从 min 中提取各分量上界
  have ht_le_delta : t ≤ δ / (‖u‖ + 1) / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have ht_le_ca : t ≤ ‖c‖ / (2 * ‖a‖) :=
    (min_le_left _ _).trans (min_le_right _ _)
  -- t * ‖u‖ < δ: calc 链 — t ≤ δ/(‖u‖+1)/2, 乘以 ‖u‖ ≤ ‖u‖+1, 得 ≤ δ/2 < δ
  have ht_bound : t * ‖u‖ < δ := by
    have hu_add_pos : (0 : ℝ) < ‖u‖ + 1 := by positivity
    calc t * ‖u‖
        ≤ δ / (‖u‖ + 1) / 2 * ‖u‖ :=
          mul_le_mul_of_nonneg_right ht_le_delta (norm_nonneg u)
      _ ≤ δ / (‖u‖ + 1) / 2 * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  -- t^k ≤ t: 由 0 < t ≤ 1 且 k ≥ 1 → pow_le_pow_of_le_one
  have htk_le_t : t ^ k ≤ t := by
    calc t ^ k ≤ t ^ 1 := pow_le_pow_of_le_one ht_pos.le ht_le_one hk_pos
      _ = t := pow_one t
  -- t^k * ‖a‖ ≤ ‖c‖/2: 核心界 — 保证缩减因子非负
  have htk_a_bound : t ^ k * ‖a‖ ≤ ‖c‖ / 2 := by
    calc t ^ k * ‖a‖
        ≤ t * ‖a‖ :=
          mul_le_mul_of_nonneg_right htk_le_t (norm_nonneg a)
      _ ≤ ‖c‖ / (2 * ‖a‖) * ‖a‖ :=
          mul_le_mul_of_nonneg_right ht_le_ca (norm_nonneg a)
      _ = ‖c‖ / 2 := by field_simp [ne_of_gt ha_abs_pos]
  -- 0 < t^k
  have htk_pos : (0 : ℝ) < t ^ k := pow_pos ht_pos k
  -- 构造 δz = t * u [AC-3 显式构造完成]
  use ↑t * u
  --
  -- ====== Step 6: 证明 ‖p(z₀ + tu)‖ < ‖p(z₀)‖ ======
  -- 目标转换: ‖q(tu)‖ < ‖c‖, 即 ‖c + g(tu)‖ < ‖c‖
  show ‖p.eval (z₀ + ↑t * u)‖ < ‖p.eval z₀‖
  rw [← hq_eval, ← hc_def]
  -- g(tu) = (tu)^k * h(tu)
  have hg_tu : g.eval (↑t * u) = (↑t * u) ^ k * h_poly.eval (↑t * u) := by
    have : g = Polynomial.X ^ k * h_poly := hh_eq
    simp [this, Polynomial.eval_mul, Polynomial.eval_pow]
  -- (tu)^k = t^k * u^k (分离实部和复部)
  have htu_pow : (↑t * u) ^ k = ↑(t ^ k) * u ^ k := by
    rw [mul_pow]; push_cast; ring
  -- q(tu) = c + g(tu) (由 g = q - C c 的定义)
  have hq_tu : q.eval (↑t * u) = c + g.eval (↑t * u) := by
    have h := hg_eval (↑t * u); rw [h]; ring
  rw [hq_tu]
  -- 展开 g(tu) = t^k * u^k * h(tu)
  rw [hg_tu, htu_pow]
  -- 分解 h(tu) = a + err, 其中 err = h(tu) - a
  set err := h_poly.eval (↑t * u) - a with herr_def
  -- 拆分: t^k * u^k * h(tu) = t^k*(u^k*a) + t^k*(u^k*err)
  have h_split : ↑(t ^ k) * u ^ k * h_poly.eval (↑t * u) =
      ↑(t ^ k) * (u ^ k * a) + ↑(t ^ k) * (u ^ k * err) := by
    rw [herr_def]; ring
  -- 代入方向性质: u^k * a = -(‖a‖·c/‖c‖)
  rw [h_split, hu_prop]
  -- 误差界: ‖err‖ < ‖a‖/2 (由 Step 4 连续性保证, ‖tu‖ = t·‖u‖ < δ)
  have herr_bound : ‖err‖ < ‖a‖ / 2 := by
    apply hδ_bound
    -- [Q3] ‖↑t * u‖ = ‖↑t‖ * ‖u‖ = t * ‖u‖ (因 t ≥ 0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact ht_bound
  -- ‖t^k * (u^k * err)‖ < t^k * (‖a‖/2)
  -- 展开: ‖t^k‖·‖u^k‖·‖err‖ = t^k · 1 · ‖err‖ < t^k · ‖a‖/2
  have hterm2 : ‖↑(t ^ k) * (u ^ k * err)‖ < ↑(t ^ k) * (‖a‖ / 2) := by
    rw [norm_mul, norm_mul, hu_abs, one_mul, Complex.norm_real,
        Real.norm_of_nonneg htk_pos.le]
    exact mul_lt_mul_of_pos_left herr_bound htk_pos
  -- ‖c + t^k*(-(‖a‖·c/‖c‖))‖ = ‖c‖ - t^k*‖a‖
  -- 关键因式分解: c + t^k*(-(‖a‖·c/‖c‖)) = c·(1 - t^k·‖a‖/‖c‖)
  -- 缩减因子 1 - t^k·‖a‖/‖c‖ ≥ 0 (由 htk_a_bound 保证)
  have hterm1 : ‖c + ↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖))‖ =
      ‖c‖ - t ^ k * ‖a‖ := by
    have hc_abs_ne : (‖c‖ : ℝ) ≠ 0 := ne_of_gt hc_abs_pos
    -- 因式分解为 c * ↑(1 - t^k*‖a‖/‖c‖)
    have h_factor : c + ↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖)) =
        c * ↑(1 - t ^ k * ‖a‖ / ‖c‖) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hc_abs_ne]; ring
    rw [h_factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · -- ‖c‖ * (1 - t^k*‖a‖/‖c‖) = ‖c‖ - t^k*‖a‖
      field_simp [hc_abs_ne]
    · -- 1 - t^k*‖a‖/‖c‖ ≥ 0 (由 t^k*‖a‖ ≤ ‖c‖/2 ≤ ‖c‖)
      rw [sub_nonneg, div_le_one hc_abs_pos]
      linarith [htk_a_bound]
  --
  -- ====== 最终三角不等式 calc 链 [AC-4] ======
  -- [Q4] calc 链 ≤ = < 混合:
  --   ≤ (norm_add_le) → = (hterm1) → < (gcongr+hterm2) → = (ring) → < (linarith)
  -- 先结合律调整: 将三项和 (a + b + c) 重组为 ((a + b) + c) 以使用 norm_add_le
  have hassoc : c + (↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖)) + ↑(t ^ k) * (u ^ k * err)) =
      (c + ↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖))) + ↑(t ^ k) * (u ^ k * err) := by ring
  rw [hassoc]
  calc ‖(c + ↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖))) + ↑(t ^ k) * (u ^ k * err)‖
      ≤ ‖c + ↑(t ^ k) * (-(↑‖a‖ * c / ↑‖c‖))‖ +
          ‖↑(t ^ k) * (u ^ k * err)‖ :=
        norm_add_le _ _                              -- 三角不等式
    _ = (‖c‖ - t ^ k * ‖a‖) +
          ‖↑(t ^ k) * (u ^ k * err)‖ := by
        rw [hterm1]                                  -- 主项精确值
    _ < (‖c‖ - t ^ k * ‖a‖) +
          t ^ k * (‖a‖ / 2) := by
        gcongr                                       -- 误差项严格界
    _ = ‖c‖ - t ^ k * ‖a‖ / 2 := by ring            -- 代数化简
    _ < ‖c‖ := by linarith [mul_pos htk_pos ha_abs_pos]  -- t^k*‖a‖ > 0

end LocalContradiction_Train

-- ============================================================
-- Part E: 主定理 — 代数基本定理
-- (依赖 TU-3/4/5/6, 所有 TU 完成后填入)
-- ============================================================

section FTA_Train

/-- 极小值必为零: 将三个引理组合

    Coercivity + Global Minimum → ∃ 全局极小 z₀
    若 p(z₀) ≠ 0 → Local Contradiction → ∃ 更小点 → 矛盾
    ∴ p(z₀) = 0 -/
theorem min_value_is_zero_train (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z₀ : ℂ, (∀ z : ℂ, ‖p.eval z₀‖ ≤ ‖p.eval z‖) ∧
      p.eval z₀ = 0 := by
  -- Step 1: 取全局极小 z₀
  obtain ⟨z₀, hz₀⟩ := poly_has_global_min_train p hp
  use z₀
  constructor
  · exact hz₀
  · -- Step 2: 反证法 — 假设 p(z₀) ≠ 0
    by_contra h_ne_zero
    -- Step 3: 由 local_decrease_train 得 ∃ w, ‖p(z₀+w)‖ < ‖p(z₀)‖
    obtain ⟨w, hw⟩ := local_decrease_train p z₀ h_ne_zero hp
    -- Step 4: 矛盾于 z₀ 是全局极小 (hz₀ 说 ‖p(z₀)‖ ≤ ‖p(z₀+w)‖)
    exact absurd hw (not_lt.mpr (hz₀ (z₀ + w)))

/-- 代数基本定理 (Fundamental Theorem of Algebra)
    d'Alembert-Argand 路径: 从零构造

    每个 degree > 0 的复多项式至少有一个根

    [R2.3] 构造性证明: 3引理 → 主定理
    [AC-1 ~ AC-5] 满足全部验收标准 -/
theorem fundamental_theorem_of_algebra_train (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.eval z = 0 := by
  -- 从 min_value_is_zero_train 提取根: 丢弃极小性, 保留 p(z₀) = 0
  obtain ⟨z₀, _, hz₀⟩ := min_value_is_zero_train p hp
  exact ⟨z₀, hz₀⟩

end FTA_Train

-- ============================================================
-- Part F: 具体计算验证 (同 FTA.lean)
-- ============================================================

section ConcreteComputations_Train

-- z² + 1 的根: z = i (验证训练文件的 import 是否正确)
example : Polynomial.eval Complex.I (Polynomial.X ^ 2 + 1 : Polynomial ℂ) = 0 := by
  simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_one, Complex.I_sq]

end ConcreteComputations_Train

-- ============================================================
-- #check 验证 (训练版)
-- ============================================================

-- Part A [TU-1]
#check @degree_eq_natDegree_of_pos_train
#check @natDegree_pos_of_degree_pos_train
#check @leadingCoeff_ne_zero_of_degree_pos_train
#check @poly_eval_continuous_train
#check @poly_abs_continuous_train

-- Part B [TU-2]
#check @poly_coercive_train

-- Part C [TU-3 + TU-4]
#check @exists_ball_bound_train
#check @poly_has_global_min_train

-- Part D [TU-5 + TU-6]
#check @local_decrease_train

-- Part E (主定理)
#check @min_value_is_zero_train
#check @fundamental_theorem_of_algebra_train
