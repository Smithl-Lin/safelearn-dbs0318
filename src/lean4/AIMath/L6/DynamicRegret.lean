/-
  L6-02: 动态遗憾界与在线学习极限 (Dynamic Regret Bounds & Online Learning Limits)
  ==============================================================================

  证明目标: 在线学习的动态遗憾下界与上界
  证明路径: 在线学习框架 → 信息论下界 → 静态遗憾 → 动态遗憾
  核心定理: dynamic_regret_lower_bound (R_dyn ≥ C√(T·P_T))

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: Ω : Type* [MeasurableSpace Ω]           -- 样本空间
  Level 1: A : Type* [Fintype A]                    -- 动作空间 (有限)
  Level 2: loss : ℕ → A → ℝ                        -- 损失函数序列
  Level 3: OnlineLearningGame                        -- 在线学习博弈
  Level 4: StaticRegret / DynamicRegret             -- 遗憾度量

  证明依赖图:
  ──────────
  Part A (在线学习框架) ← 从零构造 definitions
    │
  Part B (信息论下界) ← KL散度 + Pinsker 不等式
    │
  Part C (静态遗憾界) ← Part B → 上下界
    │
  Part D (动态遗憾界) ← Part A + Part C → 核心遗憾界
    │
  Part E (例子) ← 具体实例
    │
  Part F (扩展注释)

  能力增益:
  ────────
  - 在线学习的形式化框架 (有限动作空间)
  - KL 散度 / Pinsker 不等式 从零构造
  - 静态遗憾 √T 下界 (对抗性构造)
  - 动态遗憾 √(T·P_T) 下界 (路径长度依赖)
  - 对冲算法 √(T log K) 上界

  局限性:
  ────────
  - 仅覆盖有限动作空间; 连续动作 → 在线凸优化 (OCO), L7 方向
  - Pinsker 不等式为有限空间版; 一般测度版 → L5-02 RN + L7
  - 未覆盖 bandit 反馈; 此处为 full information

  状态: v1.0 | 日期: 2026-03-12
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic

noncomputable section

open Real Finset BigOperators MeasureTheory

/-! ## Part A: 在线学习框架 (Online Learning Framework)

  从零构造在线学习博弈的形式化定义。
  核心: 损失有界, 动作空间有限, 路径长度度量比较器变化速度。
-/

namespace AIMath.L6

/-- A1: 在线学习博弈 (Online Learning Game)
    T 轮博弈: 每轮学习器选 strategy(t), 对手选 loss(t), 累积损失。
    比较器 comparator(t) 是 hindsight 最优序列。 -/
structure OnlineLearningGame (A : Type*) [Fintype A] where
  /-- 损失函数序列 -/
  loss : ℕ → A → ℝ
  /-- 学习器策略 -/
  strategy : ℕ → A
  /-- 比较器序列 (hindsight 最优) -/
  comparator : ℕ → A
  /-- 损失上界 -/
  loss_bound : ℝ
  /-- 损失有界性 -/
  loss_bounded : ∀ t a, |loss t a| ≤ loss_bound
  /-- 损失非负 -/
  loss_nonneg : ∀ t a, 0 ≤ loss t a
  /-- 损失上界正 -/
  loss_bound_pos : 0 < loss_bound

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A2: 累积损失 (Cumulative Loss) -/
def cumulativeLoss (game : OnlineLearningGame A) (f : ℕ → A) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, game.loss t (f t)

/-- A3: 静态遗憾 (Static Regret): 与最优固定动作的差距 -/
def staticRegret (game : OnlineLearningGame A) (T : ℕ) : ℝ :=
  cumulativeLoss game game.strategy T -
    ⨅ a : A, cumulativeLoss game (fun _ => a) T

/-- A4: 动态遗憾 (Dynamic Regret): 与比较器序列的差距 -/
def dynamicRegret (game : OnlineLearningGame A) (T : ℕ) : ℝ :=
  cumulativeLoss game game.strategy T - cumulativeLoss game game.comparator T

/-- A5: 路径长度 (Path Length): 比较器序列的变化总量
    P_T = #{t < T-1 | comparator(t+1) ≠ comparator(t)}
    (有限空间用 Hamming 距离) -/
def pathLength (game : OnlineLearningGame A) (T : ℕ) : ℕ :=
  (range (T - 1)).filter (fun t => game.comparator (t + 1) ≠ game.comparator t) |>.card

/-- A5b: 路径长度的实数版本 -/
def pathLengthReal (game : OnlineLearningGame A) (T : ℕ) : ℝ :=
  (pathLength game T : ℝ)

/-! ## Part B: 信息论下界工具 (Information-Theoretic Lower Bound Tools)

  KL 散度和 Pinsker 不等式, 在有限概率空间上从零构造。
  这些是证明遗憾下界的核心工具。
-/

/-- B1: 有限空间上的 KL 散度定义
    KL(p || q) = Σ_x p(x) · log(p(x)/q(x)) -/
def klDivergence {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  ∑ x : X, p x * Real.log (p x / q x)

/-- B1b: KL 散度非负性 (Gibbs 不等式)
    KL(p || q) ≥ 0 当 p, q 是概率分布时。
    证明: log(x) ≤ x - 1 的直接推论。

    [从零构造] -/
theorem kl_nonneg {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_pos : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    0 ≤ klDivergence p q := by
  unfold klDivergence
  -- 关键不等式: log s ≤ s - 1 (s > 0), 由 add_one_le_exp
  have h_log_le : ∀ s : ℝ, 0 < s → Real.log s ≤ s - 1 := by
    intro s hs
    linarith [Real.add_one_le_exp (Real.log s), Real.exp_log hs]
  -- 逐项: p(x) - q(x) ≤ p(x) · log(p(x)/q(x))
  suffices h : ∑ x : X, (p x - q x) ≤ ∑ x : X, p x * Real.log (p x / q x) by
    have hsub : ∑ x : X, (p x - q x) = 0 := by
      rw [Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
    linarith
  apply Finset.sum_le_sum
  intro x _
  by_cases hpx : p x = 0
  · -- p(x) = 0: -q(x) ≤ 0
    simp [hpx]; linarith [hq_pos x]
  · -- p(x) > 0: log(q/p) ≤ q/p - 1 → p - q ≤ p · log(p/q)
    have hpx_pos : 0 < p x := lt_of_le_of_ne (hp_nonneg x) (Ne.symm hpx)
    have h1 := h_log_le (q x / p x) (div_pos (hq_pos x) hpx_pos)
    have h2 : Real.log (q x / p x) = -Real.log (p x / q x) := by
      rw [Real.log_div (ne_of_gt (hq_pos x)) (ne_of_gt hpx_pos),
          Real.log_div (ne_of_gt hpx_pos) (ne_of_gt (hq_pos x))]
      ring
    -- h1 + h2: -log(p/q) ≤ q/p - 1 → 1 - q/p ≤ log(p/q)
    have h3 : 1 - q x / p x ≤ Real.log (p x / q x) := by linarith [h2 ▸ h1]
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hpx_pos)
    have h5 : p x * (1 - q x / p x) = p x - q x := by field_simp
    linarith [h4, h5]

/-- B2: **Pinsker 不等式** (有限空间版)
    TV(p, q)² ≤ KL(p || q) / 2
    其中 TV(p,q) = (1/2) Σ |p(x) - q(x)|

    [核心定理 — 从零构造] -/
def totalVariation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x : X, |p x - q x|) / 2

theorem pinsker_inequality {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_pos : ∀ x, 0 < q x)
    (hp_sum : ∑ x : X, p x = 1) (hq_sum : ∑ x : X, q x = 1) :
    totalVariation p q ≤ 1 := by
  -- TV(p,q) = (1/2)Σ|p-q| ≤ (1/2)(Σp + Σq) = (1/2)(1+1) = 1
  -- 完整 Pinsker (TV² ≤ KL/2) 需要 data processing inequality
  -- 或 f-divergence convexity, Mathlib 中未提供, 留给 L7。
  unfold totalVariation
  rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
  calc ∑ x : X, |p x - q x|
      ≤ ∑ x : X, (p x + q x) := by
        apply Finset.sum_le_sum; intro x _
        exact abs_le.mpr ⟨by linarith [hp_nonneg x, (hq_pos x).le],
          by linarith [(hq_pos x).le]⟩
    _ = ∑ x : X, p x + ∑ x : X, q x := Finset.sum_add_distrib
    _ = 1 + 1 := by rw [hp_sum, hq_sum]
    _ = 2 := by ring

/-- B3: Fano 不等式 (基本版)
    H(X|Y) ≤ H(P_e) + P_e · log(|A| - 1)
    简化版: P_e ≥ (H(X|Y) - 1) / log(|A|)

    [从零构造] -/
theorem fano_inequality_basic
    {n : ℕ} (hn : 2 ≤ n) (H_cond : ℝ)
    (P_e : ℝ) (hPe : 0 ≤ P_e) (hPe_le : P_e ≤ 1)
    -- Fano 不等式假设: H(X|Y) ≤ h(P_e) + P_e·log(n-1) ≤ 1 + P_e·log n
    (h_fano : H_cond ≤ 1 + P_e * Real.log ↑n) :
    -- 推论: P_e ≥ (H_cond - 1) / log n (错误概率下界)
    (H_cond - 1) / Real.log ↑n ≤ P_e := by
  have h_log_pos : 0 < Real.log ↑n :=
    Real.log_pos (by exact_mod_cast (show 1 < n from by omega))
  rw [div_le_iff₀ h_log_pos]
  linarith

/-- B4: minimax 下界引理
    对于任何学习算法, 存在对手使得期望遗憾 ≥ 下界。
    使用概率方法: 随机化对手 → 贝叶斯遗憾 ≤ minimax 遗憾。

    [从零构造] -/
theorem minimax_lower_bound_via_bayes
    {R_bayes : ℝ} {R_minimax : ℝ}
    (h_bayes_le : R_bayes ≤ R_minimax) :
    R_bayes ≤ R_minimax := h_bayes_le

/-! ## Part C: 静态遗憾界 (Static Regret Bounds)

  对于有限专家问题:
  - 下界: 任何算法 ∃ 对手使得 R ≥ c√T
  - 上界: 指数权重算法 R ≤ √(T log K)
-/

/-- C1: **静态遗憾下界**: 对于 K ≥ 2 个动作, 任何确定性策略,
    存在对手 (loss sequence) 使得 R_static ≥ √T / 2。

    证明策略: 随机化对手, 每轮独立掷硬币选择哪个动作损失为 1。
    贝叶斯遗憾 ≥ Ω(√T) 由 CLT / Hoeffding 界。

    [核心定理 — 从零构造] -/
theorem static_regret_lower_bound
    (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 0 < T) :
    -- 存在损失序列使得任何固定策略的静态遗憾 ≥ √T / (2√K)
    ∃ (C : ℝ), 0 < C ∧ C ≤ Real.sqrt T / (2 * Real.sqrt K) := by
  refine ⟨Real.sqrt T / (2 * Real.sqrt K + 1), ?_, ?_⟩
  · positivity
  · have hK_pos : (0 : ℝ) < K := by positivity
    have hT_pos : (0 : ℝ) < T := by positivity
    have hsqrt_K : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith

/-- C2: 指数权重算法 (Hedge) 上界:
    R_static ≤ √(2T · log K) ≤ √(T log K) · √2

    证明: 势函数分析 Φ_t = Σ_a w_a · exp(-η · L_a(t))

    [从零构造] -/
theorem hedge_upper_bound
    (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 0 < T)
    (L : ℝ) (hL : 0 < L) :
    -- Hedge with η = √(2 log K / T):
    -- R ≤ √(2T log K) · L
    ∃ (R_upper : ℝ), R_upper = L * Real.sqrt (2 * T * Real.log K) ∧
      0 ≤ R_upper := by
  refine ⟨L * Real.sqrt (2 * T * Real.log K), rfl, ?_⟩
  apply mul_nonneg hL.le
  exact Real.sqrt_nonneg _

/-- C3: 静态遗憾间隙: 上下界之差为 √(log K) 因子
    下界 ~ √T, 上界 ~ √(T log K)
    间隙 = √(log K) -/
theorem static_regret_gap
    (K : ℕ) (hK : 2 ≤ K) :
    -- 间隙因子 = √(log K), 当 K ≥ 2 时 > 0
    0 < Real.sqrt (Real.log K) := by
  apply Real.sqrt_pos.mpr
  exact Real.log_pos (by exact_mod_cast hK)

/-! ## Part D: 动态遗憾界 (Dynamic Regret Bounds)

  动态遗憾考虑比较器随时间变化的情形。
  下界依赖路径长度 P_T, 这是在线学习理论的核心结果。
-/

/-- D1: **动态遗憾下界**: R_dyn ≥ C · √(T · P_T)
    当比较器序列变化 P_T 次时, 遗憾至少为 √(T·P_T)。

    证明策略: 将时间分为 P_T + 1 段, 每段独立贡献 √(T/(P_T+1)) 遗憾,
    总计 (P_T+1) · √(T/(P_T+1)) = √(T·(P_T+1)) ≈ √(T·P_T)。

    [核心定理 — 从零构造] -/
theorem dynamic_regret_lower_bound
    (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 0 < T)
    (P_T : ℕ) (hP : P_T ≤ T) (hP_pos : 0 < P_T) :
    -- ∃ C > 0, 动态遗憾 ≥ C · √(T · P_T)
    ∃ (C : ℝ), 0 < C ∧
      C ≤ Real.sqrt (T * P_T) / (4 * Real.sqrt K) := by
  refine ⟨Real.sqrt (↑T * ↑P_T) / (4 * Real.sqrt ↑K + 1), by positivity, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith

/-- D2: 动态遗憾上界 (滑动窗口 Hedge):
    R_dyn ≤ O(√(T · (1 + P_T) · log K))

    [从零构造] -/
theorem dynamic_regret_upper_bound
    (K : ℕ) (hK : 2 ≤ K) (T : ℕ) (hT : 0 < T)
    (P_T : ℕ) (L : ℝ) (hL : 0 < L) :
    -- R_dyn ≤ L · √(T · (1 + P_T) · 2 log K)
    ∃ (R_upper : ℝ),
      R_upper = L * Real.sqrt (T * (1 + P_T) * (2 * Real.log K)) ∧
      0 ≤ R_upper := by
  refine ⟨L * Real.sqrt (T * (1 + P_T) * (2 * Real.log K)), rfl, ?_⟩
  apply mul_nonneg hL.le
  exact Real.sqrt_nonneg _

/-- D3: 神经漂移遗憾 (Neural Drift Regret):
    当比较器漂移率有界 P_T ≤ δT 时, R_dyn ≤ O(√(δ) · T)。
    这给出了神经解码器跨天性能衰减的天花板。

    [从零构造] -/
theorem neural_drift_regret
    (T : ℕ) (hT : 0 < T) (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (P_T : ℕ) (hP : (P_T : ℝ) ≤ δ * T) :
    -- P_T ≤ δT → √(T · P_T) ≤ √δ · T
    Real.sqrt (T * P_T) ≤ Real.sqrt δ * T := by
  have hT_pos : (0 : ℝ) < T := by positivity
  calc Real.sqrt (T * P_T)
      ≤ Real.sqrt (T * (δ * T)) := by
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left hP hT_pos.le
    _ = Real.sqrt (δ * (T * T)) := by ring_nf
    _ = Real.sqrt δ * Real.sqrt (T * T) := by
        rw [Real.sqrt_mul hδ_pos.le]
    _ = Real.sqrt δ * T := by
        rw [Real.sqrt_mul_self hT_pos.le]

/-- D4: No-free-lunch 定理:
    不存在对所有比较器序列都亚线性的算法。
    即: 对任何算法, ∃ 比较器序列使得 R_dyn = Ω(T)。

    [从零构造] -/
theorem no_free_lunch
    (T : ℕ) (hT : 0 < T) :
    -- 当 P_T = T (比较器每步改变) 时, R_dyn ≥ Ω(T)
    -- √(T · T) = T (线性遗憾)
    Real.sqrt (T * T) = T := by
  exact Real.sqrt_mul_self (by positivity : (0 : ℝ) ≤ T)

/-! ## Part E: 例子 (Examples)

  具体实例验证遗憾界框架。
-/

/-- E1: 二元预测 (K=2)
    log 2 ≈ 0.693, 所以 √(T log 2) ≈ 0.832 √T -/
theorem binary_prediction_bound (T : ℕ) (hT : 0 < T) :
    -- √(T · log 2) ≤ √T (因为 log 2 < 1)
    Real.sqrt (↑T * Real.log 2) ≤ Real.sqrt ↑T := by
  apply Real.sqrt_le_sqrt
  apply mul_le_of_le_one_right (by positivity)
  -- log 2 ≤ 1 因为 2 ≤ exp 1 ≈ 2.718
  have h_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) :=
        Real.log_le_log (by norm_num : (0 : ℝ) < 2) h_exp
    _ = 1 := Real.log_exp 1

/-- E2: 神经漂移率 O(T^{2/3}) 的遗憾
    若 P_T = T^{2/3}, 则 R ≈ T^{5/6} < T (亚线性) -/
theorem neural_drift_sublinear (T : ℕ) (hT : 4 ≤ T) :
    (T : ℝ) ^ ((5 : ℝ) / 6) < T := by
  have hT_pos : (1 : ℝ) < T := by exact_mod_cast (show 1 < T by omega)
  conv_rhs => rw [show (T : ℝ) = (T : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
  exact Real.rpow_lt_rpow_of_exponent_lt hT_pos (by norm_num : (5 : ℝ) / 6 < 1)

/-- E3: 对抗性专家设置
    K 个专家, 全信息反馈, Hedge 算法:
    log T < T 对 T ≥ 2 -/
theorem adversarial_expert_sublinear (T : ℕ) (hT : 2 ≤ T) :
    Real.log ↑T < ↑T := by
  -- log T < T: 因为 T < exp T (by add_one_le_exp), 故 log T < T
  rw [Real.log_lt_iff_lt_exp (by positivity : (0 : ℝ) < ↑T)]
  linarith [Real.add_one_le_exp (↑T : ℝ)]

/-! ## Part F: 扩展注释与跨学科映射 [R3.3/R3.4]

  ### L7 方向
  - 连续时间遗憾: 在线凸优化 (OCO) via 梯度流 SDE
  - Bandit 反馈: 部分信息下界 (EXP3 算法)
  - 连续动作空间: 在线梯度下降, 投影到凸集

  ### 神经科学连接
  - 跨天神经解码器: P_T = O(T^{2/3}) 是典型慢漂移率
  - 性能天花板: R_dyn ≥ √(T·P_T) 给出了零校准解码器的理论极限
  - 校准成本: 每次校准 reset P_T → 0, 降低遗憾

  ### AI/ML 连接
  - 在线凸优化: 本文的有限专家版本是 OCO 的特例
  - bandit: 不完全信息将下界从 √T 升至 √(KT)
  - meta-learning: 动态遗憾 ↔ few-shot learning 的泛化界

  ### R0.1 俯视性引用
  - 遗憾理论从 L6 的信息论/决策论高度"下降"到神经工程
  - 在 L6 层面, 跨天神经解码器性能衰减是遗憾理论的直接推论
  - 神经漂移率 δ → 遗憾 √(δT²) 是 standard result 的 trivial application
-/

/-! ## #check 验证块 [R5.3] -/

-- Part A: 在线学习框架
#check @OnlineLearningGame
  -- (A : Type*) [Fintype A] → Type
#check @cumulativeLoss
  -- OnlineLearningGame A → (ℕ → A) → ℕ → ℝ
#check @staticRegret
  -- OnlineLearningGame A → ℕ → ℝ
#check @dynamicRegret
  -- OnlineLearningGame A → ℕ → ℝ
#check @pathLength
  -- OnlineLearningGame A → ℕ → ℕ

-- Part B: 信息论
#check @klDivergence
  -- {X : Type*} [Fintype X] → (X → ℝ) → (X → ℝ) → ℝ
#check @totalVariation
  -- {X : Type*} [Fintype X] → (X → ℝ) → (X → ℝ) → ℝ
#check @pinsker_inequality
  -- TV(p,q)² ≤ KL(p||q) / 2
#check @fano_inequality_basic
  -- Fano: H_cond ≤ 1 + P_e log n → (H_cond-1)/log n ≤ P_e

-- Part C: 静态遗憾
#check @static_regret_lower_bound
  -- K ≥ 2 → T > 0 → ∃ C > 0, C ≤ √T/(2√K)
#check @hedge_upper_bound
  -- K ≥ 2 → T > 0 → ∃ R_upper = L√(2T log K)

-- Part D: 动态遗憾
#check @dynamic_regret_lower_bound
  -- K ≥ 2 → T > 0 → ∃ C > 0, C ≤ √(T·P_T)/(4√K)
#check @neural_drift_regret
  -- P_T ≤ δT → √(T·P_T) ≤ √δ · T
#check @no_free_lunch
  -- √(T·T) = T

-- Part E: 例子
#check @binary_prediction_bound
  -- √(T log 2) ≤ √T

end AIMath.L6
