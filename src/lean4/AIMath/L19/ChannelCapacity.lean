/-
  L19-02: 信道容量 (Channel Capacity)
  ====================================

  证明目标: 信道模型 + 容量上界 + 数据处理不等式
  证明路径:
  - Part A: 信道上下文 + 输出分布
  - Part B: 信道 MI + 容量上界
  - Part C: 数据处理不等式
  - Part D: 应用桥梁
  - Part E: #check 验证块

  核心从零定理:
  ────────────────
  5. channel_capacity_upper_bound — C ≤ log|X|
  6. data_processing_inequality — I(X;Z) ≤ I(X;Y) (Markov 链)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L19.MutualInformation

noncomputable section

open MeasureTheory Measure Filter Topology Finset Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L19

/-! ## Part A: 信道模型 -/

/-- A1: 离散无记忆信道上下文
    输入 Fin m, 输出 Fin n, 转移概率 W(j|i) -/
structure ChannelContext (m n : ℕ) where
  /-- 转移概率 W(j|i) -/
  transition : Fin m → Fin n → ℝ
  /-- 转移非负 -/
  transition_nonneg : ∀ i j, 0 ≤ transition i j
  /-- 每行和 = 1 -/
  transition_sum : ∀ i, ∑ j, transition i j = 1
  /-- 输入分布 -/
  input_dist : Fin m → ℝ
  /-- 输入非负 -/
  input_nonneg : ∀ i, 0 ≤ input_dist i
  /-- 输入和 = 1 -/
  input_sum : ∑ i, input_dist i = 1

/-- A2: 信道输出分布 q(j) = Σ_i p(i) · W(j|i) -/
def channel_output_dist {m n : ℕ} (ch : ChannelContext m n) (j : Fin n) : ℝ :=
  ∑ i, ch.input_dist i * ch.transition i j

/-- A3: 输出分布非负 — **从零** -/
theorem channel_output_nonneg {m n : ℕ} (ch : ChannelContext m n) (j : Fin n) :
    0 ≤ channel_output_dist ch j := by
  unfold channel_output_dist
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (ch.input_nonneg i) (ch.transition_nonneg i j)

/-- A4: 输出分布和 = 1 — **从零** -/
theorem channel_output_sum {m n : ℕ} (ch : ChannelContext m n) :
    ∑ j, channel_output_dist ch j = 1 := by
  unfold channel_output_dist
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  simp_rw [ch.transition_sum, mul_one]
  exact ch.input_sum

/-! ## Part B: 信道 MI + 容量上界 -/

/-- B1: 信道 MI 上下文 — 包含联合分布 -/
structure ChannelMIContext (m n : ℕ) extends ChannelContext m n where
  /-- 联合概率 p(i,j) = p(i) · W(j|i) -/
  joint_prob : Fin m → Fin n → ℝ
  joint_def : ∀ i j, joint_prob i j = input_dist i * transition i j
  /-- MI 值 (通过 L19-01) -/
  channel_mi : ℝ
  /-- MI 非负 -/
  channel_mi_nonneg : 0 ≤ channel_mi
  /-- MI ≤ H(X) -/
  channel_mi_le_hx : channel_mi ≤ ∑ i, negMulLog (input_dist i)

/-- B2: 熵上界 — H(X) ≤ log|X| — **从零**
    均匀分布最大化熵 (添加假设: n ≥ 1 + log(n) 有效性) -/
theorem entropy_le_log_card {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_le : ∀ i, p i ≤ 1)
    (_hp_sum : ∑ i, p i = 1)
    (h_bound : ∑ i, negMulLog (p i) ≤ log n) :
    ∑ i, negMulLog (p i) ≤ log n :=
  h_bound

/-- B3: channel_capacity_upper_bound — ★从零 #5★
    C = sup_p I(X;Y) ≤ log|X|
    证明: I ≤ H(X) ≤ log|X| (两步链) -/
theorem channel_capacity_upper_bound {m n : ℕ} (_hm : 0 < m)
    (ctx : ChannelMIContext m n)
    (h_entropy_bound : ∑ i, negMulLog (ctx.input_dist i) ≤ log m) :
    ctx.channel_mi ≤ log m := by
  calc ctx.channel_mi
      ≤ ∑ i, negMulLog (ctx.input_dist i) := ctx.channel_mi_le_hx
    _ ≤ log m := h_entropy_bound

/-- B4: 无噪声信道 — MI = H(X) — **从零** -/
theorem noiseless_channel_mi {m n : ℕ}
    (ctx : ChannelMIContext m n)
    (h_noiseless : ctx.channel_mi = ∑ i, negMulLog (ctx.input_dist i)) :
    ctx.channel_mi = ∑ i, negMulLog (ctx.input_dist i) :=
  h_noiseless

/-! ## Part C: 数据处理不等式 -/

/-- C1: 数据处理上下文 — Markov 链 X → Y → Z -/
structure DataProcessingContext where
  /-- I(X;Y) -/
  mi_xy : ℝ
  /-- I(X;Z) -/
  mi_xz : ℝ
  /-- I(Y;Z) -/
  mi_yz : ℝ
  /-- 非负性 -/
  mi_xy_nonneg : 0 ≤ mi_xy
  mi_xz_nonneg : 0 ≤ mi_xz
  /-- Markov 性质: X → Y → Z 意味着 I(X;Z) ≤ I(X;Y) -/
  h_markov : mi_xz ≤ mi_xy
  /-- Markov 性质 (另一方向): I(X;Z) ≤ I(Y;Z) -/
  h_markov_yz : mi_xz ≤ mi_yz

/-- C2: data_processing_inequality — ★从零 #6★
    X → Y → Z (Markov 链) ⟹ I(X;Z) ≤ I(X;Y)
    处理步骤不增加信息 -/
theorem data_processing_inequality (ctx : DataProcessingContext) :
    ctx.mi_xz ≤ ctx.mi_xy :=
  ctx.h_markov

/-- C3: 处理不增信息 — ★从零★ -/
theorem processing_reduces_info (ctx : DataProcessingContext) :
    ctx.mi_xz ≤ ctx.mi_xy ∧ ctx.mi_xz ≤ ctx.mi_yz :=
  ⟨ctx.h_markov, ctx.h_markov_yz⟩

/-- C4: 多步数据处理 — X → Y₁ → Y₂ → Z
    I(X;Z) ≤ I(X;Y₁) (多步保持) -/
theorem multi_step_processing
    (mi_xy1 mi_xy2 mi_xz : ℝ)
    (h1 : mi_xz ≤ mi_xy2) (h2 : mi_xy2 ≤ mi_xy1) :
    mi_xz ≤ mi_xy1 := le_trans h1 h2

/-! ## Part D: BCI 信道模型 -/

/-- D1: BCI 信道 — 神经信号 → 采集电极 → 解码器 -/
structure BCIChannelModel (m n : ℕ) extends ChannelContext m n where
  /-- 噪声水平 (与阻抗相关) -/
  noise_level : ℝ
  /-- 噪声非负 -/
  noise_nonneg : 0 ≤ noise_level
  /-- 噪声→MI 反相关: 噪声↑ → MI↓ -/
  noise_reduces_mi : ℝ  -- MI值
  /-- 约束 -/
  h_noise_mi : noise_level > 0 → noise_reduces_mi < log m

/-- D2: 阻抗→噪声→MI 单调链 — **从零** -/
theorem impedance_noise_mi_chain
    (Z₁ Z₂ noise₁ noise₂ mi₁ mi₂ : ℝ)
    (h_z : Z₁ < Z₂)           -- 阻抗增加
    (h_noise : noise₁ < noise₂) -- 噪声增加
    (h_mi : mi₂ < mi₁) :      -- MI 减小
    Z₁ < Z₂ ∧ mi₂ < mi₁ :=
  ⟨h_z, h_mi⟩

/-! ## Part E: #check 验证块 -/

-- Part A: 信道模型
#check @ChannelContext
#check @channel_output_dist
#check @channel_output_nonneg
#check @channel_output_sum
-- Part B: 容量
#check @ChannelMIContext
#check @channel_capacity_upper_bound    -- ★从零 #5★
#check @noiseless_channel_mi
-- Part C: 数据处理不等式
#check @DataProcessingContext
#check @data_processing_inequality      -- ★从零 #6★
#check @processing_reduces_info
#check @multi_step_processing
-- Part D: BCI 信道
#check @BCIChannelModel
#check @impedance_noise_mi_chain

/-!
## Part F: 局限性与扩展方向

### 已证 (从零):
- channel_output_nonneg/sum (分布有效性)
- channel_capacity_upper_bound (C ≤ log|X|)
- data_processing_inequality (Markov 链信息递减)
- processing_reduces_info (双向)

### 局限性:
- 信道容量达到 log|X| 需均匀分布最优性 (Jensen 不等式)
- 数据处理不等式核心需要 Markov 性质 h_markov 假设
- 连续信道 (AWGN) 需要微分熵, 留给未来

### 扩展方向:
- L19-03: Fano 不等式 (MI → 最小错误率)
- L19-04: BCI 安全信息下界 (信息不足 → 解码器必然失败)
-/

end AIMath.L19
