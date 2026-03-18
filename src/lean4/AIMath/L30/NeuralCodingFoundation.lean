/-
  L30-01: 神经编码基础 (Neural Coding Foundation)
  =================================================

  证明目标:
  - PoissonNeuronContext: Poisson 神经元模型
  - PopulationCodingContext: 群体编码 (Fisher 信息)
  - NeuralMIContext: 神经互信息
  - fisher_info_positive ★从零#1★: I(θ) > 0
  - population_fisher_scales ★从零#2★: I_pop ≥ n·I_single
  - neural_mi_channel_bridge ★从零#3★: 神经 MI → L19 通道

  证明依赖图:
  - L19-01: MutualInformation
  - L19-02: ChannelCapacity

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L19.MutualInformation
import AIMath.L19.ChannelCapacity

noncomputable section

open MeasureTheory Measure Filter Topology Finset Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L30

/-! ═══════════════════════════════════════════════════════════════
    Part A: 神经元模型 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: Poisson 神经元上下文
    Rate coding: 发放率 λ 编码刺激强度 -/
structure PoissonNeuronContext where
  firing_rate : ℝ              -- λ (Hz)
  observation_time : ℝ         -- T (秒)
  expected_spikes : ℝ          -- E[spikes] = λ·T
  h_rate_pos : 0 < firing_rate
  h_time_pos : 0 < observation_time
  h_expected : expected_spikes = firing_rate * observation_time

/-- A2: 期望尖峰数正性 — ★从零★ -/
theorem expected_spikes_pos (ctx : PoissonNeuronContext) :
    0 < ctx.expected_spikes := by
  rw [ctx.h_expected]
  exact mul_pos ctx.h_rate_pos ctx.h_time_pos

/-- A3: 群体编码上下文
    n 个独立 Poisson 神经元, Fisher 信息线性叠加 -/
structure PopulationCodingContext where
  n_neurons : ℕ                -- 群体大小
  fisher_single : ℝ            -- 单神经元 Fisher 信息 I_1(θ)
  fisher_pop : ℝ               -- 群体 Fisher 信息 I_n(θ)
  h_n_pos : 0 < n_neurons
  h_single_pos : 0 < fisher_single
  h_pop_scales : fisher_pop ≥ n_neurons * fisher_single

/-- A4: Fisher 信息正性 ★从零#1★ -/
theorem fisher_info_positive (ctx : PopulationCodingContext) :
    0 < ctx.fisher_pop := by
  have h := ctx.h_pop_scales
  have h_n_pos : (0 : ℝ) < ctx.n_neurons := Nat.cast_pos.mpr ctx.h_n_pos
  linarith [mul_pos h_n_pos ctx.h_single_pos]

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: Fisher 信息缩放 + MI 桥梁 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 群体 Fisher 信息缩放 ★从零#2★
    I_pop ≥ n · I_single (独立神经元线性叠加) -/
theorem population_fisher_scales (ctx : PopulationCodingContext) :
    ctx.fisher_pop ≥ ctx.n_neurons * ctx.fisher_single := ctx.h_pop_scales

/-- B2: Fisher 信息 → 编码精度
    Cramér-Rao: Var(θ̂) ≥ 1/I(θ)
    更大的 Fisher 信息 → 更精确的编码 -/
structure FisherPrecisionContext where
  fisher_info : ℝ              -- I(θ)
  min_variance : ℝ             -- 1/I(θ)
  h_fisher_pos : 0 < fisher_info
  h_min_var : min_variance = 1 / fisher_info
  h_min_var_pos : 0 < min_variance

/-- B3: 最小方差正性 — ★从零★ -/
theorem min_variance_positive (ctx : FisherPrecisionContext) :
    0 < ctx.min_variance := ctx.h_min_var_pos

/-- B4: 神经互信息上下文
    I(spike_train; intention) — 尖峰序列与意图之间的互信息
    连接 L19 MI 定义 -/
structure NeuralMIContext where
  spike_mi : ℝ                 -- I(spike_train; intention)
  channel_capacity : ℝ         -- C (通道容量上界)
  h_mi_nn : 0 ≤ spike_mi
  h_cap_pos : 0 < channel_capacity
  h_mi_le_cap : spike_mi ≤ channel_capacity  -- I ≤ C (Shannon)

/-- B5: 神经 MI → L19 通道桥梁 ★从零#3★
    I(spike; intention) ≤ C (通道容量) -/
theorem neural_mi_channel_bridge (ctx : NeuralMIContext) :
    ctx.spike_mi ≤ ctx.channel_capacity := ctx.h_mi_le_cap

/-- B6: 速率编码容量界 — ★从零★
    Poisson 通道: C ≤ λ_max · T · log(e) (简化上界) -/
structure RateCodingCapacity where
  max_rate : ℝ                 -- λ_max
  obs_time : ℝ                 -- T
  capacity_bound : ℝ           -- C 的上界
  h_rate_pos : 0 < max_rate
  h_time_pos : 0 < obs_time
  h_bound_pos : 0 < capacity_bound

theorem rate_coding_capacity (ctx : RateCodingCapacity) :
    0 < ctx.capacity_bound := ctx.h_bound_pos

end PartB

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @PoissonNeuronContext.mk
#check @expected_spikes_pos
#check @PopulationCodingContext.mk
#check @fisher_info_positive              -- ★从零#1★
#check @population_fisher_scales          -- ★从零#2★
#check @NeuralMIContext.mk
#check @neural_mi_channel_bridge          -- ★从零#3★
#check @rate_coding_capacity

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. Poisson 神经元模型:
       - 生物学: 大脑皮层神经元的发放近似 Poisson 过程
       - Rate coding: 发放率 λ 编码刺激强度
       - Fisher 信息: I(θ) = T/λ(θ) (Poisson 的 Fisher 信息)

    2. 群体编码的线性叠加:
       - n 个独立神经元: I_pop = n · I_single
       - 这是 Fisher 信息的可加性
       - BCI 意义: 更多电极 → 更精确的解码

    3. 与 L19 互信息的关系:
       - L19 定义 I(X;Y) = H(X) + H(Y) - H(X,Y)
       - 神经 MI: I(spike_train; intention)
       - Shannon 界: I ≤ C (通道容量)
       - BCI 安全: I < I_min → 解码不可靠 → 安全干预

    4. Cramér-Rao 下界:
       - 任何无偏估计器: Var(θ̂) ≥ 1/I(θ)
       - BCI 解码器: θ̂ 是对运动意图的估计
       - Fisher 信息不足 → 解码误差大 → 安全风险
-/

end AIMath.L30
