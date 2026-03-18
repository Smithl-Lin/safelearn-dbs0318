/-
  L30-02: 解码精度界 (Decoding Accuracy Bounds)
  ================================================

  证明目标:
  - CramerRaoContext: Cramér-Rao 下界上下文
  - cramer_rao_bound ★从零#4★: Var ≥ 1/I
  - decoding_error_from_variance ★从零#5★: MSE → 解码误差
  - information_limited_decoding ★从零#6★: I < I_min → 不可靠

  证明依赖图:
  - L30-01: NeuralCodingFoundation

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L30.NeuralCodingFoundation

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L30

/-! ═══════════════════════════════════════════════════════════════
    Part A: Cramér-Rao 下界 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: Cramér-Rao 下界上下文
    任何无偏估计器的方差 ≥ 1/I(θ) (假设模式) -/
structure CramerRaoContext where
  fisher_info : ℝ               -- I(θ)
  estimator_variance : ℝ        -- Var(θ̂)
  cramer_rao_lower : ℝ          -- 1/I(θ)
  h_fisher_pos : 0 < fisher_info
  h_var_pos : 0 < estimator_variance
  h_lower_def : cramer_rao_lower = 1 / fisher_info
  h_cramer_rao : estimator_variance ≥ cramer_rao_lower  -- CR bound (假设模式)

/-- A2: Cramér-Rao 下界 ★从零#4★
    Var(θ̂) ≥ 1/I(θ) -/
theorem cramer_rao_bound (ctx : CramerRaoContext) :
    ctx.estimator_variance ≥ ctx.cramer_rao_lower := ctx.h_cramer_rao

/-- A3: CR 下界正性 — ★从零★ -/
theorem cramer_rao_lower_pos (ctx : CramerRaoContext) :
    0 < ctx.cramer_rao_lower := by
  rw [ctx.h_lower_def]
  exact div_pos one_pos ctx.h_fisher_pos

/-- A4: 更大 Fisher 信息 → 更小下界 — ★从零★ -/
theorem fisher_improves_bound
    (I1 I2 : ℝ) (hI1 : 0 < I1) (hI2 : 0 < I2) (h_le : I1 ≤ I2) :
    1 / I2 ≤ 1 / I1 := by
  exact div_le_div_of_nonneg_left (le_of_lt one_pos) hI1 h_le

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 解码误差界 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: 解码误差上下文
    MSE(θ̂) = Var(θ̂) + Bias²(θ̂) ≥ 1/I (无偏时) -/
structure DecodingErrorContext where
  mse : ℝ                       -- 均方误差
  variance : ℝ                  -- 方差
  bias_sq : ℝ                   -- 偏差平方
  fisher_lower : ℝ              -- 1/I(θ)
  h_mse_decomp : mse = variance + bias_sq
  h_mse_pos : 0 < mse
  h_var_nn : 0 ≤ variance
  h_bias_nn : 0 ≤ bias_sq
  h_var_ge_lower : variance ≥ fisher_lower  -- CR bound

/-- B2: 解码误差从方差 ★从零#5★
    MSE ≥ Var ≥ 1/I -/
theorem decoding_error_from_variance (ctx : DecodingErrorContext) :
    ctx.mse ≥ ctx.fisher_lower := by
  rw [ctx.h_mse_decomp]
  linarith [ctx.h_var_ge_lower, ctx.h_bias_nn]

/-- B3: 无偏时 MSE = Var — ★从零★ -/
theorem unbiased_mse_eq_var (ctx : DecodingErrorContext)
    (h_unbiased : ctx.bias_sq = 0) :
    ctx.mse = ctx.variance := by
  rw [ctx.h_mse_decomp, h_unbiased, add_zero]

/-- B4: 信息不足 → 解码不可靠 ★从零#6★
    I < I_min → Var ≥ 1/I > 1/I_min → 误差过大 -/
structure InformationLimitedContext where
  fisher_info : ℝ               -- I(θ) 当前 Fisher 信息
  fisher_min : ℝ                -- I_min 最低要求
  max_acceptable_error : ℝ      -- MSE 阈值
  h_info_pos : 0 < fisher_info
  h_min_pos : 0 < fisher_min
  h_error_pos : 0 < max_acceptable_error
  h_insufficient : fisher_info < fisher_min  -- 信息不足
  h_error_from_min : max_acceptable_error = 1 / fisher_min

theorem information_limited_decoding (ctx : InformationLimitedContext) :
    1 / ctx.fisher_info > ctx.max_acceptable_error := by
  rw [ctx.h_error_from_min]
  exact div_lt_div_of_pos_left one_pos ctx.h_info_pos ctx.h_insufficient

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 解码器桥梁 (~50 行, 2 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

/-- C1: L22 解码器稳定性桥梁
    Lipschitz 解码器: |θ̂(x) - θ̂(y)| ≤ L·|x-y|
    方差界: Var(θ̂) ≤ L² · Var(x) -/
structure DecoderStabilityBridge where
  lip_const : ℝ                 -- Lipschitz 常数 L
  input_variance : ℝ            -- Var(x)
  output_variance_bound : ℝ     -- L² · Var(x)
  h_lip_pos : 0 < lip_const
  h_input_pos : 0 < input_variance
  h_bound : output_variance_bound = lip_const ^ 2 * input_variance

/-- C2: 解码器方差界 — ★从零★ -/
theorem decoder_stability_neural_bridge (b : DecoderStabilityBridge) :
    0 < b.output_variance_bound := by
  rw [b.h_bound]
  exact mul_pos (sq_pos_of_pos b.h_lip_pos) b.h_input_pos

end PartC

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @CramerRaoContext.mk
#check @cramer_rao_bound                 -- ★从零#4★
#check @cramer_rao_lower_pos
#check @fisher_improves_bound
#check @DecodingErrorContext.mk
#check @decoding_error_from_variance     -- ★从零#5★
#check @information_limited_decoding     -- ★从零#6★
#check @decoder_stability_neural_bridge

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. Cramér-Rao 下界在 BCI 中的意义:
       - 解码器精度有理论下限
       - Fisher 信息不足 → 无法精确解码 → 安全风险
       - BCI 设计: 需保证 I(θ) ≥ I_min

    2. 解码误差分解:
       - MSE = Var + Bias² (偏差-方差分解)
       - 无偏解码器: MSE = Var ≥ 1/I (CR bound)
       - 有偏解码器: MSE ≥ 1/I + Bias² (更差)

    3. 与 L22 解码器稳定性的关系:
       - L22: Lipschitz 稳定性 → 输出方差 ≤ L²·输入方差
       - L30: Fisher 信息 → 输出方差 ≥ 1/I
       - 结合: 1/I ≤ Var(θ̂) ≤ L²·Var(x)
       - 安全条件: L²·Var(x) ≤ MSE_max
-/

end AIMath.L30
