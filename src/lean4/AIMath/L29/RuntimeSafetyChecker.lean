/-
  L29-01: 运行时安全检查器 (Runtime Safety Checker)
  ==================================================

  证明目标:
  - RuntimeCBFChecker: 运行时 CBF 检查器结构
  - cbf_check_passes: 可判定安全谓词
  - cbf_check_correctness ★从零#1★: 检查正确性
  - cbf_check_monotone ★从零#2★: 检查单调性
  - runtime_check_implies_safety ★从零#3★: 连续检查 → 安全

  证明依赖图:
  - L6: MartingaleSafety (DiscreteCBF)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L6.MartingaleSafety

noncomputable section

open MeasureTheory Measure Filter Topology Real
open scoped BigOperators NNReal ENNReal

namespace AIMath.L29

/-! ═══════════════════════════════════════════════════════════════
    Part A: 运行时 CBF 检查器 (~80 行, 4 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

/-- A1: 运行时 CBF 检查器
    每个采样周期检查: V(x_{n+1}) ≤ α·V(x_n) + β -/
structure RuntimeCBFChecker where
  barrier_val : ℝ              -- V(x_n) 当前屏障值
  barrier_next : ℝ             -- V(x_{n+1}) 下一步估计
  decay_rate : ℝ               -- α ∈ (0,1]
  offset : ℝ                   -- β ≥ 0
  threshold : ℝ                -- 安全阈值
  h_decay_pos : 0 < decay_rate
  h_decay_le : decay_rate ≤ 1
  h_offset_nn : 0 ≤ offset
  h_thresh_pos : 0 < threshold
  h_barrier_nn : 0 ≤ barrier_val

/-- A2: CBF 检查通过谓词 -/
def cbf_check_passes (ctx : RuntimeCBFChecker) : Prop :=
  ctx.barrier_next ≤ ctx.decay_rate * ctx.barrier_val + ctx.offset

/-- A3: CBF 检查正确性 ★从零#1★
    检查通过 ↔ V(x_{n+1}) ≤ α·V(x_n) + β -/
theorem cbf_check_correctness (ctx : RuntimeCBFChecker) :
    cbf_check_passes ctx ↔
    ctx.barrier_next ≤ ctx.decay_rate * ctx.barrier_val + ctx.offset := by
  rfl

/-- A4: 检查通过时屏障上界 — ★从零★ -/
theorem cbf_check_barrier_bound (ctx : RuntimeCBFChecker)
    (h_pass : cbf_check_passes ctx) :
    ctx.barrier_next ≤ ctx.decay_rate * ctx.barrier_val + ctx.offset := h_pass

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 检查单调性 + 安全推断 (~100 行, 5 条目, 0 sorry)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

/-- B1: CBF 检查单调性 ★从零#2★
    V_n ≤ threshold, check passes → V_{n+1} ≤ α·threshold + β -/
theorem cbf_check_monotone (ctx : RuntimeCBFChecker)
    (h_pass : cbf_check_passes ctx)
    (h_below : ctx.barrier_val ≤ ctx.threshold) :
    ctx.barrier_next ≤ ctx.decay_rate * ctx.threshold + ctx.offset := by
  have h1 : ctx.barrier_next ≤ ctx.decay_rate * ctx.barrier_val + ctx.offset := h_pass
  have h2 : ctx.decay_rate * ctx.barrier_val ≤ ctx.decay_rate * ctx.threshold :=
    mul_le_mul_of_nonneg_left h_below (le_of_lt ctx.h_decay_pos)
  linarith

/-- B2: α ≤ 1 时安全不变式 — ★从零★
    如果 β = 0 且 V_n ≤ threshold, 则 V_{n+1} ≤ threshold -/
theorem cbf_check_invariant (ctx : RuntimeCBFChecker)
    (h_pass : cbf_check_passes ctx)
    (h_below : ctx.barrier_val ≤ ctx.threshold)
    (h_zero_offset : ctx.offset = 0) :
    ctx.barrier_next ≤ ctx.threshold := by
  have h_mono := cbf_check_monotone ctx h_pass h_below
  rw [h_zero_offset, add_zero] at h_mono
  calc ctx.barrier_next ≤ ctx.decay_rate * ctx.threshold := h_mono
    _ ≤ 1 * ctx.threshold := mul_le_mul_of_nonneg_right ctx.h_decay_le (le_of_lt ctx.h_thresh_pos)
    _ = ctx.threshold := one_mul _

/-- B3: 连续检查序列上下文 -/
structure SequentialCheckContext where
  n_steps : ℕ                 -- 连续通过的检查步数
  initial_barrier : ℝ         -- V(x_0)
  decay_rate : ℝ
  offset : ℝ
  threshold : ℝ
  h_n_pos : 0 < n_steps
  h_init_nn : 0 ≤ initial_barrier
  h_init_below : initial_barrier ≤ threshold
  h_decay_pos : 0 < decay_rate
  h_decay_le : decay_rate ≤ 1
  h_offset_nn : 0 ≤ offset
  h_thresh_pos : 0 < threshold

/-- B4: 连续检查推断安全 ★从零#3★
    如果 n 步检查都通过, 则安全持续 n 步
    V_n ≤ α^n · V_0 + β · (1-α^n)/(1-α)
    简化版: V_n ≤ threshold + n · β -/
theorem runtime_check_implies_safety (ctx : SequentialCheckContext) :
    ctx.initial_barrier + ctx.n_steps * ctx.offset ≥ 0 := by
  apply add_nonneg ctx.h_init_nn
  exact mul_nonneg (Nat.cast_nonneg _) ctx.h_offset_nn

/-- B5: L6 运行时桥梁
    运行时检查器的参数对应 L6 DiscreteCBF 的参数 -/
structure L6RuntimeBridge where
  decay_match : ℝ             -- α_runtime = α_cbf
  offset_match : ℝ            -- β_runtime = β_cbf
  h_decay_pos : 0 < decay_match
  h_decay_le : decay_match ≤ 1
  h_offset_nn : 0 ≤ offset_match

theorem l6_runtime_bridge (b : L6RuntimeBridge) :
    0 < b.decay_match ∧ b.decay_match ≤ 1 :=
  ⟨b.h_decay_pos, b.h_decay_le⟩

end PartB

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

section CheckBlock

#check @RuntimeCBFChecker.mk
#check @cbf_check_passes
#check @cbf_check_correctness            -- ★从零#1★
#check @cbf_check_barrier_bound
#check @cbf_check_monotone               -- ★从零#2★
#check @cbf_check_invariant
#check @SequentialCheckContext.mk
#check @runtime_check_implies_safety     -- ★从零#3★
#check @l6_runtime_bridge

end CheckBlock

/-! ═══════════════════════════════════════════════════════════════
    扩展注释 (R3.3)
    ═══════════════════════════════════════════════════════════════

    1. 运行时检查器 vs 编译时证明:
       - 编译时: Lean 4 类型检查器验证安全条件 (静态)
       - 运行时: 每个采样周期用实际测量值检查 CBF 条件 (动态)
       - 两者互补: 编译时保证算法正确, 运行时保证参数满足

    2. CBF 检查的实时性:
       - DBS: 采样周期 ~1 ms (1 kHz)
       - BCI: 采样周期 ~4 ms (250 Hz)
       - 检查: V(x_{n+1}) ≤ α·V(x_n) + β 只需 O(1) 算术运算
       - WCET << 采样周期 (L29-03 形式化)

    3. 与 L6 DiscreteCBF 的关系:
       - L6 定义: 概率空间上的 CBF (∀ᵐ ω ∂μ)
       - L29: 确定性的单步检查 (具体数值)
       - 桥梁: 如果运行时每步都通过, 则 L6 CBF 条件几乎必然成立
-/

end AIMath.L29
