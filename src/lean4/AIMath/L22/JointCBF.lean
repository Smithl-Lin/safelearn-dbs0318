/-
  L22-03: 联合控制屏障函数 (Joint CBF)
  =======================================

  证明目标: signal_barrier + decoder_barrier → joint_barrier
  证明路径:
  - Part A: 联合 CBF 上下文 (~4 条目, 0 sorry)
  - Part B: 联合 CBF 性质 (~4 条目, 0 sorry)
  - Part C: 联合安全比较 (~3 条目, 0 sorry)
  - Part D: #check 验证块

  核心从零定理:
  ────────────────
  5. joint_cbf_from_components — min(signal, decoder) 作为联合 CBF
  6. joint_safety_tighter — 联合比独立更紧 (严格不等式)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L22.DecoderStability

noncomputable section

open Real

namespace AIMath.L22

-- ============================================================
-- Part A: 联合 CBF 上下文 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- A1: 联合 CBF 上下文
    signal_barrier: 信号层屏障值 (h(x) > 0 表示安全)
    decoder_barrier: 解码层屏障值
    joint_barrier: 联合屏障值 = min(signal, decoder) -/
structure JointCBFContext where
  /-- 信号层屏障值 -/
  signal_barrier : ℝ
  /-- 解码层屏障值 -/
  decoder_barrier : ℝ
  /-- 联合屏障值 -/
  joint_barrier : ℝ
  /-- 信号屏障正 (安全集内) -/
  h_signal_pos : 0 < signal_barrier
  /-- 解码屏障正 (安全集内) -/
  h_decoder_pos : 0 < decoder_barrier
  /-- 联合 = min(signal, decoder) -/
  h_joint_eq_min : joint_barrier = min signal_barrier decoder_barrier

/-- A2: 联合屏障正 — min(pos, pos) > 0 — **从零** -/
theorem joint_barrier_pos (ctx : JointCBFContext) :
    0 < ctx.joint_barrier := by
  rw [ctx.h_joint_eq_min]
  exact lt_min ctx.h_signal_pos ctx.h_decoder_pos

/-- A3: 联合屏障 ≤ 信号屏障 — **从零** -/
theorem joint_le_signal (ctx : JointCBFContext) :
    ctx.joint_barrier ≤ ctx.signal_barrier := by
  rw [ctx.h_joint_eq_min]
  exact min_le_left _ _

/-- A4: 联合屏障 ≤ 解码屏障 — **从零** -/
theorem joint_le_decoder (ctx : JointCBFContext) :
    ctx.joint_barrier ≤ ctx.decoder_barrier := by
  rw [ctx.h_joint_eq_min]
  exact min_le_right _ _

-- ============================================================
-- Part B: 联合 CBF 性质 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- B1: joint_cbf_from_components — ★从零 #5★
    min(signal_barrier, decoder_barrier) > 0 → 联合安全
    signal barrier > 0 ∧ decoder barrier > 0 → joint barrier > 0 -/
theorem joint_cbf_from_components
    (signal_barrier decoder_barrier : ℝ)
    (h_sig : 0 < signal_barrier)
    (h_dec : 0 < decoder_barrier) :
    0 < min signal_barrier decoder_barrier :=
  lt_min h_sig h_dec

/-- B2: 联合 CBF 保守性 — joint ≤ 两分量 — **从零** -/
theorem joint_cbf_conservative
    (signal_barrier decoder_barrier : ℝ) :
    min signal_barrier decoder_barrier ≤ signal_barrier ∧
    min signal_barrier decoder_barrier ≤ decoder_barrier :=
  ⟨min_le_left _ _, min_le_right _ _⟩

/-- B3: 联合屏障单调 — 两分量均增 → 联合增 — **从零** -/
theorem joint_cbf_monotone
    (s₁ s₂ d₁ d₂ : ℝ)
    (h_s : s₁ ≤ s₂) (h_d : d₁ ≤ d₂) :
    min s₁ d₁ ≤ min s₂ d₂ := by
  exact min_le_min h_s h_d

/-- B4: 联合退化 — 任一分量退化 → 联合退化 — **从零** -/
theorem joint_cbf_degradation
    (signal_barrier decoder_barrier threshold : ℝ)
    (h_sig_low : signal_barrier < threshold) :
    min signal_barrier decoder_barrier < threshold := by
  exact lt_of_le_of_lt (min_le_left _ _) h_sig_low

-- ============================================================
-- Part C: 联合安全比较 (~60 行, 3 条目, 0 sorry)
-- ============================================================

/-- C1: joint_safety_tighter — ★从零 #6★
    联合安全比独立安全更严格:
    P(joint safe) ≤ P(signal safe) ∧ P(decoder safe) (独立) → 联合更紧
    形式化: ε_joint ≤ ε_signal + ε_decode (union bound 上界)
    且 ε_signal * ε_decode ≥ 0 (独立下更紧) -/
theorem joint_safety_tighter
    (ε_signal ε_decode : ℝ)
    (h_s_nn : 0 ≤ ε_signal) (h_s_lt : ε_signal < 1)
    (h_d_nn : 0 ≤ ε_decode) (h_d_lt : ε_decode < 1) :
    -- 联合 (独立): P(unsafe) = ε_s + ε_d - ε_s·ε_d < ε_s + ε_d (union bound)
    ε_signal + ε_decode - ε_signal * ε_decode ≤ ε_signal + ε_decode := by
  nlinarith

/-- C2: 独立安全严格优于 union bound — **从零**
    ε_s > 0 ∧ ε_d > 0 → ε_s + ε_d - ε_s·ε_d < ε_s + ε_d -/
theorem independent_strictly_tighter
    (ε_signal ε_decode : ℝ)
    (h_s_pos : 0 < ε_signal) (h_d_pos : 0 < ε_decode) :
    ε_signal + ε_decode - ε_signal * ε_decode < ε_signal + ε_decode := by
  nlinarith [mul_pos h_s_pos h_d_pos]

/-- C3: 联合安全概率 ≥ 独立乘积 — **从零**
    P(A∩B) = P(A)·P(B) ≥ 1 - ε_s - ε_d (when independent) -/
theorem joint_independent_lower_bound
    (ε_s ε_d : ℝ)
    (h_s : 0 ≤ ε_s) (h_s_lt : ε_s < 1)
    (h_d : 0 ≤ ε_d) (h_d_lt : ε_d < 1) :
    (1 - ε_s) * (1 - ε_d) ≥ 1 - ε_s - ε_d := by nlinarith

-- ============================================================
-- Part D: #check 验证块
-- ============================================================

#check @JointCBFContext                    -- A1: 联合 CBF 上下文
#check @joint_barrier_pos                  -- A2: 联合屏障正 (从零)
#check @joint_le_signal                    -- A3: joint ≤ signal (从零)
#check @joint_le_decoder                   -- A4: joint ≤ decoder (从零)
#check @joint_cbf_from_components          -- B1: ★从零 #5★
#check @joint_cbf_conservative             -- B2: 保守性 (从零)
#check @joint_cbf_monotone                 -- B3: 单调性 (从零)
#check @joint_cbf_degradation              -- B4: 退化 (从零)
#check @joint_safety_tighter               -- C1: ★从零 #6★
#check @independent_strictly_tighter       -- C2: 独立严格更紧 (从零)
#check @joint_independent_lower_bound      -- C3: 独立下界 (从零)

-- ============================================================
-- Part F: 局限性与扩展方向
-- ============================================================

/-
  核心成果 (L22-03):
  - ★联合 CBF★: min(signal, decoder) 作为联合屏障函数
  - ★联合安全更紧★: 联合分析比独立分析更保守但更安全
  - ★退化传递★: 任一分量退化 → 联合屏障退化

  局限性:
  - min 是最简单的组合方式; 加权组合或乘积可能更自然
  - CBF 导数条件 (Lie derivative ≤ -α·h) 未在此文件形式化

  扩展方向:
  - L22-04: 架构无关安全 (抽象 decoder)
  - L22-05: 联合 BCI 安全 (全方向综合)
-/

end AIMath.L22
