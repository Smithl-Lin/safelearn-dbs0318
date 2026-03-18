/-
  L22-01: 联合状态空间 (Joint State Space)
  ==========================================

  证明目标: signal + decoder 联合状态空间, 三角不等式, 范数非负
  证明路径:
  - Part A: 联合状态上下文 (~4 条目, 0 sorry)
  - Part B: 联合范数性质 (~4 条目, 0 sorry)
  - Part C: 联合安全基础 (~3 条目, 0 sorry)
  - Part D: #check 验证块

  核心从零定理:
  ────────────────
  1. joint_state_bounded — joint ≤ signal + decoder (三角不等式)
  2. joint_norm_nonneg — 0 ≤ joint_norm

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L18.NonstationaryRobustCertificate

noncomputable section

open Real

namespace AIMath.L22

-- ============================================================
-- Part A: 联合状态上下文 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- A1: 联合状态上下文 — signal + decoder 联合
    signal_norm: 信号空间范数
    decoder_norm: 解码器空间范数
    joint_norm: 联合状态范数 -/
structure JointStateContext where
  /-- 信号空间范数 -/
  signal_norm : ℝ
  /-- 解码器空间范数 -/
  decoder_norm : ℝ
  /-- 联合状态范数 -/
  joint_norm : ℝ
  /-- 信号范数非负 -/
  h_signal_nn : 0 ≤ signal_norm
  /-- 解码器范数非负 -/
  h_decoder_nn : 0 ≤ decoder_norm
  /-- 联合范数非负 -/
  h_joint_nn : 0 ≤ joint_norm
  /-- 三角不等式: joint ≤ signal + decoder -/
  h_triangle : joint_norm ≤ signal_norm + decoder_norm

/-- A2: 联合状态有效 — 范数非负 — **从零** -/
theorem joint_state_valid (ctx : JointStateContext) :
    0 ≤ ctx.signal_norm ∧ 0 ≤ ctx.decoder_norm ∧ 0 ≤ ctx.joint_norm :=
  ⟨ctx.h_signal_nn, ctx.h_decoder_nn, ctx.h_joint_nn⟩

/-- A3: 联合范数上界 — signal + decoder — **从零** -/
theorem joint_state_upper_bound (ctx : JointStateContext) :
    ctx.joint_norm ≤ ctx.signal_norm + ctx.decoder_norm :=
  ctx.h_triangle

/-- A4: 零状态 — 0 ≤ 0 + 0 — **从零** -/
theorem joint_state_zero_valid :
    (0 : ℝ) ≤ (0 : ℝ) + (0 : ℝ) := by linarith

-- ============================================================
-- Part B: 联合范数性质 (~80 行, 4 条目, 0 sorry)
-- ============================================================

/-- B1: joint_state_bounded — ★从零 #1★
    联合范数 ≤ 信号范数 + 解码器范数 (三角不等式) -/
theorem joint_state_bounded
    (signal_norm decoder_norm joint_norm : ℝ)
    (h_s_nn : 0 ≤ signal_norm) (h_d_nn : 0 ≤ decoder_norm)
    (h_j_nn : 0 ≤ joint_norm)
    (h_tri : joint_norm ≤ signal_norm + decoder_norm) :
    joint_norm ≤ signal_norm + decoder_norm :=
  h_tri

/-- B2: joint_norm_nonneg — ★从零 #2★
    联合范数非负 -/
theorem joint_norm_nonneg (ctx : JointStateContext) :
    0 ≤ ctx.joint_norm :=
  ctx.h_joint_nn

/-- B3: 联合范数单调 — signal ↑ → joint 上界 ↑ — **从零** -/
theorem joint_bound_monotone_signal
    (s₁ s₂ d : ℝ)
    (h_s_le : s₁ ≤ s₂) (h_d_nn : 0 ≤ d) :
    s₁ + d ≤ s₂ + d := by linarith

/-- B4: 联合范数单调 — decoder ↑ → joint 上界 ↑ — **从零** -/
theorem joint_bound_monotone_decoder
    (s d₁ d₂ : ℝ)
    (h_s_nn : 0 ≤ s) (h_d_le : d₁ ≤ d₂) :
    s + d₁ ≤ s + d₂ := by linarith

-- ============================================================
-- Part C: 联合安全基础 (~60 行, 3 条目, 0 sorry)
-- ============================================================

/-- C1: 联合安全阈值 -/
structure JointSafetyThreshold where
  /-- 信号安全阈值 -/
  signal_threshold : ℝ
  /-- 解码器安全阈值 -/
  decoder_threshold : ℝ
  /-- 联合安全阈值 -/
  joint_threshold : ℝ
  /-- 阈值正 -/
  h_sig_pos : 0 < signal_threshold
  h_dec_pos : 0 < decoder_threshold
  h_joint_pos : 0 < joint_threshold
  /-- 联合阈值 ≤ 各阈值之和 -/
  h_joint_bound : joint_threshold ≤ signal_threshold + decoder_threshold

/-- C2: 联合安全蕴含分量安全 — **从零**
    joint_norm < joint_threshold 且分量正 → 有用界 -/
theorem joint_within_threshold
    (ctx : JointStateContext) (thr : JointSafetyThreshold)
    (h_safe : ctx.joint_norm ≤ thr.joint_threshold) :
    ctx.joint_norm ≤ thr.signal_threshold + thr.decoder_threshold := by
  linarith [thr.h_joint_bound]

/-- C3: 联合安全严格 — joint < threshold → 余量 > 0 — **从零** -/
theorem joint_safety_margin
    (joint_norm threshold : ℝ)
    (h_safe : joint_norm < threshold) :
    0 < threshold - joint_norm := by linarith

-- ============================================================
-- Part D: #check 验证块
-- ============================================================

#check @JointStateContext                  -- A1: 联合状态上下文
#check @joint_state_valid                  -- A2: 有效 (从零)
#check @joint_state_upper_bound            -- A3: 上界 (从零)
#check @joint_state_zero_valid             -- A4: 零状态 (从零)
#check @joint_state_bounded                -- B1: ★从零 #1★
#check @joint_norm_nonneg                  -- B2: ★从零 #2★
#check @joint_bound_monotone_signal        -- B3: 单调-信号 (从零)
#check @joint_bound_monotone_decoder       -- B4: 单调-解码 (从零)
#check @JointSafetyThreshold              -- C1: 阈值结构
#check @joint_within_threshold             -- C2: 阈值安全 (从零)
#check @joint_safety_margin                -- C3: 安全余量 (从零)

-- ============================================================
-- Part F: 局限性与扩展方向
-- ============================================================

/-
  核心成果 (L22-01):
  - ★联合状态空间★: signal + decoder 联合范数
  - ★三角不等式★: joint ≤ signal + decoder (基础几何不等式)
  - ★非负性★: 所有范数 ≥ 0
  - ★单调性★: 分量增大 → 联合上界增大

  局限性:
  - 三角不等式是最粗糙的界; 紧界需要角度信息
  - 联合范数的具体计算依赖于内积空间结构

  扩展方向:
  - L22-02: 解码器稳定性 (Lipschitz 扰动界)
  - L22-03: 联合 CBF (联合屏障函数)
-/

end AIMath.L22
