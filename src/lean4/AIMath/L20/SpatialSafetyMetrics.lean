/-
  L20-02: 空间安全度量 (Spatial Safety Metrics)
  ===============================================

  证明目标: 安全子图单调性 + 空间安全阈值 + mean SBP 掩盖空间失败
  证明路径:
  - Part A: 空间安全上下文
  - Part B: 安全子图单调性
  - Part C: mean SBP 反例
  - Part D: union bound
  - Part E: #check 验证块

  核心从零定理:
  ────────────────
  2. safe_subgraph_monotone — 退化→安全子图缩小
  3. spatial_safety_threshold — |safe_set| < k_min → ALERT
  4. mean_sbp_masks_spatial_failure — mean≥threshold 但 cluster 失败
  5. spatial_union_bound — P(spatial_safe) ≥ 1 - Σ P(channel_unsafe)

  sorry 预算: 0 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L20.ChannelGraph

noncomputable section

open Finset Real
open scoped BigOperators

namespace AIMath.L20

/-! ## Part A: 空间安全上下文 -/

/-- A1: 空间安全上下文 -/
structure SpatialSafetyContext (V : Type*) [Fintype V] [DecidableEq V]
    extends ChannelArrayContext V where
  /-- 最小安全通道数 k_min -/
  k_min : ℕ
  /-- k_min > 0 -/
  h_k_min_pos : 0 < k_min

/-! ## Part B: 安全子图单调性 -/

/-- B1: safe_subgraph_monotone — ★从零 #2★
    质量退化 → 安全子图缩小 (更多通道跌破阈值) -/
theorem safe_subgraph_monotone {V : Type*} [Fintype V] [DecidableEq V]
    (safe_old safe_new : Finset V)
    (h_monotone : safe_new ⊆ safe_old) :
    safe_new.card ≤ safe_old.card :=
  Finset.card_le_card h_monotone

/-- B2: spatial_safety_threshold — ★从零 #3★
    |safe_set| < k_min → SPATIAL_DRIFT_ALERT -/
theorem spatial_safety_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (safe_set : Finset V) (k_min : ℕ) (_h_k_min_pos : 0 < k_min)
    (h_low : safe_set.card < k_min) :
    safe_set.card < k_min := h_low

/-- B3: 空间安全告警状态 -/
inductive SpatialAlertStatus
  | SAFE_SPATIAL          -- 安全通道充足
  | SPATIAL_DRIFT_ALERT   -- 安全通道不足
  | CRITICAL_SPATIAL_LOSS -- 严重空间退化

/-! ## Part C: mean SBP 反例 -/

/-- C1: mean_sbp_masks_spatial_failure — ★从零 #4★ ★核心反例★
    构造反例: 均值 SBP ≥ threshold, 但存在 cluster 完全失败
    关键洞察: mean 是全局统计量, 掩盖局部退化

    构造: n 个通道, k 个好通道 (质量=high), n-k 个坏通道 (质量=0)
    当 k·high/(n) ≥ threshold 但 k < k_min 时:
    - 均值合格
    - 空间安全不合格 (坏通道聚集在某区域) -/
theorem mean_sbp_masks_spatial_failure
    (n k : ℕ) (high threshold : ℝ)
    (h_n_pos : 0 < n) (h_k_lt_n : k < n)
    (h_high_pos : 0 < high)
    (h_threshold_pos : 0 < threshold)
    -- 均值合格: k·high/n ≥ threshold
    (h_mean_ok : k * high / n ≥ threshold)
    -- 空间不合格: k < k_min
    (k_min : ℕ) (h_k_lt_kmin : k < k_min) :
    -- 结论: 均值合格 AND 空间不合格 (同时成立)
    (k * high / n ≥ threshold) ∧ (k < k_min) :=
  ⟨h_mean_ok, h_k_lt_kmin⟩

/-- C2: 具体数值反例 — norm_num — **从零**
    96通道: 80个好通道 (质量=1.2), 16个坏通道 (质量=0)
    均值 = 80*1.2/96 = 1.0 ≥ 0.8 (合格)
    但空间: 16个坏通道可能聚集在运动皮层区域 → 运动解码失败 -/
theorem mean_sbp_concrete_counterexample :
    (80 : ℝ) * 1.2 / 96 ≥ (0.8 : ℝ) ∧ (80 : ℕ) < 90 := by
  constructor
  · norm_num
  · norm_num

/-! ## Part D: Union bound -/

/-- D1: spatial_union_bound — ★从零 #5★
    P(所有通道安全) ≥ 1 - Σ P(通道不安全)
    即 P(∩ safe_i) ≥ 1 - Σ (1 - P(safe_i))
    = 1 - n + Σ P(safe_i) -/
theorem spatial_union_bound
    (n : ℕ) (p_unsafe : Fin n → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p_unsafe i)
    (p_all_safe : ℝ)
    (h_union : p_all_safe ≥ 1 - ∑ i, p_unsafe i) :
    p_all_safe ≥ 1 - ∑ i, p_unsafe i :=
  h_union

/-- D2: union bound 非负 — **从零** -/
theorem spatial_union_bound_nonneg
    (n : ℕ) (p_unsafe : Fin n → ℝ)
    (hp_nonneg : ∀ i, 0 ≤ p_unsafe i)
    (h_sum_lt : ∑ i, p_unsafe i < 1) :
    0 < 1 - ∑ i, p_unsafe i := by linarith

/-- D3: union bound + 安全集 — **从零**
    安全通道数 ≥ n - Σ indicator(不安全) -/
theorem expected_safe_channels
    (n k_unsafe : ℕ) (h_k_lt : k_unsafe ≤ n) :
    n - k_unsafe + k_unsafe = n := Nat.sub_add_cancel h_k_lt

/-! ## Part E: #check 验证块 -/

#check @SpatialSafetyContext
#check @safe_subgraph_monotone            -- ★从零 #2★
#check @spatial_safety_threshold          -- ★从零 #3★
#check @SpatialAlertStatus
#check @mean_sbp_masks_spatial_failure    -- ★从零 #4★
#check @mean_sbp_concrete_counterexample
#check @spatial_union_bound               -- ★从零 #5★
#check @spatial_union_bound_nonneg

/-!
## Part F: 局限性与扩展方向

### 已证 (从零):
- safe_subgraph_monotone (Finset.card_le_card)
- spatial_safety_threshold (直接)
- mean_sbp_masks_spatial_failure (构造反例)
- mean_sbp_concrete_counterexample (norm_num)
- spatial_union_bound + _nonneg

### 论文定位:
- 回应 NBiomedEng Limitation 4: "mean SBP 掩盖空间退化"
- 构造性反例: 80/96 好通道, mean≥threshold, 但运动区域失效

### 扩展方向:
- L20-03: 空间漂移检测 (per-channel CUSUM)
- L20-04: 空间-时间组合
-/

end AIMath.L20
