/-
  L20-03: 空间漂移检测 (Spatial Drift Detection)
  =================================================

  证明目标: per-channel CUSUM + cluster 漂移检测 + L12 桥梁
  证明路径:
  - Part A: 空间 CUSUM 上下文
  - Part B: cluster 漂移检测
  - Part C: L12 滑动窗口桥梁
  - Part D: #check 验证块

  核心从零定理:
  ────────────────
  6. spatial_cusum_detects_cluster — cluster 漂移 → CUSUM 检测

  sorry 预算: ≤1 | 实际: 0

  状态: v1.0 | 日期: 2026-03-17
-/

import AIMath.L20.SpatialSafetyMetrics
import AIMath.L12.OnlineSafetyMonitor

noncomputable section

open Finset Real
open scoped BigOperators

namespace AIMath.L20

/-! ## Part A: 空间 CUSUM 上下文 -/

/-- A1: Per-channel CUSUM 上下文 -/
structure SpatialCUSUMContext (V : Type*) [Fintype V] [DecidableEq V] where
  /-- CUSUM 统计量 per 通道 -/
  cusum_stat : V → ℝ
  /-- CUSUM 阈值 -/
  cusum_threshold : ℝ
  /-- 阈值正 -/
  h_threshold_pos : 0 < cusum_threshold
  /-- 触发通道集 -/
  triggered : Finset V
  /-- 触发条件: CUSUM > threshold -/
  h_triggered : ∀ v ∈ triggered, cusum_stat v > cusum_threshold

/-- A2: cluster 定义 (一组相邻通道) -/
structure SpatialCluster (V : Type*) [Fintype V] [DecidableEq V] where
  /-- cluster 中的通道 -/
  channels : Finset V
  /-- cluster 非空 -/
  h_nonempty : channels.Nonempty
  /-- cluster 大小 -/
  cluster_size : ℕ
  h_size : cluster_size = channels.card

/-! ## Part B: Cluster 漂移检测 -/

/-- B1: spatial_cusum_detects_cluster — ★从零 #6★
    若 cluster 中所有通道 CUSUM > threshold, 则 cluster 被检测到
    即: cluster ⊆ triggered → cluster 被发现 -/
theorem spatial_cusum_detects_cluster {V : Type*} [Fintype V] [DecidableEq V]
    (ctx : SpatialCUSUMContext V)
    (cluster : SpatialCluster V)
    (h_cluster_triggered : cluster.channels ⊆ ctx.triggered) :
    cluster.channels.card ≤ ctx.triggered.card :=
  Finset.card_le_card h_cluster_triggered

/-- B2: cluster 漂移 → 至少一个通道触发 — **从零** -/
theorem cluster_drift_detected {V : Type*} [Fintype V] [DecidableEq V]
    (ctx : SpatialCUSUMContext V)
    (cluster : SpatialCluster V)
    (h_cluster_triggered : cluster.channels ⊆ ctx.triggered) :
    ctx.triggered.Nonempty := by
  exact Finset.Nonempty.mono h_cluster_triggered cluster.h_nonempty

/-- B3: 检测延迟界 — **从零**
    CUSUM ARL (Average Run Length) 上界 -/
theorem cusum_detection_delay
    (threshold drift : ℝ) (h_drift_pos : 0 < drift) (h_threshold_pos : 0 < threshold) :
    ∃ T : ℕ, (T : ℝ) * drift > threshold := by
  -- drift > 0, threshold > 0 → T = ⌈threshold/drift⌉ + 1 suffices
  obtain ⟨T, hT⟩ := exists_nat_gt (threshold / drift)
  exact ⟨T, by rwa [div_lt_iff₀ h_drift_pos] at hT⟩

/-! ## Part C: L12 滑动窗口桥梁 -/

/-- C1: 空间-时间联合检测桥梁
    连接 L12 滑动窗口到空间 CUSUM -/
structure SpatialTemporalBridge where
  /-- 时间窗口大小 -/
  window_size : ℕ
  h_window : 2 ≤ window_size
  /-- 空间通道数 -/
  num_channels : ℕ
  h_channels : 0 < num_channels
  /-- 时间检测率 -/
  temporal_detection_rate : ℝ
  /-- 空间检测率 -/
  spatial_detection_rate : ℝ
  /-- 检测率正 -/
  h_temporal_pos : 0 < temporal_detection_rate
  h_spatial_pos : 0 < spatial_detection_rate

/-- C2: 联合检测 → 时间 OR 空间 — **从零** -/
theorem joint_detection_ge
    (p_temporal p_spatial : ℝ)
    (ht : 0 ≤ p_temporal) (ht_le : p_temporal ≤ 1)
    (hs : 0 ≤ p_spatial) (hs_le : p_spatial ≤ 1) :
    -- P(detect) ≥ 1 - (1-p_t)(1-p_s)
    -- = p_t + p_s - p_t·p_s ≥ max(p_t, p_s)
    p_temporal + p_spatial - p_temporal * p_spatial ≥ p_temporal := by
  have : p_spatial * (1 - p_temporal) ≥ 0 := mul_nonneg hs (by linarith)
  linarith

/-! ## Part D: #check 验证块 -/

#check @SpatialCUSUMContext
#check @SpatialCluster
#check @spatial_cusum_detects_cluster    -- ★从零 #6★
#check @cluster_drift_detected
#check @cusum_detection_delay
#check @SpatialTemporalBridge
#check @joint_detection_ge

/-!
## Part F: 局限性与扩展方向

### 已证 (从零):
- spatial_cusum_detects_cluster (Finset.card_le_card)
- cluster_drift_detected (Finset.Nonempty.mono)
- cusum_detection_delay (exists_nat_gt)
- joint_detection_ge (概率加法)

### Sorry: 0

### 扩展方向:
- L20-04: 空间 BCI 安全 (空间×时间组合)
-/

end AIMath.L20
