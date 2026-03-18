# L11 Spec: 小波分析 + 算子半群 + 熵理论 + 调和综合 (调整版)

**版本**: 1.1 | **日期**: 2026-03-14 | **前置**: G10 PASS
**执行时机**: NC v3 提交后
**原则**: 数学深度优先 (R0.1), sorry 预算现实化, 核心从零精选

---

## 调整摘要 (vs v1.0 原方案)

| 项目 | 原方案 | 调整后 | 理由 |
|------|--------|--------|------|
| 核心从零 | 14 个 | **10 个** | 去掉 Mathlib 依赖过重的 4 个 |
| L11-01 重点 | MRA + CWT/DWT 全覆盖 | **MRA 公理 + Haar 正交性** | CWT/DWT 降级为声明式 |
| L11-02 Hille-Yosida | 从零 | **sorry (声明式)** | 完整证明不现实 |
| L11-02 Stone | 从零 | **sorry (声明式)** | 需谱测度 Mathlib 不支持 |
| L11-03 entropy_nonneg | 禁止 sorry | **尽力从零, 允许回退** | 依赖 negMulLog 是否在 Mathlib |
| L11-04 测不准原理 | 从零 | **依赖 L9-01 D4 状态** | D4 是 sorry → 测不准也 sorry |
| 总 sorry 预算 | ≤10 | **≤10 不变** | |
| 全项目 sorry | ≤33 | **≤33** | 23 (现有) + 10 (L11) |

---

## 架构

| 文件 | 主题 | 预估 | sorry 目标 | import |
|------|------|------|-----------|--------|
| L11-01 `WaveletAnalysis.lean` | MRA 公理 + Haar 正交性 + 时频声明 | ~450行, ~20条目 | ≤3 | L9-01, L10-03, Mathlib |
| L11-02 `OperatorSemigroups.lean` | 压缩半群 + 预解式 + HY/Stone 声明 | ~450行, ~20条目 | ≤3 | L9-02, L10-03, Mathlib |
| L11-03 `EntropyTheory.lean` | Shannon 熵 + KS 熵 + 次可加性 | ~450行, ~18条目 | ≤2 | L9-02, L10-04, Mathlib |
| L11-04 `HarmonicSynthesis.lean` | 三方综合 + 测不准原理 + 俯视 | ~450行, ~18条目 | ≤2 | L11-01/02/03, L9, L10, Mathlib |

**总计**: ~1800行, ~76条目, ≤10 sorry (全项目 ≤33)

---

## 输入约束表

| 约束 | 值 | 来源 |
|------|-----|------|
| sorry 总预算 | ≤10 (L11), ≤33 (全项目) | R15.7 |
| 核心从零定理 | 10 个 (含 1 个"尽力从零") | R15.6 |
| 小波基础 | 基于 Mathlib `InnerProductSpace` + L9-01 Fourier | R15.1 |
| 算子半群 | 基于 Mathlib `ContinuousLinearMap` + L9-02 Koopman | R15.2 |
| 熵理论 | 兼容 L10-04 MixingContext + L9-02 Ergodic | R15.3 |
| 综合 | L11-04 import L11-01/02/03 (三方统一) | R15.5 |

---

## L11-01 WaveletAnalysis.lean 详细设计

**聚焦**: MRA 公理化 + Haar 正交性从零 + 时频声明
**降级**: CWT/DWT 计算 → trivial / 声明式

### Part A: MRA 公理结构 (~80行, 5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `MRAContext` | V_n 嵌套闭子空间, ⋃V_n 稠密, ⋂V_n={0}, 缩放兼容 | structure |
| A2 | `mra_nested` | V_n ⊂ V_{n+1} (嵌套性验证) | **从零** (核心) |
| A3 | `mra_density` | ⋃ V_j 在 L² 中稠密 (完备性) | 定义 (公理字段) |
| A4 | `mra_separation` | ⋂ V_j = {0} (分离性) | 定义 (公理字段) |
| A5 | `mra_scaling` | f ∈ V_j ↔ f(2·) ∈ V_{j+1} (缩放不变) | 定义 (公理字段) |

### Part B: Haar 小波 (~80行, 5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `HaarContext` | Haar 小波上下文 (区间 [0,1]) | structure |
| B2 | `haar_scaling` | φ(x) = 1_{[0,1)}(x) 缩放函数 | 定义 |
| B3 | `haar_wavelet` | ψ(x) = 1_{[0,1/2)} - 1_{[1/2,1)} | 定义 |
| B4 | `haar_orthonormality` | ⟪ψ_{j,k}, ψ_{j',k'}⟫ = δ_{jj'}δ_{kk'} | **从零** (核心) |
| B5 | `haar_in_L2` | Haar 函数属于 L² | **从零** (核心) |

**Haar 正交性证明策略**:
```
-- Haar ψ_{j,k}(x) = 2^{j/2} ψ(2^j x - k)
-- Case 1: j = j', k ≠ k' → 支撑集不交 → 积分 = 0
-- Case 2: j ≠ j' (WLOG j < j') → ψ_{j,k} 在 ψ_{j',k'} 的支撑上为常数
--          → ∫ c · ψ_{j',k'} = c · 0 = 0 (ψ 零均值)
-- Lean 实现: 用 Finset.sum 离散化 + indicator 函数
```

### Part C: 小波变换声明 (~80行, 4 条目, ≤2 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `WaveletTransformContext` | CWT 上下文 (母小波 + 可容许条件) | structure |
| C2 | `wavelet_transform_def` | W_ψ f(a,b) = ∫ f(t) ψ*((t-b)/a) dt/√a | 定义 (trivial) |
| C3 | `admissibility_condition` | ∫|ψ̂(ξ)|²/|ξ| dξ < ∞ | sorry (需 Fourier 精细估计) |
| C4 | `reconstruction_formula` | Calderon 再生公式 | sorry (深度分析) |

### Part D: 时频局部化 (~70行, 3 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `time_freq_resolution` | 时频分辨率定义 (Δt, Δω) | 定义 |
| D2 | `uncertainty_bound_statement` | Δt·Δω ≥ 1/2 声明 | 依赖 L9-01 D4 |
| D3 | `wavelet_vs_fourier_resolution` | 小波 vs Fourier 分辨率对比 | 声明 |

### Part E: 跨学科 + 接口 (~60行, 3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| E1 | `beta_burst_scalogram` | β burst → 小波 scalogram 概念连接 | 声明 |
| E2 | `eeg_wavelet_denoising` | EEG 小波去噪声明 | 声明 |
| E3 | `l12_wavelet_interface` | L12 Daubechies 小波接口 | 声明 |

---

## L11-02 OperatorSemigroups.lean 详细设计

**聚焦**: 压缩半群 + 预解恒等式从零 + Hille-Yosida/Stone 声明式
**降级**: Hille-Yosida 完整证明 → sorry, Stone 定理 → sorry

### Part A: C₀ 半群定义 (~80行, 5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `SemigroupContext` | T(0)=I, T(s+t)=T(s)T(t), 强连续, 指数增长界 | structure |
| A2 | `semigroup_composition` | T(t+s) = T(t)∘T(s) | 定义 (公理字段) |
| A3 | `semigroup_identity` | T(0) = I | 定义 (公理字段) |
| A4 | `semigroup_strong_continuity` | lim_{t→0} T(t)x = x | 定义 (公理字段) |
| A5 | `semigroup_growth_bound` | ‖T(t)‖ ≤ M·e^{ωt} | 定义 (公理字段) |

### Part B: 生成元 + 预解式 (~80行, 5 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `generator_def` | A x = lim_{t→0} (T(t)x - x)/t | 定义 |
| B2 | `resolvent_def` | R(λ,A) = (λI - A)⁻¹ | 定义 |
| B3 | `resolvent_identity` | R(λ)-R(μ) = (μ-λ)R(λ)R(μ) | **从零** (核心) |
| B4 | `resolvent_bound` | ‖R(λ)‖ ≤ 1/(λ-ω) | sorry (精细范数估计) |
| B5 | `resolvent_commutes` | R(λ)R(μ) = R(μ)R(λ) | **从零** (由 B3 推导) |

**预解恒等式证明策略**:
```
-- R(λ) = (λI - A)⁻¹
-- R(λ) - R(μ) = (λI-A)⁻¹[(μI-A) - (λI-A)](μI-A)⁻¹
-- = (λI-A)⁻¹(μ-λ)I(μI-A)⁻¹
-- = (μ-λ) R(λ)R(μ)
-- Lean: 用 ContinuousLinearMap + IsInverse 假设字段
```

### Part C: 压缩半群 (~80行, 4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `ContractionSemigroupContext` | 压缩半群: ‖T(t)‖ ≤ 1 | structure (extends A1) |
| C2 | `contraction_semigroup_norm` | ‖T(t)x‖ ≤ ‖x‖ for all t ≥ 0 | **从零** (核心) |
| C3 | `generator_dissipative` | ⟪Ax, x⟫ ≤ 0 for contraction generator | **从零** (核心) |
| C4 | `contraction_orbit_bounded` | ‖T(t)x‖ 单调不增 | **从零** |

### Part D: Hille-Yosida + Stone 声明 (~80行, 3 条目, 2 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `hille_yosida_statement` | H-Y 条件 ↔ ∃ C₀-半群 | sorry (需 Yosida 逼近) |
| D2 | `stone_theorem_statement` | iA 自伴 → T(t) = e^{itA} 酉群 | sorry (需谱测度) |
| D3 | `heat_semigroup_connection` | A = Δ → T(t) = e^{tΔ} 连接 L9-01 | **从零** (声明式连接) |

### Part E: 连接 + 接口 (~60行, 3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| E1 | `koopman_is_semigroup` | Koopman {U^n} 是离散半群 (连接 L9-02) | **从零** |
| E2 | `sde_generator_connection` | SDE 生成元 = 半群生成元桥梁 | 声明 |
| E3 | `l12_semigroup_interface` | L12 非线性半群/随机 PDE 接口 | 声明 |

---

## L11-03 EntropyTheory.lean 详细设计

**聚焦**: Shannon 分区熵 + KS 熵定义 + 次可加性从零
**调整**: entropy_nonneg 尽力从零 (搜索 Mathlib negMulLog)

### Part A: 可测分区 + Shannon 熵 (~90行, 5 条目, 0-1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `MeasurablePartition` | 有限可测分区 {A_1,...,A_n} | structure |
| A2 | `partition_prob` | p_i = μ(A_i), Σp_i = 1 | 定义 |
| A3 | `partition_entropy` | H(α) = -Σ p_i log p_i | 定义 |
| A4 | `entropy_nonneg` | H(α) ≥ 0 | **尽力从零** (核心, 允许回退) |
| A5 | `entropy_trivial` | H(trivial) = 0 | **从零** |

**entropy_nonneg 策略 (三条路径)**:
```
-- 路径 1 (首选): 搜索 Mathlib negMulLog
grep -r "negMulLog" .lake/packages/mathlib/
-- 如果存在 negMulLog_nonneg → H = Σ negMulLog(p_i) ≥ 0

-- 路径 2 (手动): -x log x ≥ 0 on [0,1]
-- x = 0 → 0; x = 1 → 0; 0 < x < 1 → log x < 0 → -x*log x > 0
-- Lean: Real.log_neg (h : x < 1) + mul_neg_of_pos_of_neg

-- 路径 3 (最终回退): sorry + 注释证明策略
```

### Part B: 条件熵 + 互信息 (~70行, 4 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `join_partition` | α ∨ β = {A_i ∩ B_j} 联合分区 | 定义 |
| B2 | `conditional_entropy` | H(α|β) = H(α∨β) - H(β) | 定义 |
| B3 | `conditional_entropy_nonneg` | H(α|β) ≥ 0 | **从零** (核心) |
| B4 | `entropy_subadditivity` | H(α∨β) ≤ H(α) + H(β) | **从零** (核心) |

**entropy_subadditivity 策略**:
```
-- 等价于 D_KL(P_{XY} || P_X ⊗ P_Y) ≥ 0
-- 连接 L7 Pinsker! 或直接用 Jensen (log 凹)
-- Lean: Finset.sum + log_sum_le (如果 Mathlib 有)
```

### Part C: Kolmogorov-Sinai 熵 (~100行, 4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `iterated_partition` | α_n = α ∨ T⁻¹α ∨ ... ∨ T^{-(n-1)}α | 定义 |
| C2 | `dynamical_entropy_rate` | h(T,α) = lim (1/n) H(α_n) | 定义 |
| C3 | `entropy_rate_exists` | 极限存在 (次可加性) | **从零** (核心) |
| C4 | `ks_entropy` | h(T) = sup_α h(T,α) | 定义 |

**entropy_rate_exists 策略**:
```
-- H(α_{m+n}) ≤ H(α_m) + H(α_n) (次可加性)
-- 由 entropy_subadditivity 推导
-- Fekete 引理: 次可加列 a_n/n → inf a_n/n
-- Lean: 若 Mathlib 无 Fekete → 用 liminf ≤ limsup + squeeze
```

### Part D: 变分原理 + 应用 (~70行, 3 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `topological_entropy_def` | h_top(T) 定义 | 定义 |
| D2 | `variational_principle_statement` | h_top(T) = sup_μ h_μ(T) | sorry (需紧性 + 上半连续) |
| D3 | `entropy_mcmc_connection` | 熵 → MCMC 采样复杂度下界 | **从零** |

### Part E: L10-04 连接 + 接口 (~40行, 2 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| E1 | `mixing_entropy_bridge` | 混合 → 正熵 桥梁 (声明) | 声明 |
| E2 | `l12_entropy_interface` | L12 符号动力学/编码理论接口 | 声明 |

---

## L11-04 HarmonicSynthesis.lean 详细设计

**聚焦**: L9 Fourier + L11 三方综合 + 测不准原理 (条件从零)

### Part A: Fourier-小波统一 (~80行, 4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `TimeFreqContext` | 时频分析上下文 (Fourier + 小波双视角) | structure |
| A2 | `fourier_is_wavelet_limit` | Fourier 是极限情形小波 (声明) | 声明 |
| A3 | `mra_to_fourier_bridge` | MRA 缩放函数 → Fourier 基 | **从零** |
| A4 | `short_time_fourier` | STFT 定义 (窗口 Fourier) | 定义 |

### Part B: 半群-谱桥梁 (~80行, 4 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `spectral_gap_semigroup` | 谱间隙 → 半群指数衰减 | **从零** (核心) |
| B2 | `semigroup_mixing_rate` | T(t) 衰减速率 = 谱间隙 | sorry (需谱分解) |
| B3 | `koopman_semigroup_entropy` | Koopman 半群 → K-S 熵界 | **从零** |
| B4 | `ergodic_semigroup_bridge` | 遍历性 + 半群 → 长期平均 | **从零** |

### Part C: 熵-混合统一 (~70行, 4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `positive_entropy_implies_mixing` | h(T) > 0 → T 弱混合 | **从零** (核心) |
| C2 | `entropy_spectral_connection` | 熵 ↔ 谱间隙关系 (声明) | 声明 |
| C3 | `mixing_hierarchy` | 强混合 → 弱混合 → 遍历 → 正熵 (汇总链) | **从零** |
| C4 | `entropy_safety_bound` | 熵 ≤ 阈值 → 系统可预测 → 安全 | **从零** |

### Part D: 测不准原理 (~70行, 3 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `uncertainty_principle` | ‖xf‖·‖ξf̂‖ ≥ ‖f‖²/(4π) | **条件从零** (依赖 L9-01 D4) |
| D2 | `time_freq_tradeoff` | 时频分辨率不可同时精确 | 由 D1 推导 |
| D3 | `gabor_limit` | Gabor 极限 = 高斯窗 | 声明 |

### Part E: 安全综合 + L12 接口 (~60行, 3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| E1 | `wavelet_cbf_connection` | 小波系数 → CBF 安全连接 | 声明 |
| E2 | `quadripartite_unification` | L9(Fourier/遍历) × L10(分布/混合) × L11 统一 | 声明 |
| E3 | `l12_interface` | L12 方向: 算子代数 / 随机 PDE / Calderón-Zygmund | 声明 |

---

## 核心从零定理汇总 (10 个)

| # | 定理 | 文件 | 确定性 |
|---|------|------|--------|
| 1 | `haar_orthonormality` | L11-01 | **确定** |
| 2 | `mra_nested` | L11-01 | **确定** |
| 3 | `haar_in_L2` | L11-01 | **确定** |
| 4 | `resolvent_identity` | L11-02 | **确定** |
| 5 | `contraction_semigroup_norm` | L11-02 | **确定** |
| 6 | `generator_dissipative` | L11-02 | **确定** |
| 7 | `entropy_nonneg` | L11-03 | **尽力** (依赖 negMulLog) |
| 8 | `conditional_entropy_nonneg` | L11-03 | **确定** (从 #7 推导) |
| 9 | `entropy_subadditivity` | L11-03 | **确定** (Jensen/KL) |
| 10 | `positive_entropy_implies_mixing` | L11-04 | **确定** (从 L10-04) |

**v1.0 删除的 4 个**:
- ~~hille_yosida~~ → sorry (Yosida 逼近过重)
- ~~stone_theorem~~ → sorry (需谱测度)
- ~~entropy_max_uniform~~ → 降级为非核心
- ~~uncertainty_principle~~ → 条件从零 (依赖 L9-01 D4, 不列为"禁止 sorry")

---

## Sorry 预算明细

| 文件 | 预算 | 主要 sorry 候选 |
|------|------|----------------|
| L11-01 WaveletAnalysis | ≤3 | admissibility (C3), reconstruction (C4), uncertainty (D2 if D4 sorry) |
| L11-02 OperatorSemigroups | ≤3 | hille_yosida (D1), stone (D2), resolvent_bound (B4) |
| L11-03 EntropyTheory | ≤2 | entropy_nonneg (A4 回退时), variational_principle (D2) |
| L11-04 HarmonicSynthesis | ≤2 | semigroup_mixing_rate (B2), uncertainty (D1 if D4 sorry) |
| **L11 总计** | **≤10** | |
| **全项目** | **≤33** | 23 + 10 |

---

## 预检查清单 (执行前)

```bash
# 1. 确认 L9-01 D4 fourier_derivative 状态
grep "sorry" src/lean4/AIMath/L9/FourierAnalysis.lean
# 如果 D4 是 sorry → L11-04 测不准原理也将 sorry

# 2. 搜索 Mathlib negMulLog
grep -r "negMulLog" .lake/packages/mathlib/
# 如果存在 → entropy_nonneg 可从零
# 如果不存在 → 准备手动证明 -x log x ≥ 0

# 3. 确认 Mathlib LinearPMap 可用性
grep -r "LinearPMap" .lake/packages/mathlib/Mathlib/LinearAlgebra/
# L11-02 无界算子基础

# 4. 确认 Mathlib ContinuousLinearMap.inverse
grep -r "ContinuousLinearMap" .lake/packages/mathlib/Mathlib/Topology/Algebra/
# L11-02 预解式
```

---

## 跨文件 Import DAG

```
L11-04 HarmonicSynthesis
  ├── L11-01 WaveletAnalysis
  │     ├── L9-01 FourierAnalysis
  │     └── L10-03 DistributionCalculus (l11_wavelet_if)
  ├── L11-02 OperatorSemigroups
  │     ├── L9-02 ErgodicTheory (KoopmanContext)
  │     └── L10-03 DistributionCalculus (l11_operator_if, CFCContext)
  ├── L11-03 EntropyTheory
  │     ├── L9-02 ErgodicTheory (Ergodic, MeasurePreserving)
  │     └── L10-04 SpectralGapMixing (MixingContext, StrongMixing)
  └── L10-04 SpectralGapMixing (SpectralGapContext)
```

无循环: L11-01/02/03 互不依赖, L11-04 依赖 L11-01/02/03。

---

## 回退策略树

### L11-01 WaveletAnalysis
- Haar 正交性卡在积分 → 离散化为 Finset.sum 版本
- MRA 类型问题 → 简化为有限维 (n 级 MRA)
- admissibility 过深 → sorry + 精确声明

### L11-02 OperatorSemigroups
- LinearPMap 不兼容 → 自定义 UnboundedOp structure
- 预解恒等式需要 inverse → 改用 IsInverse 假设字段
- 压缩半群范数估计卡住 → 公理化 norm_le_one 字段

### L11-03 EntropyTheory
- negMulLog 不在 Mathlib → 手动证 -x log x ≥ 0 (路径 2)
- 手动证也卡住 → sorry (回退路径 3)
- Jensen 不等式不在 Mathlib → 用 ConvexOn + sorry
- Fekete 引理不在 Mathlib → sorry entropy_rate_exists

### L11-04 HarmonicSynthesis
- 测不准原理需 D4 → 如果 D4 sorry 则 sorry
- 正熵→混合 推导链过长 → 简化为弱混合声明
- 四文件 import 冲突 → 减少 import, 用声明式引用

---

## G11 Gate 条件

### 必须 (10 项)

| ID | 条件 |
|----|------|
| G11.1 | L11-01/02/03/04 各自 lake build 0 errors |
| G11.2 | haar_orthonormality 0 sorry |
| G11.3 | resolvent_identity 0 sorry |
| G11.4 | contraction_semigroup_norm 0 sorry |
| G11.5 | generator_dissipative 0 sorry |
| G11.6 | conditional_entropy_nonneg 0 sorry |
| G11.7 | entropy_subadditivity 0 sorry |
| G11.8 | positive_entropy_implies_mixing 0 sorry |
| G11.9 | L11 总 sorry ≤10 |
| G11.10 | 全项目 lake build 0 errors |

### 加分 (3 项)

| ID | 条件 |
|----|------|
| G11.11 | entropy_nonneg 从零 (非 sorry) |
| G11.12 | uncertainty_principle 从零 (需 L9-01 D4 可用) |
| G11.13 | 全项目 sorry ≤30 |

---

## 后续任务接口

| 接口 | 消费者 |
|------|--------|
| `HaarContext`, `haar_orthonormality` | L12 Daubechies 小波, 信号处理 |
| `MRAContext`, `mra_nested` | L12 多分辨率分析推广 |
| `SemigroupContext`, `contraction_semigroup_norm` | L12 随机 PDE, 非线性半群 |
| `stone_theorem_statement` | L12 量子力学, 酉群 |
| `ks_entropy`, `entropy_rate_exists` | L12 符号动力学, 编码理论 |
| `uncertainty_principle` | 时频分析, 量子信息 |
| `eeg_wavelet_denoising` | NC 论文 EEG 分析 |
| `spectral_gap_semigroup` | NC 安全证书扩展 |

---

## 执行时间线

```
前置: NC v3 提交后启动

Week 1: P1 核心层
  Day 1-2: L11-01 WaveletAnalysis (MRA + Haar)
  Day 3-4: L11-02 OperatorSemigroups (压缩半群 + 预解式)
  Day 5:   P1 编译验证

Week 2: P2 扩展层
  Day 6-7: L11-03 EntropyTheory (Shannon + KS)
  Day 8-9: L11-04 HarmonicSynthesis (统一层)
  Day 10:  全项目编译 + G11 Gate
```

---

## 不变量

- 所有 Lean 文件通过 `lake build` (0 errors)
- sorry 数满足各文件预算: L11-01 ≤3, L11-02 ≤3, L11-03 ≤2, L11-04 ≤2
- 核心从零 10 个定理无 sorry (含 1 个"尽力从零")
- L11-04 import L11-01/02/03 + L9/L10 (多方统一)
- 全项目 sorry ≤33 (23 现有 + 10 L11)
- 执行顺序: L11-01 → L11-02 → L11-03 → L11-04

---

*L11 调整版 Spec v1.1 | 2026-03-14 | 执行时机: NC v3 提交后*
