# L10 Spec: 验证计算 + 分布/CFC/混合扩展

> **版本**: 1.0 | **日期**: 2026-03-14 | **前置**: G9 PASS
> **动机**: R0.1 论文产出优先 → P1 验证计算 (NC Fig 3-4) 先行; P2 扩展层与 NC 仿真并行
> **架构**: 4 文件, ~1400 行, ~76 条目, ≤10 sorry

---

## 1. 文件结构

| 文件 | 主题 | 预估 | sorry 目标 | import |
|------|------|------|-----------|--------|
| L10-01 `VerifiedComputation.lean` | 区间算术 + MC + EM 误差界 | ~350行, ~22条目 | ≤3 | L8, L7, L9-03, Mathlib |
| L10-02 `SafetyValidation.lean` | 安全框架数值实例化 | ~250行, ~14条目 | ≤2 | L10-01, L7, L9-03, L8 |
| L10-03 `DistributionCalculus.lean` | Schwartz + 分布 + CFC | ~450行, ~22条目 | ≤3 | L9-01, L5, Mathlib |
| L10-04 `SpectralGapMixing.lean` | 混合性 + 谱间隙 + MCMC | ~350行, ~18条目 | ≤2 | L9-02, L10-01/02/03, Mathlib |

**总计**: ~1400行, ~76条目, ≤10 sorry (全项目 ≤24)

---

## 2. 输入约束表

| 约束 | 值 | 来源 |
|------|-----|------|
| sorry 总预算 | ≤10 (L10), ≤24 (全项目) | R14.7 |
| 核心从零定理 | 14 个, 禁止 sorry | R14.6 |
| 区间算术 | 自定义 IntervalR structure | R14.1 |
| MC 界 | Hoeffding/DKW | R14.1 |
| EM 误差 | 连接 L8 ItoCalculus | R14.1 |
| 分布理论 | 基于 Mathlib SchwartzMap | R14.2 |
| CFC | Mathlib ContinuousFunctionalCalculus API | R14.3 |
| 混合性 | 兼容 Mathlib MeasurePreserving/Ergodic | R14.4 |

---

## 3. L10-01 VerifiedComputation.lean 详细设计

### Part A: 区间算术基础 (5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `IntervalR` | 区间 [lo, hi], lo ≤ hi | structure |
| A2 | `interval_add_soundness` | x ∈ I, y ∈ J → x+y ∈ I+J | **从零** (核心) |
| A3 | `interval_mul_soundness` | x ∈ I, y ∈ J → x*y ∈ I*J | **从零** (核心) |
| A4 | `interval_contains_real` | ∀ x, x ∈ [x,x] | **从零** |
| A5 | `interval_width_nonneg` | hi - lo ≥ 0 | **从零** |

### Part B: 蒙特卡洛置信界 (6 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `hoeffding_inequality` | P(|S̄-μ| ≥ t) ≤ 2exp(-2nt²/(b-a)²) | 声明/sorry |
| B2 | `mc_confidence_bound` | MC 置信区间 | **从零** (核心) |
| B3 | `mc_safety_probability` | P(safe) ≥ 1-δ from MC | **从零** |
| B4 | `dkw_statement` | DKW 不等式声明 | 声明 |
| B5 | `mc_vs_formal_comparison` | MC 误差 vs 形式化精确界 | **从零** (核心) |
| B6 | `sample_complexity` | 达到 ε-δ 精度所需样本数 | **从零** |

### Part C: Euler-Maruyama 误差界 (6 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `EulerMaruyamaStep` | EM 单步结构 | structure |
| C2 | `em_local_error` | 局部截断误差 O(Δt) | **从零** (核心) |
| C3 | `em_strong_error_statement` | 强收敛 O(√Δt) | 声明 |
| C4 | `em_weak_error_statement` | 弱收敛 O(Δt) | 声明 |
| C5 | `em_cbf_consistency` | EM 离散化保持 CBF 安全 | **从零** (核心) |
| C6 | `em_safety_discretization` | 安全阈值离散化误差 | **从零** |

### Part D: NC 论文接口 (5 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `formal_vs_numerical_gap` | 形式化 vs 数值间隙量化 | sorry |
| D2 | `validated_safety_certificate` | 可验证安全证书 | **从零** |
| D3 | `nc_fig3_math_basis` | NC Fig 3 数学基础 | 声明 |
| D4 | `nc_fig4_math_basis` | NC Fig 4 数学基础 | 声明 |
| D5 | `dbs_validated_safety` | DBS 验证安全 | 声明 |

---

## 4. L10-02 SafetyValidation.lean 详细设计

### Part A: 形式化安全界数值实例 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `NumericalSafetyContext` | 数值安全上下文 | structure |
| A2 | `ville_bound_numerical` | Ville 数值界 | **从零** (核心) |
| A3 | `pinsker_bound_numerical` | Pinsker 数值界 | **从零** |
| A4 | `cbf_bound_numerical` | CBF 数值界 | **从零** |

### Part B: SpectralCBF 数值验证 (3 条目, 0-1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `spectral_cbf_numerical` | SpectralCBF 数值实例 | **从零** |
| B2 | `beta_power_interval` | β 频段功率区间 | **从零** |
| B3 | `psd_safety_validated` | PSD 安全验证 | sorry/从零 |

### Part C: DBS 参数安全域验证 (4 条目, 0-1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `shannon_constraint_interval` | Shannon 约束区间 | **从零** (核心) |
| C2 | `power_constraint_interval` | 功率约束区间 | **从零** |
| C3 | `safe_region_validated` | 安全域验证 | **从零** (核心) |
| C4 | `clinical_parameter_check` | 临床参数检查 | **从零** |

### Part D: NC 输出接口 (3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `validated_certificate_export` | 验证证书导出 | 声明 |
| D2 | `oxford_lfp_interface` | Oxford LFP 接口 | 声明 |
| D3 | `ppmi_parameter_interface` | PPMI 参数接口 | 声明 |

---

## 5. L10-03 DistributionCalculus.lean 详细设计

### Part A: Schwartz 空间基础 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `SchwartzContext` | Schwartz 空间上下文 | structure |
| A2 | `schwartz_is_integrable` | Schwartz 函数可积 | **从零** (核心) |
| A3 | `schwartz_fourier_continuous` | Schwartz 函数 Fourier 连续 | **从零** |
| A4 | `schwartz_closed_derivative` | Schwartz 空间对导数封闭 | **从零** |

### Part B: 分布与 Fourier 对偶 (5 条目, ≤2 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `TemperedDistContext` | 缓增分布上下文 | structure |
| B2 | `dirac_distribution` | Dirac δ 分布 | **从零** |
| B3 | `fourier_of_dirac` | δ 的 Fourier = 1 | **从零** (核心) |
| B4 | `distributional_derivative` | 分布导数 | sorry |
| B5 | `parseval_schwartz` | Schwartz 空间 Parseval | sorry |

### Part C: CFC 精华 (5 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `CFCContext` | CFC 上下文 | structure |
| C2 | `cfc_polynomial` | CFC 多项式函数微积分 | **从零** (核心) |
| C3 | `cfc_preserves_positivity` | CFC 保正性 | **从零** (核心) |
| C4 | `spectral_mapping_statement` | 谱映射定理声明 | 声明/sorry |
| C5 | `operator_safety_from_cfc` | CFC → 算子安全 | **从零** (核心) |

### Part D: Sobolev + 跨学科 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `sobolev_norm` | Sobolev 范数定义 | 定义 |
| D2 | `schwartz_subset_sobolev` | S(ℝ) ⊂ H^s | **从零** |
| D3 | `eeg_filtering` | EEG 滤波应用 | 声明 |
| D4 | `pde_weak_solution` | PDE 弱解声明 | 声明 |

### Part E: 统一 + L11 接口 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| E1 | `distribution_fourier_bridge` | 分布-Fourier 桥梁 | 声明 |
| E2 | `cfc_spectral_bridge` | CFC-谱桥梁 | 声明 |
| E3 | `l11_wavelet_if` | L11 小波接口 | 声明 |
| E4 | `l11_operator_if` | L11 算子接口 | 声明 |

---

## 6. L10-04 SpectralGapMixing.lean 详细设计

### Part A: 混合性定义 (5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `MixingContext` | 混合性上下文 | structure |
| A2 | `StrongMixing` | 强混合定义 | 定义 |
| A3 | `WeakMixing` | 弱混合定义 | 定义 |
| A4 | `strong_implies_weak` | 强 → 弱 | **从零** (核心) |
| A5 | `strong_implies_ergodic` | 强 → 遍历 | **从零** (核心) |

### Part B: 谱间隙 (5 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `SpectralGapContext` | 谱间隙上下文 | structure |
| B2 | `spectral_gap_definition` | 谱间隙定义 | 定义 |
| B3 | `spectral_gap_implies_mixing` | 谱间隙 → 混合 | **从零** (核心) |
| B4 | `exponential_mixing_rate` | 指数混合速率 | sorry |
| B5 | `mixing_time_bound` | 混合时间界 | **从零** |

### Part C: MCMC + 安全 (4 条目, ≤1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `MarkovChainContext` | Markov 链上下文 | structure |
| C2 | `stationary_distribution` | 平稳分布定义 | 定义 |
| C3 | `spectral_gap_mixing_time` | 谱间隙 → 混合时间 | sorry |
| C4 | `mcmc_convergence_safety` | MCMC 收敛安全 | **从零** |

### Part D: 俯视性统一 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `ergodic_safety_long_run` | 遍历性 → 长期安全 | **从零** (核心) |
| D2 | `mixing_safety_exponential` | 混合 → 指数安全衰减 | **从零** |
| D3 | `neural_signal_mixing` | 神经信号混合性 | 声明 |
| D4 | `tripartite_unification` | 三方统一 import | 声明 |

---

## 7. 不变量

- 所有 Lean 文件通过 `lake build` (0 errors)
- sorry 数满足各文件预算: L10-01 ≤3, L10-02 ≤2, L10-03 ≤3, L10-04 ≤2
- 核心从零 14 个定理无 sorry
- L10-04 import L10-01/02/03 + L9 (四方统一)
- 全项目 sorry ≤24 (14 现有 + ≤10 L10)

---

## 8. 回退策略树

```
L10-01 VerifiedComputation
├─ 区间乘法复杂 → 分 4 case (lo*lo, lo*hi, hi*lo, hi*hi)
├─ Hoeffding 从零卡住 → 声明式 sorry + 注释消除路径
└─ EM 连接 L8 困难 → 公理化 SDE 步骤 structure

L10-02 SafetyValidation
├─ SpectralCBF 数值实例化 → 构造具体 N + barrier
├─ DBS 参数域复杂 → 分离 Shannon/power 为独立条件
└─ 区间验证困难 → 用 norm_num 具体数值验证

L10-03 DistributionCalculus
├─ Mathlib SchwartzMap 不兼容 → 自定义 structure 包装
├─ CFC API 复杂 → 公理化 structure 声明核心性质
├─ Sobolev 嵌入需大量分析 → 声明式 + 注释
└─ 分布导数 sorry 允许

L10-04 SpectralGapMixing
├─ Mathlib 无 StrongMixing → 从零定义 (兼容 Ergodic)
├─ 谱间隙-混合连接深 → 公理化间隙 + 推论从零
├─ MCMC 收敛需 Markov 半群 → 声明式
└─ 统一过深 → 降为声明 + 注释
```

---

## 9. 后续任务接口

| 接口 | 消费者 |
|------|--------|
| `IntervalR`, `interval_add/mul_soundness` | NC 数值仿真验证 |
| `mc_confidence_bound` | NC Fig 3 MC vs Formal |
| `em_cbf_consistency` | NC Fig 4 EM+CBF |
| `validated_safety_certificate` | NC 论文安全证书 |
| `schwartz_is_integrable` | L11 小波, PDE |
| `cfc_polynomial` | L11 算子代数 |
| `spectral_gap_implies_mixing` | L11 熵理论 |

---

## 10. Sorry 预算明细

| 文件 | 预算 | 分配 |
|------|------|------|
| L10-01 | ≤3 | Hoeffding (B1), EM 强收敛 (C3), formal_vs_numerical_gap (D1) |
| L10-02 | ≤2 | PSD 验证 (B3), spectral_gap_mixing_time 相关 |
| L10-03 | ≤3 | distributional_derivative (B4), parseval_schwartz (B5), spectral_mapping (C4) |
| L10-04 | ≤2 | exponential_mixing_rate (B4), spectral_gap_mixing_time (C3) |
| **L10 总计** | **≤10** | |
| **全项目** | **≤24** | 14 (现有) + 10 (L10) |
