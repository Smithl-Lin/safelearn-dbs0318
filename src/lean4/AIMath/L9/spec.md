# L9 Spec: Fourier 分析与遍历理论

> **版本**: 1.0 | **日期**: 2026-03-14 | **前置**: G8 PASS
> **动机**: R0.1 拓展工具边界 — Fourier + 遍历论打开两个全新数学维度
> **Mathlib 支持**: Fourier 14 文件 + 遍历论 8 文件

---

## 1. 文件结构

| 文件 | 主题 | 预估 | sorry 目标 | import |
|------|------|------|-----------|--------|
| L9-01 `FourierAnalysis.lean` | Fourier 变换 + Parseval + 卷积定理 | ~500行, ~25条目 | ≤2 | L5-01, Mathlib.Analysis.Fourier.* |
| L9-02 `ErgodicTheory.lean` | 遍历定理 (von Neumann + Birkhoff) | ~450行, ~22条目 | ≤5 | L5-01, Mathlib.Dynamics.Ergodic.* |
| L9-03 `SpectralApplications.lean` | 谱方法统一框架 | ~350行, ~15条目 | ≤3 | L9-01, L9-02, L5-01, L8-02 |

**总计**: ~1300行, ~62条目, ≤10 sorry (全项目 ≤16)

---

## 2. 输入约束表

| 约束 | 值 | 来源 |
|------|-----|------|
| sorry 总预算 | ≤10 (L9), ≤16 (全项目) | R13.4 |
| 核心从零定理 | Parseval有限维, von Neumann, 卷积, Poincaré | R13.4 (禁止 sorry) |
| Fourier 变换定义 | Mathlib `VectorFourier.fourierIntegral` | R13.1 |
| L² 空间 | `MeasureTheory.Lp 2 μ` | R13.1 |
| 测度保持/遍历性 | Mathlib `MeasurePreserving`/`Ergodic` | R13.2 |
| 类型参数 | `(α : Type*) [MeasurableSpace α] (μ : Measure α)` | R13.3 |

---

## 3. L9-01 FourierAnalysis.lean 详细设计

### Part A: Fourier 变换基础 (5 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `fourier_transform_def` | f̂(ξ) = ∫ f(x) e^{-2πi x·ξ} dx | 引用 Mathlib `VectorFourier.fourierIntegral` |
| A2 | `fourier_transform_linear` | 线性性: (af+bg)^ = af̂+bĝ | **从零** |
| A3 | `fourier_transform_shift` | 时移: f(x-a)^ = e^{-2πiaξ} f̂(ξ) | **从零** |
| A4 | `fourier_transform_scale` | 缩放: f(ax)^ = (1/|a|) f̂(ξ/a) | **从零** |
| A5 | `fourier_l2_connection` | L² 是 InnerProductSpace | 连接 L5-01 |

### Part B: Riemann-Lebesgue 引理 (3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `riemann_lebesgue_core` | 阶梯函数 f̂ → 0 | **从零** |
| B2 | `riemann_lebesgue_lemma` | f ∈ L¹ → f̂(ξ) → 0 as |ξ|→∞ | **从零** |
| B3 | `rl_lemma_consequence` | 推论: L¹ Fourier 变换连续且趋零 | 引用 B2 |

### Part C: Parseval/Plancherel (5 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `parseval_finite` | 有限 Fourier 级数 Parseval: Σ\|cn\|² = (1/T)∫\|f\|² | **从零** (核心) |
| C2 | `inner_product_fourier` | ⟪f, g⟫ = ⟪f̂, ĝ⟫ 有限维 | **从零** (核心) |
| C3 | `plancherel_statement` | ‖f‖_L² = ‖f̂‖_L² | 声明 |
| C4 | `plancherel_isometry` | Fourier 变换是 L² 等距 | Mathlib 辅助 |
| C5 | `parseval_general` | **sorry**: 一般 L² Parseval (需 L¹∩L² 稠密性) | sorry |

### Part D: 卷积定理 + 反演 (5 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `convolution_def` | (f * g)(x) = ∫ f(y)g(x-y) dy | 定义 |
| D2 | `convolution_fourier` | (f * g)^ = f̂ · ĝ | **从零** (用 L5-02 Fubini) |
| D3 | `fourier_inversion_schwartz` | **sorry**: 反演 (需分布理论) | sorry |
| D4 | `fourier_derivative` | f'^ = 2πiξ · f̂ | **从零** |
| D5 | `fourier_pde_connection` | 热方程 Fourier 解 | 声明式 |

### Part E: 例子 (3 条目, 0 sorry)

| ID | 名称 | 内容 |
|----|------|------|
| E1 | `gaussian_fourier` | 高斯 Fourier 变换 = 高斯 |
| E2 | `heat_kernel_example` | 热核例子 |
| E3 | `discrete_fourier_example` | 离散 Fourier 数值例子 |

### Part F: 扩展注释

- **L10 方向**: 分布理论, 小波变换, Calderón-Zygmund
- **跨学科**: 信号处理(FFT)/量子力学(不确定原理)/PDE(Green函数)/AI(频域CNN)/NM3(DBS 130Hz)

---

## 4. L9-02 ErgodicTheory.lean 详细设计

### Part A: 基础定义 (4 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `measure_preserving_def` | μ(T⁻¹A) = μ(A) | 引用 Mathlib `MeasurePreserving` |
| A2 | `ergodic_def` | T⁻¹A = A → μ(A)=0 或 μ(Aᶜ)=0 | 引用 Mathlib `Ergodic` |
| A3 | `ergodic_invariant_function` | f∘T = f a.e. → f = const a.e. | **从零** |
| A4 | `birkhoff_sum_def` | S_n f(x) = Σ_{k=0}^{n-1} f(T^k x) | 定义 |

### Part B: von Neumann 均值遍历 (5 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `koopman_operator` | U: L²→L², Uf = f∘T, 等距性 | **从零** (核心) |
| B2 | `koopman_invariant_subspace` | {f : Uf = f} | **从零** |
| B3 | `orthogonal_projection_fixed` | L² 投影到不变子空间 | 连接 L5-01 |
| B4 | `von_neumann_mean_ergodic` | (1/n)S_n f → Pf in L² | **从零** (核心) |
| B5 | `mean_ergodic_consequence` | **sorry**: 遍历情形 Pf = ∫f dμ | sorry |

### Part C: Birkhoff 个别遍历 (5 条目, 3 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `birkhoff_maximal_lemma` | **sorry**: 极大遍历引理 | sorry |
| C2 | `birkhoff_ae_convergence_bounded` | **sorry**: 有界函数 a.e. 收敛 | sorry |
| C3 | `birkhoff_ergodic_theorem` | **sorry**: (1/n)S_n f → ∫f dμ a.e. | sorry |
| C4 | `birkhoff_from_mean_ergodic` | L²→子列 a.e. 桥梁 | **从零** |
| C5 | `ergodic_theorem_l1` | L¹ 版本声明 | 声明 |

### Part D: 遍历分解 (4 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `ergodic_decomposition_statement` | μ = ∫ μ_x dμ(x) | 声明 |
| D2 | `invariant_measure_exists` | **sorry**: Krylov-Bogolyubov | sorry |
| D3 | `unique_ergodicity_characterization` | 不变测度唯一 ↔ Birkhoff 极限一致 | **从零** |
| D4 | `poincare_recurrence` | Poincaré 回归 | **从零** (用 Mathlib Conservative) |

### Part E: 例子 (2 条目, 0 sorry)

| ID | 名称 | 内容 |
|----|------|------|
| E1 | `irrational_rotation_ergodic` | 无理旋转遍历性 |
| E2 | `bernoulli_shift_ergodic` | 伯努利位移遍历性 |

### Part F: 扩展注释

- **L10 方向**: 混合性, 熵理论(Kolmogorov-Sinai), 多重遍历(Furstenberg)
- **跨学科**: 统计力学(热力学极限)/神经科学(EEG遍历假设)/信息论(信源编码)/AI(MCMC收敛)/NM2(FHN长时间行为)

---

## 5. L9-03 SpectralApplications.lean 详细设计

### Part A: 算子谱与 Fourier 对偶 (3 条目, 0 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| A1 | `fourier_as_spectral` | Fourier 变换 = 平移算子谱分解 | **从零** |
| A2 | `unitary_spectral_connection` | 酉算子谱在单位圆 | 连接 L5-01 |
| A3 | `spectral_radius_fourier` | 谱半径与 Fourier 系数衰减 | **从零** |

### Part B: 遍历的谱证明 (4 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| B1 | `koopman_spectral_decomposition` | Koopman 算子谱分解 | 连接 L5+L9-02 |
| B2 | `mean_ergodic_via_spectrum` | 均值遍历的谱证明 (核心统一) | **从零** |
| B3 | `mixing_spectral_characterization` | **sorry**: 混合性↔谱条件 | sorry |
| B4 | `spectral_gap_convergence_rate` | 谱间隙→收敛速度 | **从零** |

### Part C: 随机过程谱分析 (3 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| C1 | `power_spectral_density` | PSD = Fourier(自相关) | 定义 |
| C2 | `wiener_khinchin_statement` | **sorry**: Wiener-Khinchin 定理 | sorry |
| C3 | `bm_spectral_density` | BM 的 PSD = 1/ω² | 连接 L7-02 |

### Part D: 频域安全分析 (3 条目, 1 sorry)

| ID | 名称 | 内容 | 策略 |
|----|------|------|------|
| D1 | `frequency_domain_safety` | CBF Fourier 变换 | 定义 |
| D2 | `spectral_cbf_connection` | **sorry**: 连续 CBF 频域等价 | sorry |
| D3 | `dbs_frequency_analysis` | DBS 130Hz 例子 (俯视 NM3) | 声明式 |

### Part E: 跨学科统一例子 (2 条目, 0 sorry)

| ID | 名称 | 内容 |
|----|------|------|
| E1 | `spectral_unification_example` | 三方统一示例 |
| E2 | `interdisciplinary_spectral_map` | 跨学科映射总结 |

---

## 6. 不变量

- 所有 Lean 文件通过 `lake build` (0 errors)
- sorry 数满足各文件预算: L9-01 ≤2, L9-02 ≤5, L9-03 ≤3
- 核心从零定理无 sorry: Parseval 有限维 (C1/C2), von Neumann (B4), 卷积 (D2), Poincaré (D4)
- 类型参数一致: `(α : Type*) [MeasurableSpace α] (μ : Measure α)`
- L9-03 import L9-01 + L9-02 + L5-01 (三方统一)

---

## 7. 策略选择原则

| 场景 | 策略 |
|------|------|
| Fourier 变换定义 | Mathlib `VectorFourier.fourierIntegral` (R13.1) |
| L² 内积保持 | 从零构造 Parseval 有限维 (R13.1) |
| 遍历性定义 | Mathlib `MeasurePreserving`/`Ergodic` (R13.2) |
| von Neumann | 利用 L5-01 正交投影 (R13.2) |
| Birkhoff 极大 | sorry 允许, 标注消除路径 (R13.2) |
| 卷积定理 | 从零, 用 L5-02 Fubini (R13.1) |
| 谱统一 | 注释标注: Fourier=平移算子谱, 遍历=Koopman算子谱 (R13.3) |

---

## 8. 回退策略树

```
L9-01 FourierAnalysis
├─ Mathlib Fourier API 可用 → 直接引用 VectorFourier
├─ Mathlib API 不兼容 → 自定义 structure 包装
└─ Parseval 从零卡住 → 降维到有限维 Σ|cn|²

L9-02 ErgodicTheory
├─ Mathlib Ergodic 可用 → 引用 MeasurePreserving + Ergodic
├─ von Neumann 从零卡住 → 使用 Mathlib 辅助引理
├─ Birkhoff sorry 超预算 → 合并为单个 sorry
└─ Poincaré 从零卡住 → 用 Mathlib Conservative.ae_frequently_return

L9-03 SpectralApplications
├─ L5-01 接口匹配 → 直接 import
├─ 类型参数不匹配 → 包装层适配
└─ 统一框架过深 → 降为独立声明 + 注释统一
```

---

## 9. 后续任务接口

| 接口 | 消费者 |
|------|--------|
| `fourier_transform_def` | L10 分布理论, NM3 DBS 频率分析 |
| `parseval_finite` | L10 小波 Parseval |
| `von_neumann_mean_ergodic` | L10 混合性, 遍历论深化 |
| `poincare_recurrence` | L10 多重遍历 |
| `koopman_spectral_decomposition` | L10 Selberg 特征值 |
| `power_spectral_density` | NM3 DBS 频谱分析 |
| `dbs_frequency_analysis` | NM3 俯视性入口 |

---

## 10. Sorry 预算明细

| 文件 | 预算 | 分配 |
|------|------|------|
| L9-01 | ≤2 | C5 (Parseval一般化), D3 (Fourier反演) |
| L9-02 | ≤5 | B5 (遍历Pf=∫f), C1/C2/C3 (Birkhoff系列), D2 (Krylov-Bogolyubov) |
| L9-03 | ≤3 | B3 (混合谱条件), C2 (Wiener-Khinchin), D2 (频域CBF) |
| **L9 总计** | **≤10** | **目标 8-9** |
| **全项目** | **≤16** | 现有 7 + L9 ≤9 = ≤16 |
