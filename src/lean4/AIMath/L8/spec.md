# L8 Specification — Itô 积分与连续时间随机安全

> **状态**: v1.0 | **日期**: 2026-03-13 | **前置**: G7 Gate PASS
> **范围**: 两文件 ~900行, ~40条目, ≤10 sorry

---

## 设计决策: 为什么 L8?

L7 建立了 Ville 不等式 (离散)、完整 Pinsker、BM 结构定义，但：
1. **Ville 仅离散时间** — 连续时间随机安全需要连续 Ville
2. **BM 无积分** — 有了 BM 结构但无法构建 ∫f dB (Itô 积分)
3. **CBF 仅离散** — SDE 控制下的连续 CBF 安全需要 Itô 引理

**核心挑战**: Mathlib **完全没有** Itô 积分 / 二次变差 / SDE。所有核心定义必须从零构造。

**策略**: 混合路线 —
- 简单过程 Itô 积分 **从零构造** (核心训练, 0 sorry)
- 一般 Itô 积分 **公理化** (ItoIntegral structure, sorry 用于 L² 极限)
- SDE / Girsanov **声明式** (structure + sorry)

**独立增量公理** (R12.5): L7-02 的 `bm_covariance` 仍为 sorry (需要 IndepFun)。L8 在 `SimpleItoContext` 中显式公理化独立增量,  避免 sorry 传递到核心 Part B。

---

## 文件结构

| 文件 | 主题 | 预估 | sorry | import |
|------|------|------|-------|--------|
| L8-01 `ItoCalculus.lean` | QV + Itô 积分 + Itô 引理 | ~550行, ~25条目 | ≤5 | L7-02 BrownianMotion, Mathlib |
| L8-02 `ContinuousSafety.lean` | 连续 Ville + SDE CBF + Girsanov | ~350行, ~15条目 | ≤5 | L8-01, L7-01 VillePinsker |

---

## 共享类型参数

```lean
variable {Ω : Type*} [MeasurableSpace Ω]
         {μ : Measure Ω} [IsProbabilityMeasure μ]
         (bm : BrownianMotion Ω μ)
```

---

## Mathlib API 依赖

| API | 用途 | 存在性 |
|-----|------|--------|
| `BrownianMotion` (L7-02) | BM 结构 | 自定义 |
| `VilleCBF` (L7-01) | 离散 CBF | 自定义 |
| `Finset.sum` | 简单积分定义 | Mathlib |
| `integral_finset_sum` | 积分与有限和交换 | Mathlib |
| `HasDerivAt` / `taylor_mean_remainder` | Taylor 展开 | Mathlib |
| `Supermartingale` | 超鞅 | Mathlib |
| `Filtration ℝ≥0` | 连续时间滤过 | Mathlib (泛 Preorder) |
| `ItoIntegral` | Itô 积分 | **不存在, 自定义** |
| `SDE` | 随机微分方程 | **不存在, 自定义** |

---

## L8-01 ItoCalculus.lean 详细设计

### Part A: 二次变差 (5 条目, **0 sorry**)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| A1 | `QuadraticVariationPartition` | structure: 分区 {t₀ < ... < tₙ} | 从零 |
| A2 | `quadratic_variation_sum` | 离散 QV: Σ(ΔBᵢ)² | 从零 |
| A3 | `qv_expected_value` | E[QV] = T (伸缩求和 + increment_variance) | 从零 |
| A4 | `qv_variance_bound` | Var[QV] 有界 | 从零 |
| A5 | `bm_quadratic_variation` | [B,B]_T = T (期望意义) | 从零 (A3+A4) |

### Part B: 简单过程 Itô 积分 (7 条目, **0 sorry** — 核心)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| B0 | `SimpleItoContext` | structure: BM + partition + increment_indep 公理 (R12.5) | 从零 |
| B1 | `SimpleProcess` | structure: 分段常值可预测过程 | 从零 |
| B2 | `simple_ito_integral` | ∫f dB = Σ cᵢ·ΔBᵢ (Finset.sum) | 从零 |
| B3 | `simple_ito_mean_zero` | E[∫f dB] = 0 | 从零 |
| B4 | `simple_ito_isometry` | E[(∫f dB)²] = E[∫f² dt] ← **核心定理** | 从零 |
| B5 | `simple_ito_linearity` | 线性性 | 从零 |
| B6 | `simple_ito_martingale_property` | 弱鞅性 | 从零 |

### Part C: 一般 Itô 积分 (4 条目, ≤3 sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| C1 | `ItoIntegral` | structure: 公理化积分算子 (等距/线性/鞅) | 公理化 |
| C2 | `ito_integral_extends_simple` | sorry: L² 极限扩展 | sorry |
| C3 | `ito_integral_isometry` | 从 C1 公理推 | 从 C1 |
| C4 | `ito_integral_continuity` | L² 连续性 | 从 C1 |

### Part D: Itô 引理 (6 条目, ≤2 sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| D0 | `bm_increment_square_decomposition` | ΔB² = Δt + M, E[M]=0 (桥梁引理) | **从零** |
| D1 | `taylor_second_order` | 二阶 Taylor | 引用 Mathlib |
| D2 | `ito_lemma_bm_discrete` | **离散 Itô**: f(B_T)-f(B_0) = Σf'·ΔB + ½Σf''·ΔB² | **从零** |
| D3 | `ito_lemma_bm` | sorry: 连续版 (极限) | sorry |
| D4 | `ito_lemma_bm_square` | 例: B² = 2∫B dB + t | 从 D3 |
| D5 | `ito_lemma_bm_exp` | 例: exp(θB - θ²t/2) | 从 D3 |

### Part E: 例子 (3 条目) + Part F: 扩展注释

---

## L8-02 ContinuousSafety.lean 详细设计

### Part A: 连续时间超鞅工具 (4 条目, ≤1 sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| A1 | `ContinuousSupermartingale` | structure: ℝ≥0 索引非负超鞅 | 从零 |
| A2 | `cont_supermartingale_expected_decreasing` | E[M_t] ≤ E[M_s] | 从 A1 |
| A3 | `continuous_optional_stopping` | sorry: 需右连续滤过 | sorry |
| A4 | `ito_integral_is_martingale` | Itô 积分是鞅 | 从 ItoIntegral |

### Part B: 连续时间 Ville 不等式 (4 条目, ≤2 sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| B1 | `ville_continuous_finite` | P(sup M_t ≥ λ) ≤ E[M₀]/λ | sorry 可能 |
| B2 | `ville_continuous_bm` | BM Ville 实例 | 从 B1 |
| B3 | `ville_continuous_extends_discrete` | 连接 L7 离散 Ville | 声明式 |
| B4 | `ville_continuous_exponential` | 指数鞅应用 | 从 B1 |

### Part C: SDE + 连续 CBF (5 条目, ≤2 sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| C1 | `SDE` | structure: dX = b dt + σ dB + Lipschitz | 从零 |
| C2 | `sde_has_solution` | sorry: 存在唯一性 | sorry |
| C3 | `ContinuousCBF` | structure: V, LV ≤ 0 | 从零 |
| C4 | `continuous_cbf_supermartingale` | V(X_t) 是超鞅 | 从 Itô + CBF |
| C5 | `continuous_cbf_safety` | P(X_t 离开安全集) ≤ V/t | Ville + CBF |

### Part D: Girsanov 声明 (1 条目, sorry)

| # | 名称 | 内容 | 从零/引用 |
|---|------|------|----------|
| D1 | `girsanov_density_statement` | 仅声明: 测度变换 dQ/dP | sorry |

### Part E: L6/L7 升级 + 例子 + Part F: 扩展注释

---

## sorry 策略

| 类别 | 数量 | 说明 | 消除路径 |
|------|------|------|---------|
| 极限扩展类 | ~3 | 离散→连续 L² 收敛 | Mathlib Lp 完备性 |
| 基础设施类 | ~4 | 连续鞅/SDE/Girsanov | Mathlib 社区级工作 |
| **核心从零** | **0** | Part A + B + D0 + D2 | — |

---

## 验收标准 (G8 Gate)

| # | 标准 | 类型 |
|---|------|------|
| G8.1 | lake build 0 errors (两文件) | 必须 |
| G8.2 | L8-01 sorry ≤5, L8-02 sorry ≤5 | 必须 |
| G8.3 | Part B (简单 Itô): **0 sorry** | 必须 |
| G8.4 | [B,B]_T = T 从零证明 (A5) | 必须 |
| G8.5 | Itô 等距 (简单过程) 从零证明 (B4) | 必须 |
| G8.6 | Itô 引理离散版从零证明 (D2) | 必须 |
| G8.7 | 连续 Ville 声明 + L7 连接 | 必须 |
| G8.8 | ContinuousCBF structure + 安全定理 | 必须 |
| G8.9 | L7-02 sorry 消除 ≥1 | 加分 |
| G8.10 | 跨学科映射 ≥4 领域 | 必须 |
| G8.11 | R12.x 规范遵守 | 必须 |
| G8.12 | worklogs 齐全 | 必须 |
| G8.13 | 独立增量公理显式标注 (R12.5) | 必须 |
| G8.14 | 桥梁引理 D0 从零证明 | 必须 |

---

## 回退策略

| 失败场景 | 回退 |
|---------|------|
| Itô 等距 (B4) 卡住 | 归纳法替代双重求和展开 |
| Taylor 余项类型不匹配 | `meanValueTheoremOn` 替代 `taylor_mean_remainder` |
| BM 扩展引起 L7 回归 | 不扩展 structure, 用独立引理 |
| 连续 Ville sorry 超 5 | Girsanov 降为注释, 释放预算 |
| SDE 类型设计困难 | 限制为线性 SDE: dX = aX dt + bX dB |

---

## 跨学科映射

| 领域 | L8 来源 | 内容 |
|------|---------|------|
| 金融数学 | SDE + Itô 引理 | Black-Scholes 期权定价基础 |
| 神经科学 | ContinuousCBF | DBS 连续时间刺激安全界 |
| 物理学 | BM + QV | Langevin 方程, 扩散过程 |
| AI/ML | 连续 Ville | 连续时间在线学习安全保证 |
