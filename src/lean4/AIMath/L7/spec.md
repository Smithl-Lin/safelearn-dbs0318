# L7 规格说明 — Ville 不等式 + 完整 Pinsker + Brownian Motion 探索

> **状态**: v1.0 | **日期**: 2026-03-12 | **前置**: L6 COMPLETE (3文件, 1291行, 60条目, 0 sorry)

## 总体目标

两文件 ~1220行, ~50定理。Ville 不等式升级 L6 期望界→概率界, 完整 Pinsker 升级 TV≤1→TV²≤KL/2, BM 探索性定义为 L8 Itô 奠基。

## 设计决策: 为什么 L7?

1. L6-01 C2/C3 安全概率界降级为期望界 → Ville 不等式补全
2. L6-02 B2 Pinsker 降级为 TV ≤ 1 → 完整 Pinsker 补全
3. BM 形式化为 L8 Itô 积分/连续时间 CBF 奠定基础
4. 从离散 (L6 Filtration ℕ) 到连续 (L7 ℝ≥0) 的过渡

## 文件结构

| 文件 | 主题 | 预估 | sorry 目标 | import |
|------|------|------|-----------|--------|
| L7-01 `VillePinsker.lean` | Ville 不等式 + 完整 Pinsker | ~720行, ~32定理 | **0 sorry** | L6-01, L6-02, Mathlib |
| L7-02 `BrownianMotion.lean` | BM 结构定义 + 基本性质 | ~500行, ~18定理 | ≤3 sorry | L7-01, Mathlib |

## 共享类型参数

```lean
-- L7-01 复用 L6 离散时间框架
variable (Ω : Type*) [MeasurableSpace Ω]
         (μ : Measure Ω) [IsProbabilityMeasure μ]
         (ℱ : Filtration ℕ (‹MeasurableSpace Ω›))

-- L7-02 引入连续时间
variable (process : ℝ≥0 → Ω → ℝ)
```

## Mathlib API 依赖

| API | 用途 | 文件 |
|-----|------|------|
| `Submartingale.expected_stoppedValue_mono` | Optional stopping | OptionalStopping.lean |
| `hittingBtwn` / `isStoppingTime_hittingBtwn` | 首达时间 | HittingTime.lean |
| `stoppedValue` | 停止过程 | Stopping.lean |
| `supermartingale_nat` | 一步超鞅构造 | Basic.lean |
| `klFun` / `strictConvexOn_klFun` | KL 函数 + 凸性 | KLFun.lean |
| `ConvexOn.map_sum_le` | Jensen 不等式 | Jensen.lean |
| `Real.log_le_sub_one_of_pos` | log x ≤ x - 1 | Log/Basic.lean |
| `IsGaussianProcess` | 高斯过程 | IsGaussianProcess.lean |
| `gaussianReal μ v` | 一维高斯测度 | Gaussian/Real.lean |
| `IndepFun` / `iIndepFun` | 独立性 | Independence/Basic.lean |
| `Filtration` | σ-代数族 | Filtration.lean |

---

## L7-01: VillePinsker.lean

### Part A: 非负超鞅 Optional Stopping (4 lemmas)
- A1: nonneg_supermartingale_stopped_bound
- A2: stopped_value_split
- A3: stopped_value_ge_on_hit
- A4: nonneg_stopped_value_nonneg

### Part B: Ville 不等式有限时域 (6 theorems, 核心)
- B1: ville_finite_horizon (核心: P(∃ n ≤ N, X_n ≥ λ) ≤ E[X₀]/λ)
- B2: ville_equiv_max_ineq
- B3: ville_union_bound
- B4: ville_markov_comparison
- B5: ville_exponential_bound
- B6: ville_tight

### Part C: Ville 无限时域 (3 theorems)
- C1: ville_infinite_horizon
- C2: ville_sup_concentration
- C3: ville_as_safety

### Part D: CBF 安全概率升级 (4 theorems, L6升级)
- D1: cbf_barrier_nonneg_supermartingale
- D2: cbf_safety_probability_ville (升级版核心)
- D3: cbf_infinite_safety_ville
- D4: ville_upgrades_l6_c2

### Part E: 完整 Pinsker 不等式 (8 theorems, 核心)
- E1: binary_kl_def
- E2: binary_pinsker_convexity
- E3: binary_pinsker
- E4: log_sum_inequality
- E5: kl_data_processing
- E6: pinsker_inequality_full (核心: 2·TV²≤KL)
- E7: pinsker_upgrades_l6
- E8: kl_zero_iff_eq

### Part F: 例子 (3 lemmas)
### Part G: 扩展注释 + #check

### 回退策略
- Optional stopping 类型不匹配 → L6-01 A2 已有模式复用
- binary Pinsker 二阶导难证 → strictConvexOn_klFun 直接推
- integral_add_compl 不可用 → integral_union + disjoint

---

## L7-02: BrownianMotion.lean

### Part A: BM 结构定义 (4 defs)
### Part B: 高斯性质 (4 theorems)
### Part C: 鞅性质 (4 theorems)
### Part D: 缩放与对称性 (3 theorems)
### Part E: L6 连接 (3 lemmas)
### Part F: 扩展注释

### 回退策略
- gaussianReal 参数类型 → 检查 Mathlib 签名
- condExp 连续时间缺失 → sorry + R10.2 标注
- IsGaussianProcess 不存在 → 自定义 + sorry

---

## 验证方案

```bash
lake build AIMath.L7.VillePinsker     # 0 errors, 0 warnings
lake build AIMath.L7.BrownianMotion   # 0 errors, 0 warnings
grep -c "sorry" src/lean4/AIMath/L7/VillePinsker.lean    # 必须为 0
grep -c "sorry" src/lean4/AIMath/L7/BrownianMotion.lean  # ≤ 3
```

## Nature Comms 论文影响

| 升级 | 原 (L6) | 新 (L7) |
|------|---------|---------|
| Theorem 1 | E[V_N] ≥ α^N·E[V₀] (期望界) | P(∃n, V_n < 0) ≤ E[V₀]/(α^N·threshold) (概率界) |
| Pinsker | TV ≤ 1 (平凡) | TV² ≤ KL/2 (完整, 信息论核心) |
| BM | 不存在 | 形式化定义 + 基本性质 (L8 Itô 基础) |
