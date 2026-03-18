# L6 规格说明 — 随机分析与安全形式化 (Stochastic Analysis & Formal Safety)

> **状态**: v1.0 | **日期**: 2026-03-12 | **前置**: G5 PASS (L5-01/02 COMPLETE)

## 总体目标

三文件 ~1200行, ~53定理, 0 sorry。
采用**离散时间**框架 (Filtration ℕ), 直接对接神经调控安全与在线学习极限。

## 设计决策: 为什么是离散时间?

1. Brownian Motion / Itô 积分在 Mathlib 中**不存在**, 从零构建风险极高
2. 神经刺激系统本身是离散时间数字控制器 (采样率 250-1000 Hz)
3. 离散 CBF + 鞅收敛已有完整 Mathlib 基础设施
4. 论文叙事更强: 形式化验证的是数字控制器的实际行为
5. Brownian/Itô/Girsanov 留给 L7

## 文件结构

| 文件 | 主题 | 预估 | import |
|------|------|------|--------|
| L6-01 `MartingaleSafety.lean` | 离散 CBF + 鞅安全证书 | ~450行, ~20定理 | Mathlib |
| L6-02 `DynamicRegret.lean` | 动态遗憾界 + 在线学习极限 | ~400行, ~18定理 | Mathlib |
| L6-03 `StochasticSafetyIntegration.lean` | 安全-遗憾统一框架 | ~350行, ~15定理 | L6-01, L6-02 |

## 共享类型参数 [R9.4]

```lean
variable (Ω : Type*) [MeasurableSpace Ω]
         (μ : Measure Ω) [IsProbabilityMeasure μ]
         (ℱ : Filtration ℕ (‹MeasurableSpace Ω›))
```

## Mathlib API 依赖

| API | 用途 | 文件 |
|-----|------|------|
| `Supermartingale f ℱ μ` | CBF → 超鞅证明 | Martingale/Basic |
| `Submartingale.ae_tendsto_limitProcess` | 鞅收敛 | Martingale/Convergence |
| `submartingale_iff_expected_stoppedValue_mono` | 可选停时 | Martingale/OptionalStopping |
| `Filtration ℕ m0` | 离散滤过 | Process/Filtration |
| `IsStoppingTime`, `stoppedValue` | 停时理论 | Process/Stopping |
| `StronglyAdapted` | 过程适应性 | Process/Adapted |
| `Kernel`, `IsMarkovKernel` | 转移概率 | Kernel/Defs |
| `condexp` (μ[f | ℱ n]) | 条件期望 | MeasureTheory/Function/ConditionalExpectation |

---

## L6-01: MartingaleSafety.lean

### 输入约束
- barrier : X → ℝ (可测, 安全集 = {x | barrier x ≥ 0})
- decay_rate α ∈ (0, 1]
- 状态过程 state : ℕ → Ω → X (强适应)

### Part A: 鞅理论桥梁 (4 lemmas)
- A1: 非负超鞅期望界 E[V_n] ≤ V_0
- A2: 超鞅收敛 (有界 → a.e. 收敛)
- A3: Doob 最大不等式包装
- A4: 停止超鞅 E[V_τ] ≤ E[V_0]

### Part B: 离散控制障碍函数 (5 defs/lemmas, 从零)
- B1: DiscreteCBF structure
- B2: 安全集可测性
- B3: CBF 超鞅条件
- B4: CBF 过程适应性
- B5: 衰减率性质

### Part C: 鞅安全证书核心 (5 theorems, 从零构造)
- C1: CBF → 超鞅 (核心)
- C2: 安全概率界 P(exit before N) ≤ h(x₀)/(α^N · threshold) (核心)
- C3: 无限时域安全
- C4: 首次退出时间期望界
- C5: 安全性关于 α 的单调性

### Part D: 安全滤波器 (4 defs/theorems, 从零)
- D1: SafetyFilter structure
- D2: 滤波器保持 CBF 条件
- D3: 滤波器最小性
- D4: 复合滤波器安全性

### Part E: 例子 (3 lemmas)
- E1: 电荷密度安全 (Shannon limit)
- E2: 温度安全约束
- E3: 有界状态空间

### Part F: 扩展注释

### 回退策略
- condExp 类型不匹配 → 显式 have + 类型标注
- Supermartingale 需要 PartialOrder → barrier 取值 ℝ (自动满足)
- Doob 最大不等式不适用 → 回退到直接期望界

---

## L6-02: DynamicRegret.lean

### 输入约束
- loss : ℕ → A → ℝ (有界, |loss t a| ≤ L)
- strategy, comparator : ℕ → A
- 路径长度 P_T = Σ‖a*_{t+1} - a*_t‖

### Part A: 在线学习框架 (5 defs, 从零)
- A1: OnlineLearningGame structure
- A2: 累积损失
- A3: 静态遗憾
- A4: 动态遗憾
- A5: 路径长度

### Part B: 信息论下界 (4 lemmas)
- B1: KL 散度非负 (Gibbs 不等式)
- B2: Pinsker 不等式 (有限空间, 从零) — 核心
- B3: Fano 不等式基本版
- B4: minimax 风险下界

### Part C: 静态遗憾界 (3 theorems, 从零)
- C1: 静态遗憾下界 R ≥ √T — 核心
- C2: 对冲算法上界 R ≤ √(T log K)
- C3: 上下界间隙

### Part D: 动态遗憾界 (4 theorems, 从零构造)
- D1: 动态遗憾下界 R_dyn ≥ C√(T·P_T) — 核心
- D2: 动态遗憾上界
- D3: 神经漂移遗憾
- D4: No-free-lunch

### Part E: 例子 (3 lemmas)
### Part F: 扩展注释

### 回退策略
- minimaxRisk API 过于抽象 → 显式构造对手
- ENNReal 转换 → L5 已知模式

---

## L6-03: StochasticSafetyIntegration.lean

### 输入约束
- 组合 L6-01 DiscreteCBF + L6-02 OnlineLearningGame
- 安全约束 + 遗憾上界须同时满足

### Part A: Markov 核桥梁 (3 lemmas)
- A1: Kernel 生成适应过程
- A2: 复合核安全性
- A3: 轨迹测度集中

### Part B: 安全-遗憾统一 (4 theorems, 从零)
- B1: SafeOnlineLearner structure
- B2: 约束遗憾权衡 — 核心
- B3: 安全遗憾下界
- B4: Pareto 前沿

### Part C: 形式验证规范 (4 defs/theorems, 从零)
- C1: SafetySpec structure
- C2: CBF + 证明 → spec 满足
- C3: 遗憾界 → 性能天花板
- C4: 联合证书 — 核心

### Part D: 应用场景 (3 lemmas)
- D1: DBS 安全 + 适应
- D2: 神经解码器重校准
- D3: 可审计证书结构

### Part E: 跨学科映射 + Nature Comms 接口

---

## 验证方案

```bash
lake build AIMath.L6.MartingaleSafety       # 0 errors, 0 warnings
lake build AIMath.L6.DynamicRegret           # 0 errors, 0 warnings
lake build AIMath.L6.StochasticSafetyIntegration  # 0 errors, 0 warnings
grep -c "sorry" src/lean4/AIMath/L6/*.lean   # 必须为 0
```

## Nature Communications 映射

| 论文部分 | L6 来源 | 内容 |
|---------|---------|------|
| Theorem 1 (Safety) | L6-01 C2 | P(unsafe before N) ≤ h(x₀)/(α^N · threshold) |
| Theorem 2 (Regret) | L6-02 D1 | R_dyn ≥ Ω(√(T · P_T)) |
| Theorem 3 (Combined) | L6-03 B2 | 安全 + 性能联合保证 |
