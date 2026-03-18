# L3 Spec — 复杂证明层 (Complex Proofs)

> **框架**: LAW 2 | **前置**: G2 CONDITIONAL PASS
> **底层逻辑 [R0.1]**: 拓展数学工具和思维边界，为后续俯视性引用积累高级抽象能力

---

## L3-01: 代数基本定理 (Fundamental Theorem of Algebra)

### 证明路径: d'Alembert-Argand 拓扑分析路径

> **选择理由**: 完全避开复积分，只需拓扑+代数，极其优雅
> **核心思想**: 多项式模长在 ℂ 上连续 → 有全局极小 → 极小值必为零 (否则矛盾)

#### 三核心引理分解

| 引理 | 数学内容 | Lean 核心依赖 |
|------|---------|-------------|
| **Lemma 1: Coercivity** | \|z\|→∞ 时 \|p(z)\|→∞ (最高次项主导) | `Filter.Tendsto`, `Polynomial.leadingCoeff` |
| **Lemma 2: Global Minimum** | \|p(z)\| 在有界闭圆盘 (紧集) 内达极小 | `IsCompact.exists_forall_le`, Heine-Borel |
| **Lemma 3: Local Contradiction** | 若极小值 p(z₀)=c≠0，可构造 z₁ 使 \|p(z₁)\|<\|c\| | 极坐标 + k次根 + 扰动量 δz 显式构造 |

#### Mathlib 依赖清单

```
import Mathlib.Analysis.Complex.Polynomial        -- 复多项式分析
import Mathlib.Topology.ContinuousOn              -- 连续函数拓扑
import Mathlib.Topology.Algebra.Polynomial         -- 多项式连续性
import Mathlib.Analysis.SpecificLimits.Basic       -- 极限工具
import Mathlib.Analysis.Normed.Field.Basic         -- 范数域
import Mathlib.Topology.Order.Basic                -- 序拓扑
import Mathlib.Data.Complex.Basic                  -- 复数基础
import Mathlib.Data.Polynomial.Eval               -- 多项式求值
```

#### 目标定理声明

```lean
theorem fundamental_theorem_of_algebra (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.eval z = 0
```

#### 关键前置引理 API

| API | 用途 | 所在模块 |
|-----|------|---------|
| `Polynomial.continuous_eval` | 多项式求值函数连续 | Analysis.Complex.Polynomial |
| `Filter.Tendsto` | 处理 \|z\|→∞ 极限 | Order.Filter.Basic |
| `IsCompact.exists_forall_le` | 紧集上连续函数有极小值 | Topology.Order.Basic |
| `Complex.abs_add` | 三角不等式 \|a+b\| ≤ \|a\|+\|b\| | Data.Complex.Basic |
| `Polynomial.leadingCoeff` | 首项系数 | Data.Polynomial.Basic |
| `Polynomial.natDegree` | 自然数度数 (避开 WithBot) | Data.Polynomial.Basic |
| `Metric.closedBall` | 闭球 (紧集构造) | Topology.MetricSpace.Basic |
| `isCompact_closedBall` | 有限维空间闭球紧 | Topology.MetricSpace.Compacts |

### 输入约束表

| 参数 | 约束 | 边界值 |
|------|------|--------|
| `p : Polynomial ℂ` | 0 < p.degree | degree = ⊥ 时 p=0，不满足前提 |
| `p.natDegree` | ≥ 1 | natDegree = 0 时为常数，无根 |
| `p.leadingCoeff` | ≠ 0 | 由 degree > 0 保证 |
| 闭球半径 R | 由 Coercivity 引理确定 | R 需足够大使球外 \|p(z)\| > \|p(0)\| |

### 不变量

- `Polynomial.degree` 是 `WithBot ℕ` 类型 — 零多项式度数为 ⊥
- `Polynomial.natDegree` 是 `ℕ` 类型 — 零多项式的 natDegree = 0
- `0 < p.degree` 隐含 `p ≠ 0` 且 `1 ≤ p.natDegree`
- ℂ 作为 `NormedField` 满足 `ProperSpace` (局部紧) — Heine-Borel 成立

### 策略选择原则

| 场景 | 推荐策略 | 避免 | 理由 |
|------|---------|------|------|
| 复数模长不等式 | `Complex.abs_add` + `gcongr` | 手动展开实部虚部 | [Computation Optimizer] 超时灾区 |
| 模长 > 0 琐碎证明 | `positivity` | `norm_num` | positivity 专为此类目标设计 |
| 复系数代数重组 | `ring_nf` | `simp` | ring_nf 对多项式系数更精确 |
| 界限放缩 | `gcongr` (广义同余放缩) | 手动 `calc` 链 | gcongr 自动化放缩链 |
| degree ↔ natDegree | 显式 `Polynomial.degree_eq_natDegree` | 隐式 coercion | 避免 WithBot 陷阱 |
| ∞ 处极限 | `Filter.Tendsto` + `Filter.atTop` | 手动 ε-δ | Mathlib Filter 框架更优雅 |

### 回退策略树

```
fundamental_theorem_of_algebra
├─ 路径1 (核心): d'Alembert-Argand 拓扑分析 (从零构造)
│   ├─ Lemma 1: poly_coercive (Coercivity)
│   ├─ Lemma 2: poly_has_global_min (Global Minimum)
│   └─ Lemma 3: min_value_is_zero (Local Contradiction)
│       └─ 回退: 若显式 δz 构造超时 → 使用 Polynomial.div_by_monic 化简
│
├─ 路径2 (参考): Mathlib API
│   └─ Complex.exists_root (一行引用, 仅作 Part Ref 对照)
│   └─ 回退条件: 路径1全部卡死 → 记录卡点, 保留 Part Ref
│
└─ 路径3 (备选): Liouville定理路径 (复分析)
    └─ 需 Mathlib.Analysis.Complex.Liouville
    └─ 回退条件: 路径1的 Lemma 3 无法形式化 → 切换 Liouville 路径
```

### 验收标准 [Critical Reviewer 铁律]

| # | 标准 | 违反后果 |
|---|------|---------|
| AC-1 | **禁止黑盒调用**: 不得使用 `Complex.exists_root` 或等价高级API作为主证明 | REJECT |
| AC-2 | **度数类型安全**: `WithBot ℕ` 和 `ℕ` 之间的转换不得出现 sorry | REJECT |
| AC-3 | **扰动量显式构造**: Lemma 3 中必须显式构造 δz 使 \|p(z₀+δz)\| < \|p(z₀)\| | REJECT |
| AC-4 | **三角不等式约束**: 复数模长放缩必须使用 `Complex.abs_add` / `gcongr`，禁止手动展开实虚部 | REJECT |
| AC-5 | **0 sorry** | REJECT |

### 与后续任务接口

| 后续任务 | 复用内容 |
|---------|---------|
| L3-02 Sylow | 紧集上极值定理的使用模式 |
| L4-01 模形式 | 复分析基础 (ℂ上连续/解析函数) |
| L4-02 椭圆曲线 | 代数闭域性质 (ℂ是代数闭的) |
| NM2 ODE稳定性 | Filter.Tendsto 极限框架; Lyapunov函数的极小值论证 |
| Track B Paper 1 | 多项式根↔特征值↔系统极点的概念映射 |

### 跨学科映射 [R3.4]

| 数学概念 | 工程/物理映射 |
|---------|-------------|
| FTA (多项式有根) | 控制理论: 传递函数必有极点 → 系统稳定性分析 |
| Lemma 3 局部扰动 | 梯度下降: 复变函数中的几何前身 |
| ℂ 代数闭性 | 量子力学: 算子谱定理基于复平面拓扑完备性 |
| Coercivity | 偏微分方程: 强制算子保证弱解存在 |

---

## L3-02: Sylow定理 — COMPLETE

### 证明路径: 路径 A — 类方程从零构造

> **核心思想**: 群作用 → 轨道-稳定子 → 类方程 → p-群中心非平凡 → Sylow 存在性
> **从零构造**: Part B (类方程核心引理) + Part C (共轭=中心) + Part D/E/F 应用

### 定理清单 (14 定理, 0 sorry)

| Part | 定理 | 类型 | 从零/引用 |
|------|------|------|----------|
| B1 | `orbit_stabilizer_card` | \|Orb\|*\|Stab\|=\|G\| | 从零组装 |
| B2 | `orbit_card_dvd_group` | \|Orb\| \| \|G\| | 从零 (B1推出) |
| B3 | `fixed_point_imp_orbit_subsingleton` | Fix → 轨道Subsingleton | 从零构造 |
| B4 | `p_group_orbit_card_dvd` | p-群非平凡轨道: p \| \|Orb\| | 从零构造 |
| C1 | `conj_fixedPoints_eq_center` | Fix_{conj}=Z(G) | 从零构造 |
| C2 | `p_group_center_nontrivial` | \|Z(G)\|>1 | 组装 IsPGroup |
| D0 | `cauchy_theorem` | p\|\|G\|→∃g,ord=p | 引用 Mathlib |
| D1 | `sylow_one_existence` | Sylow I 存在性 | 组装+桥梁 |
| E1 | `sylow_conjugate` | Sylow II 共轭 | 引用 Mathlib |
| E2 | `sylow_count_mod_one` | n_p≡1(mod p) | 引用 Mathlib |
| E3 | `sylow_count_dvd_index` | n_p\|[G:P] | 引用 Mathlib |
| F1 | `prime_order_cyclic` | \|G\|=p→循环 | 组装+桥梁 |
| F2 | `p_sq_group_is_comm` | \|G\|=p²→可交换 | 组装+桥梁 |
| F3 | `unique_sylow_of_prime_order` | \|G\|=p→n_p=1 | 从零构造 |

### 验收结果

| AC | 标准 | 结果 |
|----|------|------|
| AC-1 | `lake build` 0 errors, 0 warnings | PASS |
| AC-2 | 0 sorry | PASS |
| AC-3 | Part B/C 从零构造 | PASS (B1-B4, C1) |
| AC-4 | Part E 引用 Mathlib Sylow II/III | PASS |
| AC-5 | ≥3 具体例子 | PASS (F1-F3) |
| AC-6 | R3.3/R3.4 扩展注释 | PASS (Part G) |
| AC-7 | 定理签名与 spec 一致 | PASS |

### 能力增益
- Nat.card ↔ Fintype.card 桥梁 (现代 Mathlib 核心技能)
- 群作用: MulAction, orbit, stabilizer, fixedPoints
- 轨道-稳定子定理: orbitEquivQuotientStabilizer + Lagrange
- IsPGroup API: center_nontrivial, commGroupOfCardEqPrimeSq
- ConjAct 共轭作用
- Sylow 子群: Sylow 类型, card_dvd_index, card_sylow_modEq_one

### 与后续任务接口
- L4-01 模形式: Hecke 算子特征值 ← p-子群结构
- L4-02 椭圆曲线: E(F_q) 的 p-Sylow 子群 ← Sylow 理论
- L5 有限单群分类: Sylow 计数排除法 ← n_p 约束

---

*v1.1: L3-02 Sylow COMPLETE。14 定理, 0 sorry。*
