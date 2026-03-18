# L2-01 InfinitudePrimes.lean — Spec & Boundary Conditions

## 定理边界条件 (LAW 2 §4.2)

### 输入约束
| 定理 | 前提条件 | 边界值 |
|------|---------|--------|
| primes_infinite_v1/v2/v3 | n : ℕ | n=0 合法 (p=2满足) |
| exists_prime_factor | n ≥ 2 | n=0,1 不满足前提 |
| factorial_dvd_of_le | k ≤ n, k > 0 | k=0 排除 (0∤任何数不成立) |
| euclid_core_lemma | p ≤ n, p素数, p∣n!+1 | n=0时 p≤0 不可能(素数≥2) |
| at_least_one_prime_le | n ≥ 2 | n=0,1 不满足前提 |

### 不变量
- 所有 `Nat.Prime p` 隐含 `p ≥ 2`
- `Nat.factorial n ≥ 1` 对所有 n 成立 (factorial_pos)
- `euclid_core_lemma` 的结论 `p ∣ 1` 始终导致矛盾 (不存在满足所有前提的 p)

### 策略选择原则 (审核修正 v2)
| 场景 | 推荐策略 | 避免 | 理由 |
|------|---------|------|------|
| ≥ 与 > 的转换 | omega | - | 纯线性算术，omega 最直接 |
| 等式分支后的矛盾 | linarith | omega | 依赖图更轻 (不引入整数理论) |
| 整除 + 减法化简 | simpa / simp | omega | 整除是乘法性质，非线性算术 |
| 素数具体判定 | decide | norm_num | 小数值完全可判定 |
| 目标含自然数不等式 | omega (保留) | - | omega 是 ℕ 线性算术的标准工具 |

### 证明路径回退策略 (树状分支)
```
primes_infinite 目标: ∃ p, p > n ∧ Nat.Prime p
  ├─ 路径1 (v1): Mathlib.Nat.exists_infinite_primes
  │   └─ 回退条件: Mathlib版本不含此API → 切换v2
  ├─ 路径2 (v2): exists_prime_and_dvd + euclid_core_lemma
  │   └─ 回退条件: exists_prime_and_dvd不可用 → 切换v3
  └─ 路径3 (v3): Nat.minFac_prime + Nat.minFac_dvd
      └─ 回退条件: minFac API变更 → 手动构造最小因子
```

### 与后续任务的接口
- **L2-01b (禁自动化版)**: COMPLETE — `InfinitudePrimes_NoAuto.lean`
  - 同一定理，禁用 omega/ring/norm_num/decide/simp/linarith
  - 13个定理，0 sorry，0 禁用策略
  - omega替换: 7处 → ~15个显式引理
- **L2-02 (二次互反律)**: 复用 `prime_dvd_of_dvd_mul` / `prime_dvd_mul_noauto` (Euclid引理)
- **L2-03 (归纳变体)**: 无直接依赖
- **L3-01 (Chebyshev界)**: 复用 `euclid_core_lemma` + 扩展密度估计
- **L1-03 (Lagrange)**: `order_in_prime_group` 直接引用 L1-03 的 orderOf_dvd_card

---

## L2-01b InfinitudePrimes_NoAuto.lean — 补充约束

### 禁用策略清单
| 策略 | 状态 | 替代方案 |
|------|------|---------|
| omega | 禁止 | Nat.le_trans + Nat.lt_irrefl + Nat.lt_of_lt_of_le 等 |
| ring | 禁止 | rw + 具体引理 |
| norm_num | 禁止 | Mathlib预计算事实 (Nat.prime_two等) |
| decide | 禁止 | contradiction (noConfusion) |
| native_decide | 禁止 | 同上 |
| simp | 禁止 | rw [Nat.add_comm] + Nat.add_sub_cancel |
| linarith | 禁止 | 同omega替代方案 |

### 验证标准
- `grep -c "omega\|ring\|norm_num\|decide\|simp\|linarith" InfinitudePrimes_NoAuto.lean` 应返回 0
  (注: 注释中的讨论不计入)
