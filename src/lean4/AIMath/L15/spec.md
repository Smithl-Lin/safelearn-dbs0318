# L15 Spec: 最优传输与分布鲁棒安全

## 概要
- **主题**: Optimal Transport & Distributionally Robust Safety
- **文件数**: 5 (L15-01 ~ L15-05)
- **依赖**: L7 (klDiv/tvDist/Pinsker), L12 (WassersteinContext/BCISafetyBudget), L14 (BayesianBCISafetyBudget/VIContext)
- **核心创新**: Wasserstein 安全界严格优于 TV 界 (当 loss Lipschitz)

## 文件清单

| 文件 | 行数 | 条目 | Sorry |
|------|------|------|-------|
| L15-01 TransportFoundation | ~350 | 20 | ≤1 |
| L15-02 TransportInequalities | ~300 | 18 | ≤2 |
| L15-03 DRO | ~300 | 18 | ≤2 |
| L15-04 WassersteinSafetyBounds ★ | ~280 | 16 | ≤1 |
| L15-05 TransportBCISafety | ~250 | 15 | ≤1 |

## 核心从零定理 (7 确定 + 3 尽力)

| # | 定理 | 文件 | 状态 |
|---|------|------|------|
| 1 | `kantorovich_duality_finite` | L15-01 | 从零 ✓ |
| 2 | `wasserstein_triangle` | L15-01 | 从零 ✓ |
| 3 | `transport_entropy_inequality` | L15-02 | 从零 ✓ |
| 4 | `wasserstein_ge_tv` | L15-01 | 从零 ✓ |
| 5 | `dro_strong_duality` | L15-03 | 弱对偶从零, 强sorry |
| 6 | `wasserstein_safety_tighter_than_tv` | L15-04 | 从零 ✓ ★ |
| 7 | `transport_bci_composition` | L15-05 | 从零 ✓ ★ |
| 8 | `dro_lipschitz_bound` | L15-03 | 从零 ✓ |
| 9 | `posterior_wasserstein_concentration` | L15-02 | sorry |
| 10 | `wasserstein_coupling_construction` | L15-05 | 从零 ✓ |

## 类型继承链
```
L12.BCISafetyBudget (4层ε)
  ↓ extends
L14.BayesianBCISafetyBudget (+γ贝叶斯收紧)
  ↓ extends
L15.TransportBCISafetyBudget (+K,d_min Transport收紧)
```

## 安全概率层级
```
Frequentist (L6/L12): P ≥ 1 - ε
Bayesian (L14):       P ≥ 1 - ε·γ         (γ from posterior concentration)
Transport (L15):      P ≥ 1 - ε·γ·κ       (κ = K·d_min < 1)
```
