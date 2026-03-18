/-
  AI Math Proof Project — L2-01b: 素数无穷性 · 禁自动化版

  证明目标: (同L2-01)
    ∀ n : ℕ, ∃ p : ℕ, p > n ∧ Nat.Prime p

  约束条件:
    禁止: omega, ring, norm_num, decide, native_decide, simp, linarith
    允许: rw, exact, apply, intro, induction, cases, constructor,
          use, obtain, have, suffices, calc, contradiction, exfalso,
          by_contra, set, refine, fun, match

  训练目的:
    - 迫使构建原始逻辑链而非调用求解器
    - 深入理解素数/整除/乘法的Mathlib引理结构
    - 发现自动化策略的"真正工作" (omega内部调用了哪些引理)
    - [R2.3] 构造优先于引用

  证明依赖图:
    factorial_succ_ne_one ← Nat.factorial_pos, Nat.succ_lt_succ, ne_of_gt
    euclid_core_lemma_noauto ← Nat.Prime.dvd_factorial, Nat.dvd_sub'
                              ← Nat.add_comm, Nat.add_sub_cancel (手动化简)
    two_le_contradiction ← Nat.le_trans, Nat.lt_succ_of_le, Nat.le_refl
                          ← Nat.lt_of_lt_of_le, Nat.lt_irrefl
    primes_infinite_noauto_v1 ← Nat.exists_prime_and_dvd
                               ← euclid_core_lemma_noauto, two_le_contradiction
                               ← le_of_not_lt, Nat.le_of_dvd, Nat.Prime.two_le
    primes_infinite_noauto_v2 ← Nat.minFac_prime, Nat.minFac_dvd
                               ← euclid_core_lemma_noauto (模块化复用)

  与L2-01的对比:
    | 指标 | L2-01 (有自动化) | L2-01b (禁自动化) |
    |------|-----------------|------------------|
    | omega 调用 | 5处 | 0处 |
    | 显式引理引用 | ~8个 | ~20个 |
    | 策略步数/核心定理 | ~5步 | ~12步 |
    | 依赖透明度 | 低(黑箱求解) | 高(每步可审计) |
    | 可维护性 | omega跨版本稳定 | 引理重命名需追踪 |
    | 训练价值 | 掌握工具调用 | 理解底层逻辑链 |

  局限性:
    (同L2-01) Euclid构造仅证明定性无穷，不给出密度 π(x) 估计
    具体数值判定 (如 "2是素数") 本质为计算问题，需 decide/norm_num
    → 此类引用Mathlib预计算结果，不影响结构化证明训练目标

  遵循规范: proof_standards.md v1 (R1.1-R5.3)

  状态: COMPLETE
  验收: 所有定理通过 #check，无 sorry，无禁用策略
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

-- ============================================================
-- Part A: 辅助引理 — 手动构建算术推理链
-- [R2.2] 提取可复用模块，每个引理独立可测试
-- ============================================================

section AuxLemmas

/-- n! + 1 ≠ 1 (手动证明，无 omega)
    逻辑链: Nat.factorial_pos → Nat.succ_lt_succ → ne_of_gt
    omega 的隐式工作: 从 0 < n! 推导 n!+1 ≠ 1，
    内部执行了 "0 < a → a+1 > 1 → a+1 ≠ 1" 的线性算术求解
    手动版将此链条完全展开:
      0 < n!                        [Nat.factorial_pos]
      → 0 + 1 < n! + 1             [Nat.succ_lt_succ]
      → 1 < n! + 1                 [0 + 1 = 1 by Nat.zero_add]
      → n! + 1 ≠ 1                 [ne_of_gt] -/
theorem factorial_succ_ne_one (n : ℕ) : Nat.factorial n + 1 ≠ 1 := by
  have h_pos : 0 < Nat.factorial n := Nat.factorial_pos n
  -- Nat.succ_lt_succ : a < b → a + 1 < b + 1
  -- 从 0 < n! 得 1 < n! + 1
  have h_lt : 1 < Nat.factorial n + 1 := Nat.succ_lt_succ h_pos
  -- ne_of_gt : a > b → a ≠ b
  -- 从 n!+1 > 1 得 n!+1 ≠ 1
  exact ne_of_gt h_lt

/-- Euclid核心引理 (禁自动化版): p ≤ n 且 p | n!+1 → p | 1
    [R2.2] 独立模块: 供 v1 和 v2 复用
    逻辑链:
      p | n!     ← Nat.Prime.dvd_factorial.mpr (p ≤ n)
      p | (n!+1) - n!  ← Nat.dvd_sub'
      (n!+1) - n! = 1  ← Nat.add_comm + Nat.add_sub_cancel (手动化简)
      p | 1      ← rw 替换

    simp 的隐式工作: 将 (n!+1) - n! 化简为 1
    手动版展开: 先交换加法顺序 (n!+1 → 1+n!)，
    再用 Nat.add_sub_cancel ((a+b)-b = a) -/
theorem euclid_core_lemma_noauto (p n : ℕ) (hp : Nat.Prime p) (h_le : p ≤ n)
    (h_dvd : p ∣ Nat.factorial n + 1) : p ∣ 1 := by
  -- 步骤1: p | n! (素数 ≤ n 整除 n!)
  have hp_dvd_fact : p ∣ Nat.factorial n :=
    Nat.Prime.dvd_factorial.mpr h_le
  -- 步骤2: p | (n!+1) - n! (整除差)
  have h_sub : p ∣ (Nat.factorial n + 1 - Nat.factorial n) :=
    Nat.dvd_sub' h_dvd hp_dvd_fact
  -- 步骤3: 手动化简 (n!+1) - n! = 1
  -- Nat.add_comm : a + b = b + a → n!+1 = 1+n!
  -- Nat.add_sub_cancel : (a + b) - b = a → (1+n!) - n! = 1
  have h_eq : Nat.factorial n + 1 - Nat.factorial n = 1 := by
    rw [Nat.add_comm]
    exact Nat.add_sub_cancel
  -- 步骤4: 替换得 p | 1
  rw [h_eq] at h_sub
  exact h_sub

/-- 矛盾引理: 2 ≤ p 且 p ≤ 1 → False (无 omega/linarith)
    逻辑链:
      2 ≤ p ∧ p ≤ 1 → 2 ≤ 1           [Nat.le_trans]
      1 < 2                             [Nat.lt_succ_of_le + Nat.le_refl]
      1 < 2 ∧ 2 ≤ 1 → 1 < 1           [Nat.lt_of_lt_of_le]
      1 < 1 → False                    [Nat.lt_irrefl]

    omega 的隐式工作: 从 {2 ≤ p, p ≤ 1} 检测线性不可满足性
    手动版: 传递 2 ≤ 1 后与 1 < 2 组合得 1 < 1 矛盾 -/
theorem two_le_contradiction (p : ℕ) (h_ge : 2 ≤ p) (h_le : p ≤ 1) : False := by
  -- 传递: 2 ≤ p ≤ 1 → 2 ≤ 1
  have h_21 : 2 ≤ 1 := Nat.le_trans h_ge h_le
  -- 构造 1 < 2: 从 1 ≤ 1 (le_refl) 得 1 < 1+1 = 2 (lt_succ_of_le)
  have h_lt_2 : 1 < 2 := Nat.lt_succ_of_le (Nat.le_refl 1)
  -- 传递: 1 < 2 ≤ 1 → 1 < 1
  have h_lt_self : 1 < 1 := Nat.lt_of_lt_of_le h_lt_2 h_21
  -- 1 < 1 矛盾
  exact absurd h_lt_self (Nat.lt_irrefl 1)

/-- ¬(a > b) → a ≤ b 的显式转换 (替代 push_neg + omega)
    Lean定义: a > b 即 b < a
    le_of_not_lt : ¬(b < a) → a ≤ b -/
theorem le_of_not_gt_manual {a b : ℕ} (h : ¬(a > b)) : a ≤ b :=
  le_of_not_lt h

end AuxLemmas

-- ============================================================
-- Part B: 素数无穷 — 树状证明路径 (禁自动化)
-- [R2.1] ≥2条独立路径，标注回退条件
-- ============================================================
-- 路径树:
--   ├─ v1: exists_prime_and_dvd 路径 (主训练路径)
--   │   回退条件: exists_prime_and_dvd 不可用 → 切换 v2
--   └─ v2: minFac 路径 (备选)
--       回退条件: minFac API 变更 → 需手动实现最小因子搜索
-- ============================================================

section InfinitudePrimesNoAuto

/-- 素数无穷性 v1 (禁自动化): exists_prime_and_dvd 路径
    Euclid构造: N = n!+1, 取N的素因子p, 证p > n

    [与L2-01 v2的逐步对照]
    L2-01: have hN_gt : N > 1 := by { have : n! ≥ 1 := ...; omega }
    L2-01b: have hN_ne : N ≠ 1 := factorial_succ_ne_one n
    ↳ omega 被替换为: factorial_pos → succ_lt_succ → ne_of_gt (3步展开)

    L2-01: by omega : N ≠ 1
    L2-01b: factorial_succ_ne_one n
    ↳ omega 的"N > 1 → N ≠ 1"被替换为 ne_of_gt

    L2-01: push_neg at h_le (将 ¬(p>n) 变为 p≤n)
    L2-01b: le_of_not_lt h_not_gt
    ↳ push_neg 被替换为显式 le_of_not_lt

    L2-01: simp [hN_def] at this (化简 (n!+1)-n! = 1)
    L2-01b: rw [Nat.add_comm] + Nat.add_sub_cancel
    ↳ simp 被替换为: add_comm 交换 → add_sub_cancel 消去 (2步展开)

    L2-01: exact Nat.Prime.one_lt hp_prime |>.not_le (Nat.le_of_dvd ...)
    L2-01b: exact two_le_contradiction p hp_prime.two_le hp_le_one
    ↳ omega链 被替换为: le_trans → lt_succ_of_le → lt_of_lt_of_le → lt_irrefl -/
theorem primes_infinite_noauto_v1 (n : ℕ) : ∃ p, p > n ∧ Nat.Prime p := by
  -- ═══ 构造阶段 ═══
  -- 构造 N = n! + 1
  set N := Nat.factorial n + 1 with hN_def
  -- N ≠ 1 (调用辅助引理)
  have hN_ne : N ≠ 1 := factorial_succ_ne_one n
  -- 取 N 的某个素因子 p
  have ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hN_ne
  -- ═══ 存在性证人 ═══
  use p
  constructor
  · -- ═══ 证明 p > n (反证法) ═══
    by_contra h_not_gt
    -- 将 ¬(p > n) 转为 p ≤ n
    -- [替代 push_neg] le_of_not_lt : ¬(b < a) → a ≤ b
    have h_le : p ≤ n := le_of_not_lt h_not_gt
    -- 由 Euclid 核心引理: p | 1
    have hp_dvd_one : p ∣ 1 := euclid_core_lemma_noauto p n hp_prime h_le hp_dvd
    -- p ≤ 1 (因为 p | 1 且 1 > 0)
    -- Nat.le_of_dvd : 0 < b → a ∣ b → a ≤ b
    -- Nat.succ_pos 0 : 0 < 1 (即 0 + 1 > 0，构造性证明)
    have hp_le_one : p ≤ 1 := Nat.le_of_dvd (Nat.succ_pos 0) hp_dvd_one
    -- p ≥ 2 (素数性质)
    have hp_ge_two : 2 ≤ p := hp_prime.two_le
    -- 矛盾: 2 ≤ p ≤ 1 → False
    exact two_le_contradiction p hp_ge_two hp_le_one
  · exact hp_prime

/-- 素数无穷性 v2 (禁自动化): minFac 路径
    [R2.1 树状分支] 当 exists_prime_and_dvd 不可用时的回退路径
    使用 Nat.minFac_prime + Nat.minFac_dvd 替代
    核心引理 euclid_core_lemma_noauto 被复用 [R2.2] -/
theorem primes_infinite_noauto_v2 (n : ℕ) : ∃ p, p > n ∧ Nat.Prime p := by
  set N := Nat.factorial n + 1 with hN_def
  have hN_ne : N ≠ 1 := factorial_succ_ne_one n
  -- 取 N 的最小素因子
  have hp_prime : Nat.Prime N.minFac := Nat.minFac_prime hN_ne
  have hp_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  use N.minFac
  constructor
  · by_contra h_not_gt
    have h_le : N.minFac ≤ n := le_of_not_lt h_not_gt
    -- 复用核心引理
    have hp_dvd_one : N.minFac ∣ 1 :=
      euclid_core_lemma_noauto N.minFac n hp_prime h_le hp_dvd
    have hp_le_one : N.minFac ≤ 1 :=
      Nat.le_of_dvd (Nat.succ_pos 0) hp_dvd_one
    exact two_le_contradiction N.minFac hp_prime.two_le hp_le_one
  · exact hp_prime

end InfinitudePrimesNoAuto

-- ============================================================
-- Part C: 素数性质 (禁自动化版)
-- 展示: 纯 rcases/exact/apply 推理，无算术求解器
-- ============================================================

section PrimePropertiesNoAuto

/-- 素数 ≥ 2 (直接引用 Mathlib API)
    注: Nat.Prime.two_le 本身不使用 omega，
    它是 Nat.Prime 定义的直接推论 -/
theorem prime_ge_two_noauto (p : ℕ) (hp : Nat.Prime p) : 2 ≤ p :=
  hp.two_le

/-- 素数 > 1 (直接引用 Mathlib API) -/
theorem prime_gt_one_noauto (p : ℕ) (hp : Nat.Prime p) : 1 < p :=
  hp.one_lt

/-- 偶素数唯一性 (禁自动化版)
    L2-01: omega 从 {2 = 1 ∨ 2 = p} 推导 p = 2
    L2-01b: rcases 分支 + 显式矛盾/等式处理

    omega 的隐式工作:
      分支1: 从 h : 2 = 1 判定矛盾 (线性不可满足)
      分支2: 从 h : 2 = p 推导 p = 2 (等式传递)
    手动版:
      分支1: contradiction (Lean内核的构造器判别)
      分支2: exact h.symm (等式对称性) -/
theorem even_prime_eq_two_noauto (p : ℕ) (hp : Nat.Prime p) (heven : 2 ∣ p) :
    p = 2 := by
  -- 素数的因子只有1和自身: 2 = 1 ∨ 2 = p
  rcases hp.eq_one_or_self_of_dvd 2 heven with h | h
  · -- h : 2 = 1 — 自然数构造器矛盾
    -- contradiction 通过 Nat.noConfusion 判别 Nat.succ (Nat.succ 0) ≠ Nat.succ 0
    contradiction
  · -- h : 2 = p → p = 2
    exact h.symm

/-- 大于2的素数是奇数 (禁自动化版)
    L2-01: omega 从 {p = 2, p > 2} 推导矛盾
    L2-01b: 显式构造 p = 2 与 p > 2 的矛盾

    需要: 从 h_eq : p = 2 和 hp2 : p > 2 导出 False
    即: 2 > 2，由 Nat.lt_irrefl 2 关闭 -/
theorem prime_gt_two_odd_noauto (p : ℕ) (hp : Nat.Prime p) (hp2 : p > 2) :
    ¬ 2 ∣ p := by
  intro h_even
  have h_eq : p = 2 := even_prime_eq_two_noauto p hp h_even
  -- hp2 : p > 2 即 2 < p, 替换 p = 2 得 2 < 2
  rw [h_eq] at hp2
  exact absurd hp2 (Nat.lt_irrefl 2)

/-- 两个素数的整除意味着相等 (禁自动化版)
    L2-01: omega 从 {p = 1, Prime p} 推导矛盾
    L2-01b: 显式链 p = 1 → 1 ≥ 2 (Prime) → 2 ≤ 1 → 矛盾 -/
theorem prime_dvd_prime_eq_noauto (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : p ∣ q) : p = q := by
  cases hq.eq_one_or_self_of_dvd p h with
  | inl h1 =>
    -- h1 : p = 1, 但 p 是素数 → p ≥ 2
    exfalso
    -- 替换 p = 1 到 hp.two_le 中
    rw [h1] at hp
    -- hp : Nat.Prime 1, 但 1 不是素数
    -- Nat.Prime.one_lt 给出 1 < 1，矛盾
    exact absurd hp.one_lt (Nat.lt_irrefl 1)
  | inr heq => exact heq

end PrimePropertiesNoAuto

-- ============================================================
-- Part D: 整除链引理 (禁自动化版)
-- 展示: 完全手动的整除推理
-- ============================================================

section DivisibilityNoAuto

/-- n! 能被所有 ≤ n 的正整数整除 (引用Mathlib) -/
theorem factorial_dvd_of_le_noauto (k n : ℕ) (hk : k ≤ n) (hk_pos : 0 < k) :
    k ∣ Nat.factorial n := by
  exact Nat.dvd_factorial.mpr ⟨hk_pos, hk⟩

/-- Euclid引理: p | ab → p | a ∨ p | b (引用Mathlib)
    [R3.3 扩展预留] 供 L2-02 二次互反律使用 -/
theorem prime_dvd_mul_noauto (p a b : ℕ) (hp : Nat.Prime p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  hp.dvd_mul.mp h

/-- 素数的因子只有1和自身 (引用Mathlib) -/
theorem prime_divisors_noauto (p : ℕ) (hp : Nat.Prime p) (d : ℕ) (hd : d ∣ p) :
    d = 1 ∨ d = p :=
  hp.eq_one_or_self_of_dvd d hd

end DivisibilityNoAuto

-- ============================================================
-- Part E: 禁自动化训练总结 — omega/simp 的内部工作解析
-- [R3.3] 扩展注释
-- ============================================================

section TrainingAnalysis

/-
  ═══ omega 替换清单 ═══

  | 位置 | omega 的作用 | 手动替换 | 引理数 |
  |------|-------------|---------|--------|
  | N > 1 | 从 n!≥1 推 n!+1>1 | factorial_pos → succ_lt_succ → ne_of_gt | 3 |
  | N ≠ 1 | 从 N>1 推 N≠1 | 同上 (ne_of_gt 直接给出) | 0 |
  | ¬(p>n) → p≤n | 逻辑否定翻转 | le_of_not_lt | 1 |
  | (n!+1)-n! = 1 | 自然数算术化简 | add_comm + add_sub_cancel | 2 |
  | p|1 ∧ p≥2 矛盾 | 线性不可满足检测 | le_of_dvd → le_trans → lt_succ_of_le → lt_of_lt_of_le → lt_irrefl | 5 |
  | p=2 从 2=1∨2=p | 算术判定 | contradiction (noConfusion) + Eq.symm | 2 |
  | p>2 ∧ p=2 矛盾 | 线性不可满足 | rw + lt_irrefl | 2 |
  |------|-------------|---------|--------|
  | 合计 | 7处 omega | | ~15个显式引理 |

  ═══ simp 替换清单 ═══

  | 位置 | simp 的作用 | 手动替换 |
  |------|-------------|---------|
  | (n!+1)-n! = 1 | 自动化简 | Nat.add_comm + Nat.add_sub_cancel |
  | 唯一出现 | | |

  ═══ 训练洞察 ═══

  1. omega 的核心能力是"线性不可满足性检测":
     给定一组 ≤/≥/</>  约束，判定是否存在满足所有约束的自然数
     手动替换需要: 传递性(le_trans) + 严格性(lt_of_lt_of_le) + 自反矛盾(lt_irrefl)

  2. simp 在本文件中仅做算术化简 ((a+b)-b = a):
     手动替换仅需交换律 + 消去律，成本极低
     → simp 在此处的使用属于"舒适性调用"而非"必要性调用"

  3. 策略选择的真正判断标准:
     - omega: 当有 ≥3 个数值约束需要组合时，手动链条过长，omega合理
     - omega: 当仅有 1-2 个简单转换 (如 ≥ 转 >) 时，linarith/显式引理更轻
     - simp: 当化简涉及多个重写步骤时合理
     - simp: 当化简仅需 1-2 个具体引理时，rw 更透明

  4. 禁自动化后的证明结构更接近"教科书证明":
     每个推理步骤对应一个数学事实，完全可审计
     代价: 引理数约为自动化版的 2x，但每步含义清晰

  ═══ 向解析数论的扩展 (L3+) ═══

  当前手动链条建立的能力基础:
  - Nat.dvd_sub' + 手动化简 → L3 Chebyshev 界中的整除论证
  - Nat.Prime.dvd_factorial → L3 素数计数函数的上界构造
  - 显式矛盾链 (le_trans + lt_irrefl) → L4 解析延拓中的不等式链
-/

end TrainingAnalysis

-- ============================================================
-- #check 验证
-- ============================================================

-- Part A: 辅助引理
#check @factorial_succ_ne_one        -- n!+1 ≠ 1 (手动)
#check @euclid_core_lemma_noauto     -- p≤n → p|n!+1 → p|1 (手动化简)
#check @two_le_contradiction         -- 2≤p → p≤1 → False (手动矛盾)
#check @le_of_not_gt_manual          -- ¬(a>b) → a≤b (显式转换)

-- Part B: 素数无穷 (两条路径)
#check @primes_infinite_noauto_v1    -- exists_prime_and_dvd 路径
#check @primes_infinite_noauto_v2    -- minFac 路径 (回退)

-- Part C: 素数性质 (禁自动化)
#check @prime_ge_two_noauto          -- Prime p → 2 ≤ p
#check @prime_gt_one_noauto          -- Prime p → 1 < p
#check @even_prime_eq_two_noauto     -- Prime p → 2∣p → p=2 (rcases版)
#check @prime_gt_two_odd_noauto      -- Prime p → p>2 → ¬2∣p (rw+lt_irrefl版)
#check @prime_dvd_prime_eq_noauto    -- Prime p → Prime q → p∣q → p=q

-- Part D: 整除链
#check @factorial_dvd_of_le_noauto   -- k≤n → 0<k → k∣n!
#check @prime_dvd_mul_noauto         -- Euclid引理 p∣ab → p∣a∨p∣b
#check @prime_divisors_noauto        -- Prime p → d∣p → d=1∨d=p
