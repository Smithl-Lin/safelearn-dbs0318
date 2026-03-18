/-
  AI Math Proof Project — L1-01: Peano公理与自然数算术

  证明目标:
    1. 1 + 1 = 2
    2. 加法交换律: ∀ m n : ℕ, m + n = n + m
    3. 加法结合律: ∀ m n k : ℕ, (m + n) + k = m + (n + k)

  方法:
    - Part A: Mathlib自动化策略 (norm_num, simp, ring, omega)
    - Part B: 从Nat归纳定义手动证明 (展示Peano公理结构)
    - Part C: 乘法性质补充练习

  Lean 4中Nat的定义即Peano公理的编码:
    inductive Nat where
      | zero : Nat                -- 公理1: 0是自然数
      | succ (n : Nat) : Nat      -- 公理2: 每个自然数有后继

  加法在第二参数上递归:
    n + 0       = n               (Nat.add_zero)
    n + succ m  = succ (n + m)    (Nat.add_succ)

  状态: COMPLETE
  验收: 所有定理通过 #check，无 sorry
-/

import Mathlib.Tactic

-- ============================================================
-- Part A: 使用Mathlib自动化策略
-- 展示 norm_num / rfl / omega / ring / simp 五种核心策略
-- ============================================================

section AutomatedProofs

/-- 1 + 1 = 2 — norm_num: 数值归一化 -/
theorem one_plus_one_norm : 1 + 1 = 2 := by norm_num

/-- 1 + 1 = 2 — rfl: 定义展开后两侧相同 -/
theorem one_plus_one_rfl : 1 + 1 = 2 := rfl

/-- 加法交换律 — omega: 线性算术求解器 -/
theorem add_comm_auto (m n : ℕ) : m + n = n + m := by omega

/-- 加法结合律 — ring: 环公理求解器 -/
theorem add_assoc_auto (m n k : ℕ) : (m + n) + k = m + (n + k) := by ring

/-- n + 0 = n — simp: 化简 -/
theorem add_zero_auto (n : ℕ) : n + 0 = n := by simp

/-- 0 + n = n — simp: 化简 -/
theorem zero_add_auto (n : ℕ) : 0 + n = n := by simp

end AutomatedProofs

-- ============================================================
-- Part B: 从归纳定义手动证明
-- 仅使用 induction / rfl / rw — 不依赖自动化策略
-- 展示对Peano公理结构的理解
-- ============================================================

namespace Peano

/-- 引理: 0 + n = n
    需要归纳，因为加法在第二参数上递归，0+n 无法直接化简 -/
theorem zero_add (n : ℕ) : 0 + n = n := by
  induction n with
  | zero => rfl                     -- 基: 0 + 0 = 0 ✓
  | succ n ih =>
    rw [Nat.add_succ]               -- 0 + succ n = succ (0 + n)
    rw [ih]                         -- succ (0 + n) = succ n ✓

/-- 引理: succ m + n = succ (m + n)
    同样需要归纳 -/
theorem succ_add (m n : ℕ) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl                     -- succ m + 0 = succ (m + 0) ✓
  | succ n ih =>
    rw [Nat.add_succ, Nat.add_succ] -- 展开两侧的 + succ
    rw [ih]                         -- 应用归纳假设 ✓

/-- 定理: 加法交换律 m + n = n + m -/
theorem add_comm (m n : ℕ) : m + n = n + m := by
  induction n with
  | zero =>
    rw [Nat.add_zero]               -- m + 0 = m
    exact (zero_add m).symm         -- m = 0 + m ✓
  | succ n ih =>
    rw [Nat.add_succ]               -- m + succ n = succ (m + n)
    rw [ih]                         -- succ (m + n) = succ (n + m)
    exact (succ_add n m).symm       -- succ (n + m) = succ n + m ✓

/-- 定理: 加法结合律 (m + n) + k = m + (n + k) -/
theorem add_assoc (m n k : ℕ) : (m + n) + k = m + (n + k) := by
  induction k with
  | zero => rfl                     -- (m+n)+0 = m+(n+0) ✓
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ]
                                    -- 展开三处 + succ
    rw [ih]                         -- 应用归纳假设 ✓

/-- 1 + 1 = 2 — 手动展开注释
    1 = succ 0, 2 = succ (succ 0)
    succ 0 + succ 0
      = succ (succ 0 + 0)          by Nat.add_succ
      = succ (succ 0)              by Nat.add_zero
      = 2                          ✓ -/
theorem one_plus_one : 1 + 1 = 2 := rfl

/-- 后继单射性: succ m = succ n → m = n (Peano公理3) -/
theorem succ_injective (m n : ℕ) (h : Nat.succ m = Nat.succ n) : m = n :=
  Nat.succ.inj h

/-- 零不是后继: succ n ≠ 0 (Peano公理4) -/
theorem succ_ne_zero (n : ℕ) : Nat.succ n ≠ 0 :=
  Nat.succ_ne_zero n

end Peano

-- ============================================================
-- Part C: 乘法性质 — 综合策略练习
-- ============================================================

section MultiplicationProperties

/-- 乘法交换律 -/
theorem mul_comm_demo (m n : ℕ) : m * n = n * m := by ring

/-- 左分配律 -/
theorem left_distrib_demo (m n k : ℕ) : m * (n + k) = m * n + m * k := by ring

/-- 右分配律 -/
theorem right_distrib_demo (m n k : ℕ) : (m + n) * k = m * k + n * k := by ring

/-- 乘法结合律 -/
theorem mul_assoc_demo (m n k : ℕ) : (m * n) * k = m * (n * k) := by ring

/-- 综合算术验证 -/
theorem arithmetic_check : 2 + 3 = 5 ∧ 2 * 3 = 6 ∧ (1 + 2) * 3 = 9 := by
  constructor
  · norm_num
  constructor
  · norm_num
  · norm_num

end MultiplicationProperties

-- ============================================================
-- #check 验证 — 验收标准: 全部通过，无 sorry
-- ============================================================

-- Part A
#check @one_plus_one_norm    -- 1 + 1 = 2
#check @one_plus_one_rfl     -- 1 + 1 = 2
#check @add_comm_auto        -- ∀ (m n : ℕ), m + n = n + m
#check @add_assoc_auto       -- ∀ (m n k : ℕ), (m + n) + k = m + (n + k)
#check @add_zero_auto        -- ∀ (n : ℕ), n + 0 = n
#check @zero_add_auto        -- ∀ (n : ℕ), 0 + n = n

-- Part B (Peano手动证明)
#check @Peano.zero_add       -- ∀ (n : ℕ), 0 + n = n
#check @Peano.succ_add       -- ∀ (m n : ℕ), succ m + n = succ (m + n)
#check @Peano.add_comm       -- ∀ (m n : ℕ), m + n = n + m
#check @Peano.add_assoc      -- ∀ (m n k : ℕ), (m + n) + k = m + (n + k)
#check @Peano.one_plus_one   -- 1 + 1 = 2
#check @Peano.succ_injective -- succ m = succ n → m = n
#check @Peano.succ_ne_zero   -- succ n ≠ 0

-- Part C
#check @mul_comm_demo        -- ∀ (m n : ℕ), m * n = n * m
#check @left_distrib_demo    -- ∀ (m n k : ℕ), m * (n + k) = m * n + m * k
#check @right_distrib_demo   -- ∀ (m n k : ℕ), (m + n) * k = m * k + n * k
#check @mul_assoc_demo       -- ∀ (m n k : ℕ), m * n * k = m * (n * k)
#check @arithmetic_check     -- 2 + 3 = 5 ∧ 2 * 3 = 6 ∧ (1 + 2) * 3 = 9
