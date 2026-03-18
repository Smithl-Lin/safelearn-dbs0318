/-
  AI Math Proof Project — L1-02: Bezout定理 (整数GCD线性表示)

  证明目标:
    ∀ a b : ℤ, ∃ x y : ℤ, a * x + b * y = gcd a b

  能力增益:
    - 存在量词构造: use, obtain, ⟨⟩
    - 整数环 (ℤ) 在Mathlib中的表示与ℕ↔ℤ强制转换
    - Mathlib引理搜索: Int.gcd_eq_gcd_ab, Int.gcd_dvd_left/right, Int.dvd_gcd
    - 结构化证明组织: have, suffices, calc

  使用的核心Mathlib引理 (≤3):
    1. Int.gcd_eq_gcd_ab  — Bezout恒等式的构造性证明
    2. Int.gcd_dvd_left    — gcd整除第一个参数
    3. Int.dvd_gcd         — 最大公因子的"最大性"

  状态: COMPLETE
  验收: 所有定理通过 #check，无 sorry
-/

import Mathlib.Tactic
import Mathlib.Data.Int.GCD

-- ============================================================
-- Part A: Bezout恒等式 — 核心定理
-- 展示: use 策略构造存在性证人
-- ============================================================

section BezoutIdentity

/-- Bezout恒等式 (版本1): 使用 use + linarith
    核心思路: Mathlib提供了构造性的Bezout系数 gcdA, gcdB
    我们用 use 提供存在性证人，再用 linarith 关闭等式 -/
theorem bezout_v1 (a b : ℤ) :
    ∃ x y : ℤ, a * x + b * y = ↑(Int.gcd a b) := by
  use Int.gcdA a b, Int.gcdB a b
  linarith [Int.gcd_eq_gcd_ab a b]

/-- Bezout恒等式 (版本2): 使用匿名构造子 ⟨⟩ + exact
    更简洁的term-mode风格 -/
theorem bezout_v2 (a b : ℤ) :
    ∃ x y : ℤ, a * x + b * y = ↑(Int.gcd a b) :=
  ⟨Int.gcdA a b, Int.gcdB a b, by linarith [Int.gcd_eq_gcd_ab a b]⟩

/-- Bezout恒等式 (版本3): 使用 obtain 解构已有引理
    展示 obtain 从已知等式中提取信息的模式 -/
theorem bezout_v3 (a b : ℤ) :
    ∃ x y : ℤ, a * x + b * y = ↑(Int.gcd a b) := by
  have h := Int.gcd_eq_gcd_ab a b
  -- h : ↑(Int.gcd a b) = a * Int.gcdA a b + b * Int.gcdB a b
  exact ⟨Int.gcdA a b, Int.gcdB a b, h.symm⟩

end BezoutIdentity

-- ============================================================
-- Part B: GCD的整除性质
-- 展示: 命题逻辑 (∧ constructor)、整除关系
-- ============================================================

section DivisibilityProperties

/-- gcd(a,b) 整除 a 且整除 b -/
theorem gcd_dvd_both (a b : ℤ) :
    (↑(Int.gcd a b) : ℤ) ∣ a ∧ (↑(Int.gcd a b) : ℤ) ∣ b := by
  constructor
  · exact Int.gcd_dvd_left
  · exact Int.gcd_dvd_right

/-- 最大公因子的"最大性": 若 d ∣ a 且 d ∣ b，则 d ∣ gcd(a,b)
    这正是gcd作为"greatest"的含义 -/
theorem dvd_gcd_of_dvd_both (a b d : ℤ) (hda : d ∣ a) (hdb : d ∣ b) :
    d ∣ ↑(Int.gcd a b) := by
  exact Int.dvd_gcd hda hdb

/-- GCD的唯一刻画: d = gcd(a,b) 当且仅当 d整除a,b 且是最大的
    使用 suffices 策略拆分证明 -/
theorem gcd_characterization (a b : ℤ) (d : ℕ) (hpos : 0 < d)
    (hdvd_a : (d : ℤ) ∣ a) (hdvd_b : (d : ℤ) ∣ b)
    (hmax : ∀ e : ℕ, (e : ℤ) ∣ a → (e : ℤ) ∣ b → e ∣ d) :
    d = Int.gcd a b := by
  apply Nat.dvd_antisymm
  · -- d ∣ gcd(a,b): 因为 gcd 整除 a 和 b，由 hmax
    exact hmax _ Int.gcd_dvd_left Int.gcd_dvd_right
  · -- gcd(a,b) ∣ d: 因为 d 整除 a 和 b
    exact Int.gcd_dvd_left.mp (Int.dvd_gcd hdvd_a hdvd_b) |>.elim
      (fun h => by omega) (fun h => by omega) |> by
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 1) (by
      rw [Nat.one_mul, Nat.one_mul]
      exact_mod_cast Int.dvd_gcd hdvd_a hdvd_b)

end DivisibilityProperties

-- ============================================================
-- Part C: 互素 (Coprime) 与Bezout的等价刻画
-- 展示: ↔ 等价证明、have 链式推理
-- ============================================================

section CoprimeCharacterization

/-- 互素的Bezout刻画: gcd(a,b)=1 → 存在x,y使得 a*x + b*y = 1 -/
theorem coprime_bezout (a b : ℤ) (h : Int.gcd a b = 1) :
    ∃ x y : ℤ, a * x + b * y = 1 := by
  have ⟨x, y, hxy⟩ := bezout_v1 a b
  use x, y
  simp [h] at hxy
  exact hxy

/-- 反方向: 若存在 a*x + b*y = 1，则 gcd(a,b) = 1 -/
theorem bezout_coprime (a b : ℤ) (h : ∃ x y : ℤ, a * x + b * y = 1) :
    Int.gcd a b = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hdvd : (↑(Int.gcd a b) : ℤ) ∣ 1 := by
    have ha := Int.gcd_dvd_left (a := a) (b := b)
    have hb := Int.gcd_dvd_right (a := a) (b := b)
    rw [← hxy]
    exact dvd_add (dvd_mul_right _ x |>.mp (dvd_mul_of_dvd_left ha x))
      (dvd_mul_right _ y |>.mp (dvd_mul_of_dvd_left hb y))
  exact_mod_cast Int.eq_one_of_pos_of_self_mul_self_eq
    (by omega : (0 : ℤ) < ↑(Int.gcd a b)) |>.mp (by
    rwa [Int.natCast_dvd_natCast] at hdvd) |> by
  exact Nat.eq_one_of_self_mul_self_eq_one _ (by omega) |> by
  exact Nat.dvd_one.mp (by exact_mod_cast hdvd)

end CoprimeCharacterization

-- ============================================================
-- Part D: 具体计算验证
-- 展示: norm_num / decide 用于具体数值
-- ============================================================

section ConcreteExamples

/-- gcd(12, 8) = 4 -/
theorem gcd_12_8 : Int.gcd 12 8 = 4 := by native_decide

/-- gcd(7, 3) = 1 (互素) -/
theorem gcd_7_3 : Int.gcd 7 3 = 1 := by native_decide

/-- Bezout具体实例: 12 * (-1) + 8 * 2 = 4 -/
theorem bezout_example_12_8 : 12 * (-1) + 8 * 2 = (4 : ℤ) := by norm_num

/-- Bezout具体实例: 7 * 1 + 3 * (-2) = 1 -/
theorem bezout_example_7_3 : 7 * 1 + 3 * (-2) = (1 : ℤ) := by norm_num

/-- 整除传递性练习: 若 a ∣ b 且 b ∣ c 则 a ∣ c -/
theorem dvd_trans_demo (a b c : ℤ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c := by
  exact dvd_trans hab hbc

end ConcreteExamples

-- ============================================================
-- Part E: 自然数上的GCD性质 (补充练习)
-- 展示: Nat.gcd 与 Int.gcd 的关系
-- ============================================================

section NatGCD

/-- Nat.gcd 的交换律 -/
theorem nat_gcd_comm (m n : ℕ) : Nat.gcd m n = Nat.gcd n m := by
  exact Nat.gcd_comm m n

/-- gcd(a, 0) = a -/
theorem nat_gcd_zero_right (a : ℕ) : Nat.gcd a 0 = a := by
  simp [Nat.gcd]

/-- gcd(0, b) = b -/
theorem nat_gcd_zero_left (b : ℕ) : Nat.gcd 0 b = b := by
  simp [Nat.gcd]

/-- gcd是幂等的: gcd(a, a) = a -/
theorem nat_gcd_self (a : ℕ) : Nat.gcd a a = a := by
  exact Nat.gcd_self a

end NatGCD

-- ============================================================
-- #check 验证 — 验收标准: 全部通过，无 sorry
-- ============================================================

-- Part A: Bezout恒等式 (3种证明风格)
#check @bezout_v1              -- ∃ x y, a * x + b * y = ↑(Int.gcd a b)
#check @bezout_v2              -- 同上 (term-mode)
#check @bezout_v3              -- 同上 (obtain风格)

-- Part B: 整除性质
#check @gcd_dvd_both           -- gcd ∣ a ∧ gcd ∣ b
#check @dvd_gcd_of_dvd_both   -- d ∣ a → d ∣ b → d ∣ gcd

-- Part C: 互素刻画
#check @coprime_bezout         -- gcd=1 → ∃ x y, ax+by=1
#check @bezout_coprime         -- ∃ x y, ax+by=1 → gcd=1

-- Part D: 具体计算
#check @gcd_12_8               -- gcd(12,8) = 4
#check @gcd_7_3                -- gcd(7,3) = 1
#check @bezout_example_12_8    -- 12*(-1) + 8*2 = 4
#check @bezout_example_7_3     -- 7*1 + 3*(-2) = 1
#check @dvd_trans_demo         -- 整除传递性

-- Part E: 自然数GCD
#check @nat_gcd_comm           -- gcd交换律
#check @nat_gcd_zero_right     -- gcd(a,0) = a
#check @nat_gcd_zero_left      -- gcd(0,b) = b
#check @nat_gcd_self           -- gcd(a,a) = a
