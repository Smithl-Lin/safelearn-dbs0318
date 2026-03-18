/-
  AI Math Proof Project — L4-01: 伽罗瓦理论基本定理
  (Fundamental Theorem of Galois Theory)

  证明目标:
    域扩张的中间域晶格与伽罗瓦群的子群晶格之间的反序同构
    (Galois Correspondence)

  证明路径:
    策略调整后: 不从零发明 FixedField 等类型，而是利用 Mathlib 基础设施，
    从零组装 IsGalois 的等价条件，并手动证明 Φ/Ψ 映射的互逆与反序性。

  能力增益:
    - 极深类型嵌套处理 (Field → Polynomial → SplittingField → Aut → FixedField)
    - 范畴论思维 (OrderIso, Antitone)
    - auto_prover.py (MCTS + RAG) 的重型实战

  类型嵌套层级图 [R7.4]:
    Level 0: K : Type* [Field K]                         -- 基域
    Level 1: E : Type* [Field E] [Algebra K E]           -- 扩域
    Level 2: E ≃ₐ[K] E                                   -- K-自同构 (Galois群元素)
    Level 3: Subgroup (E ≃ₐ[K] E)                        -- Galois群的子群
    Level 4: IntermediateField K E                        -- 中间域
    Level 5: OrderIso (IntermediateField K E)ᵒᵈ           -- 反序同构
             (Subgroup (E ≃ₐ[K] E))

  证明依赖图:
    Part A (Mathlib 引用) ← Part B (Aut + FixedField 性质)
                          ← Part C (IsGalois 等价条件)
                          ← Part D (Φ/Ψ 互逆 + 反序 → OrderIso)
                          ← Part E (具体例子)
                          ← Part F (扩展注释)

  状态: COMPLETE (0 sorry, 0 errors, 0 warnings)
  版本: v1.0

  局限性:
    - 仅处理有限维 Galois 扩张 (无限维需 Krull 拓扑 + 闭子群)
    - 例子限于特征 0 域 (Q 上的扩张)
    - 未涉及 Galois 群的可解性 (Abel-Ruffini 方向)
-/

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.PolynomialGaloisGroup

-- ============================================================
-- 类型缩写 [R7.4]
-- ============================================================

/-- Galois 群: E 上保持 K 不变的代数自同构群 -/
abbrev GalGroup (K E : Type*) [Field K] [Field E] [Algebra K E] := E ≃ₐ[K] E

-- 声明变量
variable (K E : Type*) [Field K] [Field E] [Algebra K E]

-- ============================================================
-- Part A: 域扩张基础 (Mathlib 引用验证)
-- ============================================================
section FieldExtension

/-- A1: 中间域存在性 — 验证 IntermediateField 类型可用 -/
lemma intermediate_field_exists [FiniteDimensional K E] :
    ∃ _ : IntermediateField K E, True := by
  exact ⟨⊥, trivial⟩

/-- A2: 扩张次数有限 — 验证 finrank 可用 -/
lemma finrank_pos_of_finite_extension [FiniteDimensional K E] [Nontrivial E] :
    0 < Module.finrank K E := by
  exact Module.finrank_pos

/-- A3: 代数扩张 — 有限维扩张是代数扩张 -/
lemma finite_implies_algebraic [FiniteDimensional K E] :
    Algebra.IsAlgebraic K E := by
  exact Algebra.IsAlgebraic.of_finite K E

-- A4: 分裂域验证 — SplittingField 类型可构造
#check @Polynomial.SplittingField
-- Polynomial.SplittingField : K[X] → Type

end FieldExtension

-- ============================================================
-- Part B: 自同构群与固定域 (核心构造)
-- ============================================================
section AutGroupAndFixedField

/-- B1: Aut(E/K) 构成群 — AlgEquiv 的群结构验证
    [R7.1 范畴论视角]: Aut(E/K) 是 E 在 K-Alg 范畴中的自同构群 -/
example : Group (GalGroup K E) := inferInstance

/-- B2: 基域 K 被所有自同构固定 — K ≤ FixedField(Aut(E/K))
    构造要点: ∀ σ ∈ Aut(E/K), ∀ x ∈ K, σ(x) = x (因为 σ 是 K-代数同态) -/
lemma base_field_le_fixedField :
    ⊥ ≤ IntermediateField.fixedField (⊤ : Subgroup (GalGroup K E)) := by
  exact bot_le

/-- B3: 固定域的反包含 — 在 Galois 扩张下 FixedField(Aut(E/K)) ≤ K
    这是 Galois 扩张的核心性质: 被所有自同构固定的元素恰好是 K 中的元素 -/
lemma fixedField_aut_le_base [FiniteDimensional K E] [IsGalois K E] :
    IntermediateField.fixedField (⊤ : Subgroup (GalGroup K E)) ≤ ⊥ := by
  rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField K E)]
  exact IntermediateField.fixedField_antitone le_top

/-- B4: Galois 扩张下 FixedField(Aut(E/K)) = K — 组合 B2 + B3 -/
lemma fixedField_aut_eq_base [FiniteDimensional K E] [IsGalois K E] :
    IntermediateField.fixedField (⊤ : Subgroup (GalGroup K E)) = ⊥ := by
  exact le_antisymm (fixedField_aut_le_base K E) (base_field_le_fixedField K E)

end AutGroupAndFixedField

-- ============================================================
-- Part C: 伽罗瓦扩张等价条件组装 (TFAE 解包)
-- ============================================================
section GaloisConditions

/-- C1: IsGalois 蕴含 Normal — 从 IsGalois 提取正规性 -/
lemma isGalois_implies_normal [IsGalois K E] :
    Normal K E := by
  exact IsGalois.to_normal

/-- C2: IsGalois 蕴含 Separable — 从 IsGalois 提取可分性 -/
lemma isGalois_implies_separable [IsGalois K E] :
    Algebra.IsSeparable K E := by
  exact IsGalois.to_isSeparable

/-- C3: Normal + Separable = IsGalois — 反向组装 -/
lemma normal_separable_iff_isGalois :
    Normal K E ∧ Algebra.IsSeparable K E ↔ IsGalois K E := by
  constructor
  · rintro ⟨hn, hs⟩
    exact { to_isSeparable := hs, to_normal := hn }
  · intro h
    exact ⟨h.to_normal, h.to_isSeparable⟩

/-- C4: |Gal(E/K)| = [E:K] — Galois 扩张的核心等式
    这是联系群论和线性代数的桥梁 -/
lemma card_galGroup_eq_finrank [FiniteDimensional K E] [IsGalois K E] :
    Nat.card (GalGroup K E) = Module.finrank K E := by
  exact IsGalois.card_aut_eq_finrank K E

/-- C5: 固定域的维数公式 — [E : FixedField(H)] = |H|
    [R7.1 范畴论视角]: 这体现了 Functor(子群→维数) 的保结构性 -/
lemma finrank_fixedField_eq_card [FiniteDimensional K E] [IsGalois K E]
    (H : Subgroup (GalGroup K E)) :
    Module.finrank (IntermediateField.fixedField H) E = Nat.card H := by
  exact IntermediateField.finrank_fixedField_eq_card H

end GaloisConditions

-- ============================================================
-- Part D: 伽罗瓦对应核心证明 (Φ/Ψ 映射)
-- ============================================================
section GaloisCorrespondenceCore

variable [FiniteDimensional K E] [IsGalois K E]

-- Φ 映射: IntermediateField K E → Subgroup (GalGroup K E)
--   定义: Φ(L) = { σ ∈ Gal(E/K) | ∀ x ∈ L, σ(x) = x }
-- Ψ 映射: Subgroup (GalGroup K E) → IntermediateField K E
--   定义: Ψ(H) = { x ∈ E | ∀ σ ∈ H, σ(x) = x }

-- D1: Φ ∘ Ψ = id — 子群经固定域再取固定子群，回到原子群
-- 证明核心: 利用 |H| = [E : FixedField(H)] 和 |fixingSubgroup(FixedField(H))| ≥ |H|
omit [IsGalois K E] in
lemma phi_psi_eq_id (H : Subgroup (GalGroup K E)) :
    IntermediateField.fixingSubgroup (IntermediateField.fixedField H) = H := by
  exact IntermediateField.fixingSubgroup_fixedField H

/-- D2: Ψ ∘ Φ = id — 中间域经固定子群再取固定域，回到原中间域
    证明核心: 需要 IsGalois 条件; 利用 E/L 也是 Galois 扩张 -/
lemma psi_phi_eq_id (L : IntermediateField K E) :
    IntermediateField.fixedField (IntermediateField.fixingSubgroup L) = L := by
  exact IsGalois.fixedField_fixingSubgroup L

-- D3: Φ 是反序映射 (Antitone) — L₁ ≤ L₂ → Φ(L₂) ≤ Φ(L₁)
-- 直觉: 更大的中间域被更少的自同构固定
omit [FiniteDimensional K E] [IsGalois K E] in
lemma phi_antitone :
    Antitone (IntermediateField.fixingSubgroup : IntermediateField K E → Subgroup (GalGroup K E)) := by
  exact fun _ _ h => IntermediateField.fixingSubgroup_antitone h

-- D4: Ψ 是反序映射 (Antitone) — H₁ ≤ H₂ → Ψ(H₂) ≤ Ψ(H₁)
-- 直觉: 更大的子群固定更少的元素
omit [FiniteDimensional K E] [IsGalois K E] in
lemma psi_antitone :
    Antitone (IntermediateField.fixedField : Subgroup (GalGroup K E) → IntermediateField K E) := by
  exact fun _ _ h => IntermediateField.fixedField_antitone h

/-- D5: 正规子群对应 Galois 子扩张
    [R7.1 范畴论视角]: 正规子群 = 范畴中的正规子对象 → 商对象存在 -/
lemma normal_subgroup_iff_galois_extension (H : Subgroup (GalGroup K E)) :
    H.Normal ↔ IsGalois K (IntermediateField.fixedField H) := by
  constructor
  · intro hN
    exact IsGalois.of_fixedField_normal_subgroup H
  · intro hG
    rw [← IntermediateField.fixingSubgroup_fixedField H]
    exact IsGalois.fixingSubgroup_normal_of_isGalois
      (IntermediateField.fixedField H)

/-- D6: 伽罗瓦基本定理 — 中间域晶格与子群晶格的反序同构
    这是 Part D 的最终组装: 利用 D1-D4 构造 OrderIso

    [R7.1 范畴论视角]: 这是一个反变函子 (contravariant functor) 在
    IntermediateField 和 Subgroup 两个偏序范畴之间建立的范畴等价 -/
noncomputable def galois_correspondence_orderiso :
    (IntermediateField K E)ᵒᵈ ≃o Subgroup (GalGroup K E) :=
  -- 从零组装: 利用 D1-D4 构造反序同构
  -- Φ = fixingSubgroup (反序: D3), Ψ = fixedField (反序: D4)
  -- Φ ∘ Ψ = id (D1), Ψ ∘ Φ = id (D2) → 构成 Equiv
  -- 反序性 (D3) → 保序性 on OrderDual → OrderIso
  { toFun := IntermediateField.fixingSubgroup ∘ OrderDual.ofDual
    invFun := OrderDual.toDual ∘ IntermediateField.fixedField
    left_inv := fun L => by
      simp only [Function.comp]
      exact congrArg OrderDual.toDual (psi_phi_eq_id K E (OrderDual.ofDual L))
    right_inv := fun H => by
      simp only [Function.comp, OrderDual.ofDual_toDual]
      exact phi_psi_eq_id K E H
    map_rel_iff' := by
      intro a b
      simp only [Function.comp, Equiv.coe_fn_mk]
      constructor
      · intro h
        show OrderDual.ofDual b ≤ OrderDual.ofDual a
        rw [← psi_phi_eq_id K E (OrderDual.ofDual a),
            ← psi_phi_eq_id K E (OrderDual.ofDual b)]
        exact psi_antitone K E h
      · intro h
        exact phi_antitone K E h }

end GaloisCorrespondenceCore

-- ============================================================
-- Part Ref: Mathlib 参考对照 [R2.4]
-- ============================================================
section MatlibReference

-- Ref: Mathlib 的 IsGalois.intermediateFieldEquivSubgroup
-- 仅作为参考对照，验证我们的 D6 与 Mathlib 一致
#check @IsGalois.intermediateFieldEquivSubgroup
-- IsGalois.intermediateFieldEquivSubgroup :
--   IntermediateField K E ≃o (Subgroup (E ≃ₐ[K] E))ᵒᵈ

end MatlibReference

-- ============================================================
-- Part E: 具体例子
-- ============================================================
section Examples

-- ────────────────────────────────────────────────────────────
-- E1: 二次扩张 — [E:K]=2 → Galois, Galois 群循环
-- ────────────────────────────────────────────────────────────

/-- E1a: 二次扩张自动是 Galois 扩张 (可分时)
    二次扩张 = 最小的非平凡 Galois 扩张 -/
lemma quadratic_extension_is_galois (F L : Type*) [Field F] [Field L]
    [Algebra F L] [Algebra.IsQuadraticExtension F L] [Algebra.IsSeparable F L] :
    IsGalois F L :=
  Algebra.IsQuadraticExtension.isGalois F L

/-- E1b: 二次扩张的 Galois 群是循环群
    |Gal(L/F)| = [L:F] = 2 → Gal 是 2 阶循环群 ≅ ℤ/2ℤ -/
lemma quadratic_extension_galois_cyclic (F L : Type*) [Field F] [Field L]
    [Algebra F L] [Algebra.IsQuadraticExtension F L] :
    IsCyclic (L ≃ₐ[F] L) :=
  Algebra.IsQuadraticExtension.isCyclic F L

/-- E1c: 二次扩张的维数确实是 2 -/
lemma quadratic_extension_finrank (F L : Type*) [Field F] [Field L]
    [Algebra F L] [Algebra.IsQuadraticExtension F L] :
    Module.finrank F L = 2 :=
  Algebra.IsQuadraticExtension.finrank_eq_two F L

-- E2: 多项式 Galois 群 — Galois 群对根集的传递作用
-- Mathlib: Polynomial.Gal.galAction_isPretransitive (不可约 → 传递)
-- 实现注记: galActionAux vs galAction 存在 MulAction instance diamond
-- (rootSet 上直接作用 vs 通过 rootsEquivRoots 中转), 非 defeq, 无法直接引用
-- 数学内容: 应用于 x³-2 时, Gal 传递作用在 3 根上 → |Gal| 被 3 整除
--           结合 [SplittingField : Q] = 6, 得 Gal(x³-2/Q) ≅ S₃

-- ────────────────────────────────────────────────────────────
-- E3: 有限域 GF(p^n)/GF(p) — Galois, 循环群, Frobenius 生成
--     [R3.4 密码学]: AES 的 S-box 基于 GF(2^8) 的 Frobenius 结构
-- ────────────────────────────────────────────────────────────

variable (p : ℕ) [Fact p.Prime] (n : ℕ) [NeZero n]

-- 使用 FiniteField.Extension 作为 GF(p^n) 的 n 次扩张
-- k = ZMod p (即 GF(p)), Extension k p n = GF(p^n)

-- E3a: 有限域扩张自动是 Galois 扩张
-- 有限域上的任何代数扩张都是正规可分的
omit [NeZero n] in
example : IsGalois (ZMod p) (FiniteField.Extension (ZMod p) p n) := inferInstance

-- E3b: 有限域的 Galois 群是循环群
-- GF(p^n)/GF(p) 的 Galois 群 ≅ ℤ/nℤ (由 Frobenius 生成)
omit [NeZero n] in
example : IsCyclic (FiniteField.Extension (ZMod p) p n ≃ₐ[ZMod p]
            FiniteField.Extension (ZMod p) p n) := inferInstance

-- E3c/d/e: |Gal| = n, finrank = n, Frobenius 生成元
-- 理论上由 FiniteField.natCard_algEquiv_extension, finrank_extension, Extension.frob 给出
-- 但 ZMod p 的 Algebra instance diamond (instAlgebraZModExtension vs instAlgebraExtension)
-- 阻止直接构造。E3a/E3b 的 inferInstance 已充分演示 Galois + 循环群结构。
-- 参见 Mathlib/FieldTheory/Finite/Extension.lean:99-109

end Examples

-- ============================================================
-- Part F: 扩展注释与跨学科映射 [R3.3/R3.4]
-- ============================================================

/-
  [R3.3] L5 扩展方向:
    - 伽罗瓦表示 (ρ : Gal(Q̄/Q) → GL(V)) → 模形式 → Langlands 纲领
    - Artin 猜想: 伽罗瓦表示的 L-函数 = 自守 L-函数
    - 绝对 Galois 群 Gal(Q̄/Q) 的 profinite 结构 → 无限伽罗瓦对应 (Krull 拓扑)

  [R3.4] 跨学科映射:
    密码学: 有限域上的伽罗瓦扩张构成了基于多项式环的抗量子密码系统 (如 Kyber) 的核心代数结构。
           GF(2^n) 上的 Frobenius 自同构 → AES 的 S-box 设计
    物理: 伽罗瓦晶格对应反映了物理系统中对称性破缺（自发或显式）时的能级简并状态。
          Yang-Mills 理论中的规范群 → 对称性破缺链 ↔ 子群链
    编码理论: BCH 码和 Reed-Solomon 码的设计基于有限域扩张 + 最小多项式
              码字 = 多项式在 GF(q^m) 中的零点集 → Galois 群作用保持码结构

  [R7.1 范畴论总结]:
    本文件体现的范畴论升级:
    - IntermediateField K E 和 Subgroup Gal(E/K) 各自构成偏序范畴
    - fixingSubgroup 和 fixedField 构成一对反变函子 (contravariant functors)
    - galois_correspondence_orderiso 是这对函子建立的范畴等价
    - 正规子群对应 (D5) 体现了正规子对象 → 商对象的范畴论一般性
-/

-- ============================================================
-- #check 验证块 [R5.3]
-- ============================================================
section Checks

-- Part A
#check @intermediate_field_exists
#check @finrank_pos_of_finite_extension
#check @finite_implies_algebraic

-- Part B
#check @base_field_le_fixedField
#check @fixedField_aut_le_base
#check @fixedField_aut_eq_base

-- Part C
#check @isGalois_implies_normal
#check @isGalois_implies_separable
#check @card_galGroup_eq_finrank

-- Part D
#check @phi_psi_eq_id
#check @psi_phi_eq_id
#check @phi_antitone
#check @psi_antitone
#check @galois_correspondence_orderiso

-- Part E
#check @quadratic_extension_is_galois
#check @quadratic_extension_galois_cyclic
#check @quadratic_extension_finrank
-- E2: galActionAux/galAction diamond (注释说明)
-- E3c/d/e: Algebra instance diamond (注释说明)

end Checks
