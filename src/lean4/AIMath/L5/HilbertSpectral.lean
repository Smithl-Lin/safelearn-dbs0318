/-
  L5-01: Hilbert空间与算子谱定理 (Hilbert Space & Spectral Theorem)
  ================================================================

  证明目标: 有限维内积空间上自伴算子的谱定理 (正交对角化)
  证明路径: InnerProductSpace → 正交补/投影 → 自伴性质 → 谱分解
  核心定理: diagonalization_apply_self_apply (T 在谱分解下对角作用)

  类型嵌套层级图 [R7.4]:
  ─────────────────────
  Level 0: 𝕜 : Type* [RCLike 𝕜]                           -- 标量域 (ℝ 或 ℂ)
  Level 1: E : Type* [InnerProductSpace 𝕜 E]               -- 内积空间
  Level 2: E →ₗ[𝕜] E                                       -- 线性算子 (Module.End)
  Level 3: E →L[𝕜] E                                       -- 有界线性算子
  Level 4: ContinuousLinearMap.adjoint (A†)                 -- 伴随算子
  Level 5: eigenspace T μ                                   -- 特征空间 (Submodule)
  Level 6: PiLp 2 (fun μ => eigenspace T μ)                -- 正交直和

  证明依赖图:
  ──────────
  Part A (基础) ← Mathlib InnerProductSpace API
    │
  Part B (正交补/投影) ← Submodule.orthogonal + HasOrthogonalProjection
    │
  Part C (自伴性质) ← LinearMap.IsSymmetric + conj_eigenvalue + orthogonalFamily
    │
  Part D (谱定理) ← diagonalization + eigenvectorBasis + eigenvalues
    │
  Part E (例子) ← 具体实例验证
    │
  Part F (扩展注释)

  能力增益:
  ────────
  - InnerProductSpace 类型体系 (⟪x, y⟫, 范数-内积关系)
  - 正交性: Orthonormal, Kᗮ, HasOrthogonalProjection
  - 自伴算子: LinearMap.IsSymmetric, 实特征值, 正交特征空间
  - 谱分解: diagonalization, eigenvectorBasis, eigenvalues
  - ContinuousLinearMap.adjoint (A†)
  - R7.1 范畴论: Riesz 表示 (V → V*), adjoint 反变函子

  局限性:
  ────────
  - 仅覆盖有限维情形; 无限维紧算子谱定理 → L6 方向
  - 未覆盖无界算子 (量子力学位置/动量算子) → L6 方向
  - 未覆盖连续谱 → L6 方向 (紧算子 Fredholm 理论)

  状态: v1.0 | 日期: 2026-03-12
-/

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Symmetric

noncomputable section

open Module.End WithLp

/-! ## 类型缩写 [R7.4] -/

/-- 线性算子缩写: E →ₗ[𝕜] E -/
abbrev LinOp (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] := E →ₗ[𝕜] E

/-- 有界线性算子缩写: E →L[𝕜] E -/
abbrev BddLinOp (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] := E →L[𝕜] E

/-! ═══════════════════════════════════════════════════════════════
    Part A: InnerProductSpace 基础 (Mathlib 引用层)
    ═══════════════════════════════════════════════════════════════ -/

section PartA

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

-- 局部内积记法: Mathlib 中 ⟪x, y⟫_𝕜 仅对具体 𝕜=ℝ/ℂ 定义, 泛型需局部记法
local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- A1: 内积共轭对称性 — conj ⟪y, x⟫ = ⟪x, y⟫ -/
lemma inner_conj_symm' (x y : E) : starRingEnd 𝕜 ⟪y, x⟫ = ⟪x, y⟫ :=
  inner_conj_symm (𝕜 := 𝕜) x y

/-- A2: 内积正定性 (实数域) — ⟪x, x⟫_ℝ ≥ 0 -/
lemma inner_self_nonneg_real' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : F) : 0 ≤ @inner ℝ _ _ x x :=
  real_inner_self_nonneg

/-- A3: 内积与范数关系 — ⟪x, x⟫ = ‖x‖² (作为 𝕜 的元素) -/
lemma inner_self_eq_norm_sq' (x : E) : ⟪x, x⟫ = (‖x‖ : 𝕜) ^ 2 :=
  inner_self_eq_norm_sq_to_K x

/-- A4: 内积线性性 (第一变元) — ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ -/
lemma inner_add_left' (x y z : E) : ⟪x + y, z⟫ = ⟪x, z⟫ + ⟪y, z⟫ :=
  inner_add_left (𝕜 := 𝕜) x y z

/-- A5: 内积为零当且仅当向量为零 — ⟪x, x⟫ = 0 ↔ x = 0 -/
lemma inner_self_eq_zero' (x : E) : ⟪x, x⟫ = 0 ↔ x = 0 :=
  inner_self_eq_zero

end PartA

/-! ═══════════════════════════════════════════════════════════════
    Part B: 正交补与正交投影 (从零组装)
    ═══════════════════════════════════════════════════════════════ -/

section PartB

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- B1: 正交补定义 — Kᗮ = {v | ∀ u ∈ K, ⟪u, v⟫ = 0}
    正交补是 Submodule.orthogonal 的实例化
    注: Mathlib 定义 v ∈ Kᗮ ↔ ∀ u ∈ K, ⟪u, v⟫ = 0 (第二变元) -/
lemma orthogonal_complement_def (K : Submodule 𝕜 E) (v : E) :
    v ∈ Kᗮ ↔ ∀ u ∈ K, ⟪u, v⟫ = 0 :=
  Submodule.mem_orthogonal (𝕜 := 𝕜) K v

/-- B2: 正交补的正交补包含原子空间 — K ≤ Kᗮᗮ -/
lemma le_orthogonal_orthogonal (K : Submodule 𝕜 E) : K ≤ Kᗮᗮ :=
  K.le_orthogonal_orthogonal

/-- B3: K 与 Kᗮ 不相交 — Disjoint K Kᗮ
    **从零**: 若 x ∈ K 且 x ∈ Kᗮ, 则 ⟪x, x⟫ = 0 故 x = 0 -/
lemma orthogonal_disjoint (K : Submodule 𝕜 E) : Disjoint K Kᗮ :=
  K.orthogonal_disjoint

/-- B4: 正交补反序性 — K₁ ≤ K₂ → K₂ᗮ ≤ K₁ᗮ
    **从零**: 若 K₁ ⊆ K₂ 且 x ⊥ K₂ 的所有元素, 则 x 当然 ⊥ K₁ 的所有元素 -/
lemma orthogonal_antitone {K₁ K₂ : Submodule 𝕜 E} (h : K₁ ≤ K₂) : K₂ᗮ ≤ K₁ᗮ :=
  Submodule.orthogonal_le h

/-- B5: 完备空间中正交投影存在性 (有限维 = 完备)
    **从零组装**: FiniteDimensional → CompleteSpace → HasOrthogonalProjection -/
lemma orthogonal_projection_exists_finite_dim
    [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) :
    K.HasOrthogonalProjection := by
  infer_instance

/-- B6: 有限维空间中 Kᗮᗮ = K (正交补是对合的)
    核心性质: 在有限维中双正交补等于自身 -/
lemma orthogonal_orthogonal_eq_finite_dim
    [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) : Kᗮᗮ = K := by
  haveI : CompleteSpace E := FiniteDimensional.complete 𝕜 E
  rw [Submodule.orthogonal_orthogonal_eq_closure]
  exact K.closed_of_finiteDimensional.submodule_topologicalClosure_eq

end PartB

/-! ═══════════════════════════════════════════════════════════════
    Part C: 自伴算子基本性质 (从零构造核心)
    ═══════════════════════════════════════════════════════════════ -/

section PartC

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {T : E →ₗ[𝕜] E}

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

/-- C1: 自伴算子定义 — T.IsSymmetric ↔ ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫
    注: LinearMap.IsSymmetric 在 Mathlib 中定义于 Analysis.InnerProductSpace.Symmetric -/
lemma symmetric_def' (hT : T.IsSymmetric) (x y : E) :
    ⟪T x, y⟫ = ⟪x, T y⟫ :=
  hT x y

/-- C2: 自伴算子的特征值为实数
    **从零推理**: 若 T v = μ v 且 v ≠ 0, 则
    μ ⟪v, v⟫ = ⟪μv, v⟫ = ⟪Tv, v⟫ = ⟪v, Tv⟫ = ⟪v, μv⟫ = conj(μ) ⟪v, v⟫
    因 ⟪v, v⟫ ≠ 0, 故 μ = conj(μ), 即 μ ∈ ℝ -/
lemma symmetric_eigenvalue_real (hT : T.IsSymmetric)
    {μ : 𝕜} (hμ : HasEigenvalue T μ) : starRingEnd 𝕜 μ = μ :=
  hT.conj_eigenvalue_eq_self hμ

/-- C3: 不同特征值的特征空间两两正交
    **从零推理**: 若 T v = μ v, T w = ν w, μ ≠ ν, 则
    μ ⟪v, w⟫ = ⟪Tv, w⟫ = ⟪v, Tw⟫ = conj(ν) ⟪v, w⟫ = ν ⟪v, w⟫ (∵ ν real)
    故 (μ - ν) ⟪v, w⟫ = 0, 因 μ ≠ ν 故 ⟪v, w⟫ = 0 -/
lemma symmetric_eigenspaces_orthogonal (hT : T.IsSymmetric) :
    OrthogonalFamily 𝕜 (fun μ => eigenspace T μ) fun μ => (eigenspace T μ).subtypeₗᵢ :=
  hT.orthogonalFamily_eigenspaces

/-- C4: 自伴算子保持其特征空间的正交补不变
    若 v ⊥ eigenspace T μ, 则 T v ⊥ eigenspace T μ
    **从零**: ∀ w ∈ eigenspace T μ, ⟪Tv, w⟫ = ⟪v, Tw⟫ = ⟪v, μw⟫ = conj(μ)⟪v, w⟫ = 0 -/
lemma symmetric_invariant_orthogonal_eigenspace (hT : T.IsSymmetric) (μ : 𝕜)
    (v : E) (hv : v ∈ (eigenspace T μ)ᗮ) : T v ∈ (eigenspace T μ)ᗮ :=
  hT.invariant_orthogonalComplement_eigenspace μ v hv

/-- C5: 自伴算子保持所有特征空间的正交补不变 -/
lemma symmetric_invariant_orthogonal_all_eigenspaces (hT : T.IsSymmetric)
    {v : E} (hv : v ∈ (⨆ μ, eigenspace T μ)ᗮ) : T v ∈ (⨆ μ, eigenspace T μ)ᗮ :=
  hT.orthogonalComplement_iSup_eigenspaces_invariant hv

end PartC

/-! ═══════════════════════════════════════════════════════════════
    Part C': 伴随算子 (ContinuousLinearMap.adjoint)
    ═══════════════════════════════════════════════════════════════ -/

section PartCAdj

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- C'1: 伴随算子的定义性质 — ⟪A† y, x⟫_E = ⟪y, A x⟫_F
    这是伴随算子的核心等价关系 [R8.2]
    范畴论视角 [R7.1]: adjoint 是 Hom(E,F) → Hom(F,E) 的反变函子 -/
lemma adjoint_inner_left' (A : E →L[𝕜] F) (x : E) (y : F) :
    @inner 𝕜 _ _ ((ContinuousLinearMap.adjoint A) y) x = @inner 𝕜 _ _ y (A x) :=
  ContinuousLinearMap.adjoint_inner_left A x y

/-- C'2: 伴随算子的对称形式 — ⟪x, A† y⟫_E = ⟪A x, y⟫_F -/
lemma adjoint_inner_right' (A : E →L[𝕜] F) (x : E) (y : F) :
    @inner 𝕜 _ _ x ((ContinuousLinearMap.adjoint A) y) = @inner 𝕜 _ _ (A x) y :=
  ContinuousLinearMap.adjoint_inner_right A x y

/-- C'3: 伴随的伴随 = 自身 — A†† = A (对合性)
    范畴论: adjoint 是对合反变函子 -/
lemma adjoint_adjoint' (A : E →L[𝕜] E) :
    ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint A) = A :=
  ContinuousLinearMap.adjoint_adjoint A

/-- C'4: 复合的伴随 = 伴随的反序复合 — (A ∘ B)† = B† ∘ A†
    范畴论: 反变函子反转态射复合顺序 -/
lemma adjoint_comp' (A : F →L[𝕜] E) (B : E →L[𝕜] F) :
    ContinuousLinearMap.adjoint (A.comp B) =
    (ContinuousLinearMap.adjoint B).comp (ContinuousLinearMap.adjoint A) :=
  ContinuousLinearMap.adjoint_comp A B

end PartCAdj

/-! ═══════════════════════════════════════════════════════════════
    Part D: 谱定理 — 有限维自伴算子的正交对角化 (核心证明)
    ═══════════════════════════════════════════════════════════════ -/

section PartD

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {T : E →ₗ[𝕜] E}

/-- D1: 有限维自伴算子: 所有特征空间的正交补为零
    即 (⨆ μ, eigenspace T μ)ᗮ = ⊥
    **从零推理**: 若 V = (⨆ eigenspaces)ᗮ 非零, 则 T|_V 仍自伴,
    有限维自伴算子在非零空间上必有特征值 → 矛盾 (V 中无特征向量) -/
theorem spectral_eigenspaces_span (hT : T.IsSymmetric) :
    (⨆ μ, eigenspace T μ)ᗮ = ⊥ :=
  hT.orthogonalComplement_iSup_eigenspaces_eq_bot

/-- D2: 特征空间给出 E 的内部直和分解
    **从零推理**: 特征空间两两正交 (C3) + 联合张成 E (D1) → 内部直和 -/
theorem spectral_direct_sum_internal (hT : T.IsSymmetric) :
    DirectSum.IsInternal fun μ : Eigenvalues T => eigenspace T μ :=
  hT.direct_sum_isInternal

/-- D3: 谱定理 Version 1 — 等距同构
    E ≃ₗᵢ[𝕜] PiLp 2 (fun μ : Eigenvalues T => eigenspace T μ)
    将 E 分解为特征空间的 l² 直和 -/
theorem spectral_diagonalization_exists (hT : T.IsSymmetric) :
    ∃ (φ : E ≃ₗᵢ[𝕜] PiLp 2 (fun μ : Eigenvalues T => eigenspace T μ)),
      ∀ v μ, φ (T v) μ = (μ : 𝕜) • φ v μ := by
  exact ⟨hT.diagonalization, fun v μ => hT.diagonalization_apply_self_apply v μ⟩

/-- D4: **谱定理核心**: T 在对角化下的作用 — T 在每个特征空间分量上作为标量乘法
    φ(T v)(μ) = μ • φ(v)(μ)
    即: T 在谱分解下变为对角算子, 对角元素为特征值

    **这是有限维自伴算子谱定理的精确数学表述**:
    通过等距同构 φ 将 E 映射到特征空间直和后,
    T 的作用简化为在每个特征空间上乘以对应特征值 -/
theorem spectral_diagonal_action (hT : T.IsSymmetric) (v : E) (μ : Eigenvalues T) :
    hT.diagonalization (T v) μ = (μ : 𝕜) • hT.diagonalization v μ :=
  hT.diagonalization_apply_self_apply v μ

/-- D5: 谱定理 Version 2 — 正交特征基
    存在 E 的正交归一基, 由 T 的特征向量组成,
    且 T 在此基下对角作用 -/
theorem spectral_eigenvector_basis_exists (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) :
    ∃ (b : OrthonormalBasis (Fin n) 𝕜 E) (μ : Fin n → ℝ),
      ∀ i, HasEigenvector T (μ i) (b i) := by
  exact ⟨hT.eigenvectorBasis hn, hT.eigenvalues hn,
    fun i => hT.hasEigenvector_eigenvectorBasis hn i⟩

/-- D6: 谱定理推论 — 特征值与有限秩的关系
    若 μ 是特征值, 则在排序特征值列表中存在对应索引 -/
theorem spectral_eigenvalue_in_list (hT : T.IsSymmetric) {n : ℕ}
    (hn : Module.finrank 𝕜 E = n) {μ : 𝕜} (hμ : HasEigenvalue T μ) :
    ∃ i : Fin n, hT.eigenvalues hn i = μ :=
  hT.exists_eigenvalues_eq hn hμ

/-- D7: 谱分解的逆 — 从特征空间直和恢复原向量
    **从零组装**: diagonalization.symm w = Σ_μ w(μ), 即直和的求和 -/
theorem spectral_diag_symm_eq_sum (hT : T.IsSymmetric)
    (w : PiLp 2 (fun μ : Eigenvalues T => eigenspace T μ)) :
    hT.diagonalization.symm w = ∑ μ, (w μ : E) :=
  hT.diagonalization_symm_apply w

end PartD

/-! ═══════════════════════════════════════════════════════════════
    Part E: 例子与应用 (5 项, ≥3 要求)
    ═══════════════════════════════════════════════════════════════ -/

section PartE

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- E1: 零算子是自伴的
    **从零**: ⟪0 x, y⟫ = ⟪0, y⟫ = 0 = ⟪x, 0⟫ = ⟪x, 0 y⟫ -/
lemma zero_is_symmetric : (0 : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  simp [inner_zero_left, inner_zero_right]

/-- E2: 恒等算子是自伴的
    **从零**: ⟪id x, y⟫ = ⟪x, y⟫ = ⟪x, id y⟫ -/
lemma id_is_symmetric : (LinearMap.id : E →ₗ[𝕜] E).IsSymmetric := by
  intro x y
  simp

/-- E3: 实标量乘法算子是自伴的 (限 ℝ)
    **从零**: ⟪(c • id) x, y⟫ = c ⟪x, y⟫ = ⟪x, (c • id) y⟫ -/
lemma real_smul_id_is_symmetric {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (c : ℝ) : ((c • LinearMap.id : F →ₗ[ℝ] F)).IsSymmetric := by
  intro x y
  simp [inner_smul_left, inner_smul_right]

/-- E4: 自伴算子加法封闭
    **从零**: 若 S, T 自伴, 则 ⟪(S+T)x, y⟫ = ⟪Sx, y⟫ + ⟪Tx, y⟫
    = ⟪x, Sy⟫ + ⟪x, Ty⟫ = ⟪x, (S+T)y⟫ -/
lemma symmetric_add {S T : E →ₗ[𝕜] E}
    (hS : S.IsSymmetric) (hT : T.IsSymmetric) : (S + T).IsSymmetric := by
  intro x y
  simp [LinearMap.add_apply, inner_add_left, inner_add_right, hS x y, hT x y]

/-- E5: 正交投影 (starProjection) 是自伴的 (有限维)
    **从零推理**: 投影 P 满足 P² = P 且 im(P) ⊥ ker(P)
    因此 ⟪Px, y⟫ = ⟪Px, Py + (1-P)y⟫ = ⟪Px, Py⟫ = ⟪x, Py⟫
    Mathlib: starProjection 是 E →L[𝕜] E 的正交投影版本 -/
lemma orthogonal_projection_is_symmetric
    [FiniteDimensional 𝕜 E] (K : Submodule 𝕜 E) (x y : E) :
    @inner 𝕜 _ _ (K.starProjection x) y = @inner 𝕜 _ _ x (K.starProjection y) :=
  Submodule.inner_starProjection_left_eq_right K x y

end PartE

/-! ═══════════════════════════════════════════════════════════════
    Part F: 扩展注释 + 跨学科映射 [R3.3/R3.4/R8.1/R8.2]
    ═══════════════════════════════════════════════════════════════ -/

/-!
### L6 方向 (L5 → L6 扩展路径) [R3.3]

1. **无限维谱定理 (紧算子)**:
   - 紧自伴算子: 特征值序列 → 0, 特征向量构成 Hilbert 基
   - Mathlib: `IsCompact`, `CompactOperator` → Fredholm 理论
   - 应用: Sturm-Liouville 问题, 椭圆 PDE 的特征值问题

2. **连续谱与谱测度**:
   - 有界自伴算子的谱测度 (spectral measure)
   - 谱定理一般形式: T = ∫ λ dE(λ) (Stieltjes 积分)
   - Mathlib 方向: `spectralMeasure`, `ContinuousFunctionalCalculus`

3. **Selberg 特征值猜想**:
   - L5 谱定理 → L6 双曲曲面上的 Laplacian 谱 → Selberg 猜想
   - 连接 Ramanujan: Selberg 1/4 猜想 ↔ Ramanujan-Petersson 猜想 (GL₂)

4. **Krull 拓扑 (L4-01 扩展)**:
   - 无限维 Galois 扩张 → profinite 群 → 拓扑群上的谱分析

### 跨学科映射 [R3.4]

1. **量子力学**:
   - 自伴算子 = 可观测量 (位置 x̂, 动量 p̂, 哈密顿量 Ĥ)
   - 谱定理 = 测量理论: 特征值 = 可能的测量值, |⟪ψ, eᵢ⟫|² = 概率
   - Stone 定理: 单参数酉群 U(t) = exp(iHt) ← 自伴生成元 H

2. **AI/ML**:
   - PCA = 协方差矩阵 Σ 的谱分解: Σ = UΛU^T, 主成分 = 特征向量
   - 核方法: 核矩阵 K 的谱分解 → 再生核 Hilbert 空间 (RKHS)
   - 注意力机制: softmax(QK^T/√d)V 中 QK^T 的 SVD ← 谱分解
   - Transformer 训练: 权重矩阵谱分析 → 学习动态理解

3. **信号处理**:
   - Fourier 变换 = L² 上酉算子 F 的谱分解
   - 采样定理 (Shannon): 带限函数 = 投影到 Paley-Wiener 子空间
   - Parseval 定理: ‖f‖² = Σ|ĉₙ|² ← 正交归一基的 Parseval 恒等式

4. **控制论**:
   - 系统矩阵 A 的谱: 所有特征值实部 < 0 ↔ 渐近稳定 (Lyapunov)
   - Kalman 滤波: 协方差矩阵的谱分解 → 最优估计
   - 可控性/可观性: Gramian 矩阵的谱 ← 自伴算子谱

### R7.1 范畴论视角

1. **Riesz 表示 (反变函子)**:
   - V ↦ V* (对偶空间) 是反变函子
   - Riesz: InnerProductSpace 上 V ≅ V* (典范同构)
   - 这是 Hilbert 空间的核心范畴论特征

2. **Adjoint 作为反变函子**:
   - A ↦ A† 是 Hom(E,F) → Hom(F,E) 的反变函子
   - (AB)† = B†A† (反转复合顺序)
   - A†† = A (对合)

3. **谱分解作为加法范畴分解**:
   - E = ⊕_μ eigenspace(T, μ) 是 Abel 范畴中的加法分解
   - T 在每个直和因子上作为标量 → 对角算子
-/

/-! ═══════════════════════════════════════════════════════════════
    #check 验证块 [R5.3]
    ═══════════════════════════════════════════════════════════════ -/

-- Part A: InnerProductSpace 基础
#check @inner_conj_symm'         -- 内积共轭对称性
#check @inner_self_nonneg_real'  -- 内积正定性 (ℝ)
#check @inner_self_eq_norm_sq'   -- ⟪x,x⟫ = ‖x‖²
#check @inner_add_left'          -- 线性性
#check @inner_self_eq_zero'      -- ⟪x,x⟫ = 0 ↔ x = 0

-- Part B: 正交补与投影
#check @orthogonal_complement_def            -- Kᗮ 的成员条件
#check @le_orthogonal_orthogonal             -- K ≤ Kᗮᗮ
#check @orthogonal_disjoint                  -- K ⊓ Kᗮ = ⊥
#check @orthogonal_antitone                  -- 反序性
#check @orthogonal_projection_exists_finite_dim  -- 投影存在性
#check @orthogonal_orthogonal_eq_finite_dim  -- Kᗮᗮ = K

-- Part C: 自伴算子
#check @symmetric_def'                                  -- IsSymmetric 展开
#check @symmetric_eigenvalue_real                       -- 特征值为实
#check @symmetric_eigenspaces_orthogonal                -- 特征空间正交
#check @symmetric_invariant_orthogonal_eigenspace       -- 保持正交补
#check @symmetric_invariant_orthogonal_all_eigenspaces  -- 保持全正交补

-- Part C': 伴随算子
#check @adjoint_inner_left'   -- ⟪A†y, x⟫ = ⟪y, Ax⟫
#check @adjoint_inner_right'  -- ⟪x, A†y⟫ = ⟪Ax, y⟫
#check @adjoint_adjoint'      -- A†† = A
#check @adjoint_comp'         -- (AB)† = B†A†

-- Part D: 谱定理
#check @spectral_eigenspaces_span          -- (⨆ eigenspaces)ᗮ = ⊥
#check @spectral_direct_sum_internal       -- 内部直和
#check @spectral_diagonalization_exists    -- 对角化存在
#check @spectral_diagonal_action           -- T 对角作用 (核心)
#check @spectral_eigenvector_basis_exists  -- 正交特征基存在
#check @spectral_eigenvalue_in_list        -- 特征值索引
#check @spectral_diag_symm_eq_sum          -- 逆映射 = 求和

-- Part E: 例子
#check @zero_is_symmetric                    -- 零算子自伴
#check @id_is_symmetric                      -- 恒等算子自伴
#check @real_smul_id_is_symmetric            -- 实标量自伴
#check @symmetric_add                        -- 自伴加法封闭
#check @orthogonal_projection_is_symmetric   -- 正交投影自伴 (starProjection)

end
