module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The Schur determinant formula along a surjection — Gaussian integrals in stages

Let `T` be a symmetric operator of a finite-dimensional inner product space `E` and `q : E → F` a
surjection, with kernel `K`.  If `T` is positive, the minimum of `⟪x, T x⟫` on the fibre
`q x = z` is a quadratic form `⟪z, M z⟫` of `z`, and

`det T = det (q q^*) · det (T|_K) · det M`,

with `T|_K` the compression of `T` to `K` (`LinearMap.compress`).  It is the determinant form of
the integration of the Gaussian `e^{-⟪x, T x⟫/2}` in stages, first over the fibres of `q` and then
over `F`, and for `q` the orthogonal projection onto `Kᗮ` it is the Schur determinant formula
`det T = det T_{KK} det (T/T_{KK})` of the block decomposition `E = K ⊕ Kᗮ`.  The constrained
Gaussian integrals of Balaban's renormalisation group are computed by repeated use of it
(Supplement `S-prop:exact-decomposition`).

## Main statements

* `LinearMap.IsSymmetric.det_eq_det_compress_ker_mul_det`: **the Schur determinant formula along a
  surjection** for a right inverse `a` of `q` whose values are `T`-orthogonal to `ker q`,
  `det T = det (q q^*) det (T|_{ker q}) det (a^* T a)`.
* `LinearMap.IsPositive.exists_rightInverse_forall_le`: for a positive `T`, the minimiser of
  `⟪x, T x⟫` on the fibres of a surjection is a linear right inverse of it.
* `LinearMap.IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast`: the Schur formula for a
  positive `T`, with `M` given by the minima `⟪z, M z⟫ = min {⟪x, T x⟫ | q x = z}`.
* `LinearMap.IsPositive.det_eq_det_compress_mul_det_of_isLeast`: the Schur formula for a subspace
  `K` and its orthogonal complement, `det T = det (T|_K) det N`, with `N` given by the minima on the
  cosets, `⟪w, N w⟫ = min {⟪x, T x⟫ | x ∈ w + K}`.

The proofs use the determinant of a map which descends along a surjection
(`LinearMap.det_eq_det_mul_det_of_surjective`, `ForMathlib/LinearAlgebra/Determinant.lean`) and
the determinant of the adjoint (`LinearMap.det_adjoint`, `ForMathlib/Analysis/InnerProductSpace/
NormDet.lean`).

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Positive.lean`.  The algebraic side,
the Schur complement of a quadratic form along a linear map without determinants or an inner
product, is `QuadraticForm.schurComplement` (`ForMathlib/LinearAlgebra/QuadraticForm/
SchurComplement.lean`).

The operator `T - T ι (T|_K)⁻¹ ι^* T` is `LinearMap.schurComplement`, and its form is
`QuadraticForm.schurComplement` of `x ↦ ⟪x, T x⟫` along `ι = K.subtype`
(`LinearMap.IsSymmetric.schurComplement_toQuadraticMap_apply`,
`SchurComplementOperator.lean`).  TODO: for `T` positive with `T|_{ker q}` positive definite, the
minimum `⟪q x, M (q x)⟫` over the fibre of `q x` is that Schur complement at `x`, and the
minimiser `a (q x)` is `x - ι (schurShift x)`.

## References

* Supplement `S-prop:exact-decomposition` (`BALABAN_SUPPLEMENT.tex`), the determinants of the
  constrained Gaussian integrals in its proof.
-/

open Function Module Submodule
open scoped InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace LinearMap

section InnerProduct

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

variable {T : E →ₗ[𝕜] E} {q : E →ₗ[𝕜] F}

/-- **The Schur determinant formula along a surjection**: for a symmetric `T`, a linear map
`q : E → F` and a right inverse `a` of `q` whose values are `T`-orthogonal to `K = ker q`
(`T a z ⊥ K`), `det T = det (q q^*) det (T|_K) det (a^* T a)`.

The map `Ψ = P_K + a q` has determinant `1`, being the identity on `K` and modulo `K`, and the
congruence `Ψ^* T Ψ = ι_K T|_K ι_K^* + q^* (a^* T a) q` is block triangular for `K`, with the
blocks `T|_K` and `q q^* a^* T a`. -/
theorem IsSymmetric.det_eq_det_compress_ker_mul_det (hT : T.IsSymmetric) {a : F →ₗ[𝕜] E}
    (hqa : q ∘ₗ a = LinearMap.id) (haT : range (T ∘ₗ a) ≤ (ker q)ᗮ) :
    LinearMap.det T = LinearMap.det (q ∘ₗ q.adjoint) * LinearMap.det (T.compress (ker q)) *
      LinearMap.det (a.adjoint ∘ₗ T ∘ₗ a) := by
  set K := ker q
  set M := a.adjoint ∘ₗ T ∘ₗ a
  have haT' (z : F) (k : E) (hk : k ∈ K) : ⟪k, T (a z)⟫_𝕜 = 0 :=
    (mem_orthogonal _ _).1 (haT (mem_range_self (T ∘ₗ a) z)) k hk
  have hqa' (z : F) : q (a z) = z := LinearMap.congr_fun hqa z
  have hq : Surjective q := fun z ↦ ⟨a z, hqa' z⟩
  have hqK (x : K) : q x = 0 := x.2
  set Ψ : E →ₗ[𝕜] E := K.subtype ∘ₗ K.subtype.adjoint + a ∘ₗ q
  have hΨ_apply (x : E) : Ψ x = (K.subtype.adjoint x : E) + a (q x) := rfl
  -- `Ψ` is the identity on `K` and modulo `K`
  have hΨ : LinearMap.det Ψ = 1 := by
    rw [det_eq_det_mul_det_of_surjective hq (e' := LinearMap.id) (f := LinearMap.id), det_id,
      det_id, one_mul]
    · ext x
      simp [hΨ_apply, hqK]
    · ext x
      simp [hΨ_apply, hqK, hqa']
  -- the congruence `Ψ^* T Ψ` is block triangular for `K`
  have hB : Ψ.adjoint ∘ₗ T ∘ₗ Ψ =
      K.subtype ∘ₗ T.compress K ∘ₗ K.subtype.adjoint + q.adjoint ∘ₗ M ∘ₗ q := by
    refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
    have h₁ : ⟪(K.subtype.adjoint x : E), T (a (q y))⟫_𝕜 = 0 := haT' _ _ (K.subtype.adjoint x).2
    have h₂ : ⟪a (q x), T (K.subtype.adjoint y : E)⟫_𝕜 = 0 := by
      rw [← hT, ← inner_conj_symm, haT' _ _ (K.subtype.adjoint y).2, map_zero]
    have h₃ : ⟪x, K.subtype (T.compress K (K.subtype.adjoint y))⟫_𝕜 =
        ⟪(K.subtype.adjoint x : E), T (K.subtype.adjoint y)⟫_𝕜 := by
      rw [← adjoint_inner_left, inner_compress]
    have h₄ : ⟪x, q.adjoint (M (q y))⟫_𝕜 = ⟪a (q x), T (a (q y))⟫_𝕜 := by
      rw [adjoint_inner_right, comp_apply, comp_apply, adjoint_inner_right]
    rw [comp_apply, comp_apply, adjoint_inner_right, hΨ_apply, hΨ_apply, map_add,
      inner_add_left, inner_add_right, inner_add_right, h₁, h₂, add_zero, zero_add,
      LinearMap.add_apply, inner_add_right, comp_apply, comp_apply, h₃, comp_apply, comp_apply,
      h₄]
  have hdet : LinearMap.det (Ψ.adjoint ∘ₗ T ∘ₗ Ψ) = LinearMap.det T := by
    rw [det_comp, det_comp, det_adjoint, hΨ, map_one, one_mul, mul_one]
  rw [← hdet, hB, det_eq_det_mul_det_of_surjective hq (e' := T.compress K)
    (f := (q ∘ₗ q.adjoint) ∘ₗ M), det_comp]
  · ring
  · ext x
    simp
  · ext x
    simp [mem_ker.1 (K.starProjection_apply_mem _)]

end InnerProduct

section Real

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T : E →ₗ[ℝ] E} {q : E →ₗ[ℝ] F}

omit [FiniteDimensional ℝ F] in
/-- **The minimiser of a positive form on the fibres of a surjection is linear**: for a positive
`T` and a surjection `q`, there is a linear right inverse `a` of `q` such that `a z` minimises
`⟪x, T x⟫` on the fibre `q x = z`, for every `z`: the fibre of `z` is the coset `s z + ker q` of
a linear right inverse `s` (`IsPositive.exists_linear_forall_le_of_sub_mem`). -/
theorem IsPositive.exists_rightInverse_forall_le (hT : T.IsPositive) (hq : Surjective q) :
    ∃ a : F →ₗ[ℝ] E, q ∘ₗ a = LinearMap.id ∧
      ∀ z x, q x = z → ⟪a z, T (a z)⟫ ≤ ⟪x, T x⟫ := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (range_eq_top.2 hq)
  have hqs (z : F) : q (s z) = z := LinearMap.congr_fun hs z
  obtain ⟨a, haK, ha⟩ := hT.exists_linear_forall_le_of_sub_mem (ker q) s
  refine ⟨a, LinearMap.ext fun z ↦ ?_, fun z x hx ↦ ha z x (by simp [hx, hqs])⟩
  simpa [hqs, sub_eq_zero] using haK z

/-- **The Schur determinant formula along a surjection, by minima** (Gaussian integration in
stages): for a positive `T`, a surjection `q` and a symmetric `M` with
`⟪z, M z⟫ = min {⟪x, T x⟫ | q x = z}` for every `z`,
`det T = det (q q^*) det (T|_{ker q}) det M`.  The minimiser `a z` is linear in `z`
(`IsPositive.exists_rightInverse_forall_le`), `T`-orthogonal to `ker q` by the first-order
condition (`IsSymmetric.inner_apply_eq_zero_of_forall_le`), and `M = a^* T a`
(`IsSymmetric.det_eq_det_compress_ker_mul_det`). -/
theorem IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast (hT : T.IsPositive)
    (hq : Surjective q) {M : F →ₗ[ℝ] F} (hM : M.IsSymmetric)
    (hmin : ∀ z, IsLeast ((fun x ↦ ⟪x, T x⟫) '' {x | q x = z}) ⟪z, M z⟫) :
    LinearMap.det T = LinearMap.det (q ∘ₗ q.adjoint) * LinearMap.det (T.compress (ker q)) *
      LinearMap.det M := by
  obtain ⟨a, hqa, hle⟩ := hT.exists_rightInverse_forall_le hq
  have hqa' (z : F) : q (a z) = z := LinearMap.congr_fun hqa z
  have haT : range (T ∘ₗ a) ≤ (ker q)ᗮ := by
    rintro _ ⟨z, rfl⟩
    refine (mem_orthogonal _ _).2 fun k hk ↦ ?_
    exact hT.isSymmetric.inner_apply_eq_zero_of_forall_le fun t ↦
      hle z _ (by simp [mem_ker.1 hk, hqa'])
  have hMa : M = a.adjoint ∘ₗ T ∘ₗ a := by
    have hsymm := hM.sub (hT.isSymmetric.adjoint_conj a)
    rw [← sub_eq_zero, ← hsymm.inner_map_self_eq_zero]
    intro z
    have hmin' : IsLeast ((fun x ↦ ⟪x, T x⟫) '' {x | q x = z}) ⟪a z, T (a z)⟫ :=
      ⟨⟨a z, hqa' z, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hle z x hx⟩
    rw [LinearMap.sub_apply, inner_sub_left, real_inner_comm z, real_inner_comm z,
      (hmin z).unique hmin', comp_apply, comp_apply, adjoint_inner_right, sub_self]
  rw [hMa]
  exact hT.isSymmetric.det_eq_det_compress_ker_mul_det hqa haT

/-- **The Schur determinant formula for a subspace and its orthogonal complement, by minima**: for
a positive `T`, a subspace `K` and a symmetric `N` of `Kᗮ` with
`⟪w, N w⟫ = min {⟪x, T x⟫ | x ∈ w + K}` for every `w ∈ Kᗮ` (the Schur complement of the block of
`T` on `K`), `det T = det (T|_K) det N`.  It is
`IsPositive.det_eq_det_compress_ker_mul_det_of_isLeast` for the orthogonal projection onto `Kᗮ`,
whose fibre over `w` is `w + K`. -/
theorem IsPositive.det_eq_det_compress_mul_det_of_isLeast (hT : T.IsPositive)
    (K : Submodule ℝ E) {N : Kᗮ →ₗ[ℝ] Kᗮ} (hN : N.IsSymmetric)
    (hmin : ∀ w : Kᗮ, IsLeast ((fun x ↦ ⟪x, T x⟫) '' {x | x - (w : E) ∈ K}) ⟪w, N w⟫) :
    LinearMap.det T = LinearMap.det (T.compress K) * LinearMap.det N := by
  set q := Kᗮ.subtype.adjoint
  have hker : ker q = K := by
    rw [Submodule.ker_adjoint_subtype, Submodule.orthogonal_orthogonal]
  have hfib (w : Kᗮ) : {x | q x = w} = {x | x - (w : E) ∈ K} := by
    ext x
    have hsub : q x - w = q (x - w) := by rw [map_sub, Submodule.adjoint_subtype_apply_coe]
    change q x = w ↔ x - (w : E) ∈ K
    rw [← sub_eq_zero, hsub, ← mem_ker, hker]
  have := hT.det_eq_det_compress_ker_mul_det_of_isLeast (q := q)
    (fun w ↦ ⟨w, Submodule.adjoint_subtype_apply_coe _ w⟩) hN fun w ↦ by rw [hfib]; exact hmin w
  rwa [adjoint_adjoint, Submodule.adjoint_subtype_comp_subtype, det_id, one_mul, hker] at this

end Real

end LinearMap
