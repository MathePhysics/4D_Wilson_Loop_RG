module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Symmetric operators are determined by the orthogonality of their eigenspaces

Two symmetric operators `T` and `S` of a finite-dimensional inner product space are equal if and
only if the eigenspaces of `T` and `S` for distinct eigenvalues are orthogonal.  This is how the
uniqueness of the functions of a symmetric operator is proved: if `f` is injective on the
eigenvalues of `T` and of `S` and `f(T) = f(S) = P` is symmetric, an eigenvector `v` of `T` for
`a` and an eigenvector `w` of `S` for `b` are eigenvectors of `P` for `f a` and `f b`, hence
orthogonal for `a ≠ b`.

The spectral theorem is also stated for a map which is self-adjoint for a symmetric positive
definite real bilinear form `b` in the place of the scalar product: it has an eigenbasis
orthonormal for `b`.

## Main definitions

* `LinearMap.BilinForm.innerProductSpaceCore`: the inner product given by a symmetric positive
  definite real bilinear form.

## Main statements

* `LinearMap.IsSymmetric.eq_iff_forall_isOrtho_eigenspace`,
  `LinearMap.IsSymmetric.eq_of_forall_isOrtho_eigenspace`: `T = S` if and only if
  `eigenspace T a ⟂ eigenspace S b` for all real `a ≠ b`.
* `LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis`: the spectral theorem for a map which is
  self-adjoint for a positive definite symmetric bilinear form `b`: an eigenbasis orthonormal for
  `b`.
* `LinearMap.BilinForm.apply_eq_zero_of_apply_eq_smul`: eigenvectors for distinct eigenvalues of
  a map which is symmetric for a bilinear form `B` are `B`-orthogonal.

## Implementation notes

The version for a bilinear form makes the statement available on a real subspace of a space
which already carries a norm (the real elements of a complex space, with the real part of a
complex bilinear form): the inner product space structure given by `b` is built inside the
proof, on a type with no norm of its own.

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:square-root-walks`,
  `lem:logarithm-walks`: the square root and the logarithm of the spectral decomposition.
-/

@[expose] public section

open Module.End

namespace LinearMap

namespace IsSymmetric

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T S : E →ₗ[𝕜] E}

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- **Two symmetric operators are equal if their eigenspaces for distinct eigenvalues are
orthogonal**: every eigenvector of `T` is then an eigenvector of `S` for the same eigenvalue,
and the eigenvectors of `T` span the space. -/
theorem eq_of_forall_isOrtho_eigenspace (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (h : ∀ a b : ℝ, a ≠ b → eigenspace T a ⟂ eigenspace S b) : T = S := by
  set e := hT.eigenvectorBasis rfl
  set f := hS.eigenvectorBasis rfl
  refine e.toBasis.ext fun i ↦ f.repr.injective <| PiLp.ext fun j ↦ ?_
  rw [e.coe_toBasis, f.repr_apply_apply, f.repr_apply_apply, hT.apply_eigenvectorBasis,
    inner_smul_right, ← hS, hS.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal]
  rcases eq_or_ne (hT.eigenvalues rfl i) (hS.eigenvalues rfl j) with hij | hij
  · rw [hij]
  · rw [inner_eq_zero_symm.1 ((h _ _ hij).inner_eq
      (mem_eigenspace_iff.2 (hT.apply_eigenvectorBasis rfl i))
      (mem_eigenspace_iff.2 (hS.apply_eigenvectorBasis rfl j))), mul_zero, mul_zero]

/-- **Two symmetric operators are equal if and only if their eigenspaces for distinct
eigenvalues are orthogonal.** -/
theorem eq_iff_forall_isOrtho_eigenspace (hT : T.IsSymmetric) (hS : S.IsSymmetric) :
    T = S ↔ ∀ a b : ℝ, a ≠ b → eigenspace T a ⟂ eigenspace S b := by
  refine ⟨?_, hT.eq_of_forall_isOrtho_eigenspace hS⟩
  rintro rfl a b hab
  exact hT.orthogonalFamily_eigenspaces.isOrtho (RCLike.ofReal_injective.ne hab)

end IsSymmetric

namespace BilinForm

/-- **Eigenvectors for distinct eigenvalues of a map which is symmetric for `B` are
`B`-orthogonal**: if `B μ (P ν) = B (P μ) ν`, `P μ = c • μ`, `P ν = d • ν` and `c ≠ d`, then
`B μ ν = 0`.  Only the symmetry at the pair `μ, ν` is used. -/
theorem apply_eq_zero_of_apply_eq_smul {R M : Type*} [CommRing R] [NoZeroDivisors R]
    [AddCommGroup M] [Module R M] (B : LinearMap.BilinForm R M) {P : M → M} {μ ν : M} {c d : R}
    (hP : B μ (P ν) = B (P μ) ν) (hμ : P μ = c • μ) (hν : P ν = d • ν) (hcd : c ≠ d) :
    B μ ν = 0 := by
  rw [hμ, hν, map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul, ← sub_eq_zero,
    ← sub_mul] at hP
  exact (mul_eq_zero.1 hP).resolve_left (sub_ne_zero.2 hcd.symm)

end BilinForm

section SelfAdjoint

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V}

/-- **The inner product given by a symmetric positive definite real bilinear form** `b`, as an
`InnerProductSpace.Core`: `⟪v, w⟫ = b v w`.  It makes the spectral theorem available for the maps
which are self-adjoint for `b`, on a type with no norm of its own. -/
abbrev BilinForm.innerProductSpaceCore (b : LinearMap.BilinForm ℝ V) (hb : b.IsSymm)
    (hpos : b.toQuadraticMap.PosDef) : InnerProductSpace.Core ℝ V where
  inner v w := b v w
  conj_inner_symm v w := hb.eq w v
  re_inner_nonneg v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos v hv).le
  add_left u v w := by simp
  smul_left v w r := by simp
  definite v hv := by_contra fun h0 ↦ (hpos v h0).ne' hv

variable [FiniteDimensional ℝ V]

/-- **The spectral theorem for a symmetric positive definite bilinear form**: a map `T` which is
self-adjoint for `b` has an eigenbasis which is orthonormal for `b`, a family `v` with
`T (v i) = t i • v i`, `b (v i) (v j) = δᵢⱼ` and `∑ i, b (v i) x • v i = x` for every `x`.  This is
`LinearMap.IsSymmetric.eigenvectorBasis` for the scalar product `b`. -/
theorem IsSelfAdjoint.exists_orthonormal_eigenbasis (hb : b.IsSymm)
    (hpos : b.toQuadraticMap.PosDef) {T : V →ₗ[ℝ] V} (hT : b.IsSelfAdjoint T) :
    ∃ (n : ℕ) (v : Fin n → V) (t : Fin n → ℝ), (∀ i, T (v i) = t i • v i) ∧
      (∀ i j, b (v i) (v j) = if i = j then 1 else 0) ∧ ∀ x, ∑ i, b (v i) x • v i = x := by
  let _ := b.innerProductSpaceCore hb hpos
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore _
  have hT' : T.IsSymmetric := fun v w ↦ hT v w
  let e := hT'.eigenvectorBasis rfl
  refine ⟨_, e, hT'.eigenvalues rfl, fun i ↦ (hT'.apply_eigenvectorBasis rfl i).trans rfl,
    orthonormal_iff_ite.1 e.orthonormal, e.sum_repr'⟩

end SelfAdjoint

end LinearMap
