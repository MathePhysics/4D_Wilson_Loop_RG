module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

/-!
# Symmetric operators are determined by the orthogonality of their eigenspaces

Two symmetric operators `T` and `S` of a finite-dimensional inner product space are equal if and
only if the eigenspaces of `T` and `S` for distinct eigenvalues are orthogonal.  This is how the
uniqueness of the functions of a symmetric operator is proved: if `f` is injective on the
eigenvalues of `T` and of `S` and `f(T) = f(S) = P` is symmetric, an eigenvector `v` of `T` for
`a` and an eigenvector `w` of `S` for `b` are eigenvectors of `P` for `f a` and `f b`, hence
orthogonal for `a ≠ b`.

## Main statements

* `LinearMap.IsSymmetric.eq_iff_forall_isOrtho_eigenspace`,
  `LinearMap.IsSymmetric.eq_of_forall_isOrtho_eigenspace`: `T = S` if and only if
  `eigenspace T a ⟂ eigenspace S b` for all real `a ≠ b`.
* `LinearMap.IsSelfAdjoint.eq_of_forall_apply_eq_zero`: the same (the direction "if"), on a
  finite-dimensional real vector space with a positive definite symmetric bilinear form `b` in the
  place of the scalar product, for maps which are self-adjoint for `b`.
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

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {b : LinearMap.BilinForm ℝ V}

/-- **Two self-adjoint maps for a positive definite symmetric bilinear form `b` are equal if their
eigenvectors for distinct eigenvalues are `b`-orthogonal**: the form version of
`LinearMap.IsSymmetric.eq_of_forall_isOrtho_eigenspace`, for `b` in the place of the scalar
product. -/
theorem IsSelfAdjoint.eq_of_forall_apply_eq_zero (hb : b.IsSymm) (hpos : ∀ v, v ≠ 0 → 0 < b v v)
    {T S : V →ₗ[ℝ] V} (hT : b.IsSelfAdjoint T) (hS : b.IsSelfAdjoint S)
    (h : ∀ a c : ℝ, a ≠ c → ∀ v, T v = a • v → ∀ w, S w = c • w → b v w = 0) : T = S := by
  let _ : InnerProductSpace.Core ℝ V :=
    { inner := fun v w ↦ b v w
      conj_inner_symm := fun v w ↦ hb.eq w v
      re_inner_nonneg := fun v ↦ by
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · exact (hpos v hv).le
      add_left := fun u v w ↦ by simp
      smul_left := fun v w r ↦ by simp
      definite := fun v hv ↦ by_contra fun h0 ↦ (hpos v h0).ne' hv }
  let _ : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore _
  refine IsSymmetric.eq_of_forall_isOrtho_eigenspace (𝕜 := ℝ) (fun v w ↦ hT v w)
    (fun v w ↦ hS v w) fun a c hac ↦ Submodule.isOrtho_iff_inner_eq.2 fun v hv w hw ↦ ?_
  exact h a c hac v (by simpa using mem_eigenspace_iff.1 hv) w
    (by simpa using mem_eigenspace_iff.1 hw)

end SelfAdjoint

end LinearMap
