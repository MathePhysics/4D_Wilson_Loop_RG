module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

/-!
# The Drazin inverse and the adjoint

On a finite-dimensional inner product space the adjoint commutes with the Drazin inverse,
`(Tᴰ)^* = (T^*)ᴰ` (`LinearMap.adjoint_drazinInverse`): the adjoint reverses products, and the
Drazin inverse is characterised by the equations `g T g = g`, `T g = g T`, `T^(k+1) g = T^k`
(`Module.End.eq_drazinInverse_iff`), which it carries to those of `T^*`.  So the Drazin inverse of
a symmetric operator is symmetric (`LinearMap.IsSymmetric.drazinInverse`), and that of a positive
operator is positive (`LinearMap.IsPositive.drazinInverse`): `⟪x, Tᴰ x⟫ = ⟪Tᴰ x, T Tᴰ x⟫` by
`Tᴰ T Tᴰ = Tᴰ`.  These are the counterparts of `LinearMap.IsSymmetric.ringInverse` and
`LinearMap.IsPositive.ringInverse` for the inverse taken on the Fitting range, which for a
symmetric operator is the range: `Tᴰ` is then the Moore–Penrose pseudo-inverse.

## Main statements

* `LinearMap.adjoint_drazinInverse`: `(Tᴰ)^* = (T^*)ᴰ`.
* `LinearMap.IsSymmetric.drazinInverse`, `LinearMap.IsPositive.drazinInverse`: symmetry and
  positivity pass to the Drazin inverse.

## Implementation notes

A Mathlib candidate, beside `LinearMap.IsPositive` in
`Mathlib/Analysis/InnerProductSpace/Positive.lean`, once the Drazin inverse is there.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **The adjoint of the Drazin inverse is the Drazin inverse of the adjoint**, `(Tᴰ)^* = (T^*)ᴰ`:
the adjoint, a star operation reversing products, carries the Drazin equations of `Tᴰ` to those
of `(Tᴰ)^*` for `T^*` (`Module.End.eq_drazinInverse_iff`). -/
theorem adjoint_drazinInverse (T : E →ₗ[𝕜] E) :
    adjoint (Module.End.drazinInverse T) = Module.End.drazinInverse (adjoint T) := by
  obtain ⟨k, hk⟩ := Module.End.exists_pow_succ_mul_drazinInverse T
  have hc := Module.End.commute_drazinInverse T
  simp only [← star_eq_adjoint]
  refine Module.End.eq_drazinInverse_iff.2 ⟨?_, hc.star_star, k, ?_⟩
  · rw [← star_mul, ← star_mul, ← mul_assoc, Module.End.drazinInverse_mul_self_mul_drazinInverse]
  · rw [← star_pow, ← star_mul, ← (hc.pow_left (k + 1)).eq, hk, star_pow]

/-- **The Drazin inverse of a symmetric operator is symmetric** (`adjoint_drazinInverse`). -/
theorem IsSymmetric.drazinInverse {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) :
    (Module.End.drazinInverse T).IsSymmetric := by
  rw [isSymmetric_iff_isSelfAdjoint] at hT ⊢
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_drazinInverse, ← star_eq_adjoint, hT.star_eq]

/-- **The Drazin inverse of a positive operator is positive**: it is symmetric
(`IsSymmetric.drazinInverse`), and `⟪x, Tᴰ x⟫ = ⟪x, Tᴰ T Tᴰ x⟫ = ⟪Tᴰ x, T Tᴰ x⟫ ≥ 0`
(`Module.End.drazinInverse_mul_self_mul_drazinInverse`). -/
theorem IsPositive.drazinInverse {T : E →ₗ[𝕜] E} (hT : T.IsPositive) :
    (Module.End.drazinInverse T).IsPositive := by
  have hs := hT.isSymmetric.drazinInverse
  refine ⟨hs, fun x ↦ ?_⟩
  have h : Module.End.drazinInverse T x =
      Module.End.drazinInverse T (T (Module.End.drazinInverse T x)) :=
    (LinearMap.congr_fun (Module.End.drazinInverse_mul_self_mul_drazinInverse T) x).symm
  rw [h, hs]
  exact hT.re_inner_nonneg_left _

end LinearMap
