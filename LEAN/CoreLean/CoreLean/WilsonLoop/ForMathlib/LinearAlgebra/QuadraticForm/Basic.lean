import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Positive definite and anisotropic quadratic forms: restriction and nondegeneracy

* `QuadraticMap.PosDef.comp_of_injective`: the restriction `Q ∘ f` of a positive definite
  quadratic map along an injective linear map is positive definite; e.g. the restriction of a
  form on the functions on a set to the functions on a subset, extended by zero
  (`Function.ExtendByZero.linearMap`).
* `QuadraticForm.nondegenerate_associated_of_anisotropic`,
  `QuadraticMap.PosDef.nondegenerate_associated`: the polar bilinear form of an anisotropic (e.g.
  positive definite) quadratic form is nondegenerate on both sides.
* `QuadraticForm.apply_eq_dotProduct_toMatrix'`: on `n → R`, `Q x = x ⬝ᵥ A x` with `A` the matrix
  of `Q`.

A Mathlib candidate, for `Mathlib/LinearAlgebra/QuadraticForm/Basic.lean`.
-/

namespace QuadraticMap

section PosDef

variable {R M M' N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] [PartialOrder N] [AddCommMonoid N] [Module R N]

/-- **The restriction of a positive definite quadratic map along an injective linear map is
positive definite.** -/
theorem PosDef.comp_of_injective {Q : QuadraticMap R M N} (hQ : Q.PosDef) {f : M' →ₗ[R] M}
    (hf : Function.Injective f) : (Q.comp f).PosDef := fun _ hx ↦
  hQ _ fun h ↦ hx (hf (h.trans (map_zero f).symm))

end PosDef

end QuadraticMap

namespace QuadraticForm

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- **The polar form of an anisotropic quadratic form is nondegenerate.** -/
theorem nondegenerate_associated_of_anisotropic {Q : QuadraticForm R M} (hQ : Q.Anisotropic) :
    (QuadraticMap.associated Q).Nondegenerate :=
  (associated_isSymm R Q).isRefl.nondegenerate_iff_separatingLeft.2
    (QuadraticMap.separatingLeft_of_anisotropic Q hQ)

end QuadraticForm

/-- **The polar form of a positive definite quadratic form is nondegenerate.** -/
theorem QuadraticMap.PosDef.nondegenerate_associated {R M : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (hQ : Q.PosDef) : (QuadraticMap.associated Q).Nondegenerate :=
  QuadraticForm.nondegenerate_associated_of_anisotropic hQ.anisotropic

namespace QuadraticForm

variable {R n : Type*} [CommRing R] [Invertible (2 : R)] [Fintype n] [DecidableEq n]

open Matrix in
/-- **A quadratic form on `n → R` in terms of its matrix**: `Q x = x ⬝ᵥ (A *ᵥ x)`,
`A = Q.toMatrix'`. -/
theorem apply_eq_dotProduct_toMatrix' (Q : QuadraticForm R (n → R)) (x : n → R) :
    Q x = x ⬝ᵥ (Q.toMatrix' *ᵥ x) := by
  rw [QuadraticForm.toMatrix', ← Matrix.toLinearMap₂'_apply']
  simp [QuadraticMap.associated_eq_self_apply]

end QuadraticForm
