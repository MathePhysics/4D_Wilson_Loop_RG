module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

@[expose] public section

/-!
# Positive definite and anisotropic quadratic forms: restriction and nondegeneracy

* `QuadraticForm.exists_posDef`: a finite-dimensional vector space over an ordered field carries a
  positive definite quadratic form.
* `QuadraticMap.PosDef.comp_of_injective`: the restriction `Q ∘ f` of a positive definite
  quadratic map along an injective linear map is positive definite; e.g. the restriction of a
  form on the functions on a set to the functions on a subset, extended by zero
  (`Function.ExtendByZero.linearMap`).
* `QuadraticForm.nondegenerate_associated_of_anisotropic`,
  `QuadraticMap.PosDef.nondegenerate_associated`: the polar bilinear form of an anisotropic (e.g.
  positive definite) quadratic form is nondegenerate on both sides.
* `QuadraticForm.apply_eq_dotProduct_toMatrix'`: on `n → R`, `Q x = x ⬝ᵥ A x` with `A` the matrix
  of `Q`.
* `QuadraticForm.toMatrix'_comp_equivFun_symm`, `QuadraticForm.apply_eq_dotProduct_toMatrix`:
  in the coordinates `c = b.equivFun x` of a basis `b`, `Q x = c ⬝ᵥ M c` with the matrix `M` of
  the polar form in `b`.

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

/-- **Every finite-dimensional vector space over an ordered field carries a positive definite
quadratic form**: the sum of the squares of the coordinates in a basis. -/
theorem QuadraticForm.exists_posDef {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    ∃ Q : QuadraticForm K V, Q.PosDef := by
  set b := Module.finBasis K V
  refine ⟨∑ i, QuadraticMap.sq.comp (b.coord i), fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff b.equivFun).2 hx)
  have hi' : b.repr x i ≠ 0 := by simpa using hi
  simp only [FunLike.coe_sum, Finset.sum_apply, QuadraticMap.comp_apply,
    QuadraticMap.sq_apply, Module.Basis.coord_apply]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi'⟩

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

section Basis

variable {R ι V : Type*} [CommRing R] [Invertible (2 : R)] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module R V]

/-- The matrix of a quadratic form read in the coordinates of a basis is the matrix of its polar
form in that basis. -/
theorem QuadraticForm.toMatrix'_comp_equivFun_symm (Q : QuadraticForm R V)
    (b : Module.Basis ι R V) :
    QuadraticForm.toMatrix' (Q.comp (b.equivFun.symm : (ι → R) →ₗ[R] V)) =
      LinearMap.BilinForm.toMatrix b (QuadraticMap.associated Q) := by
  ext i j
  simp [QuadraticForm.toMatrix', LinearMap.toMatrix₂'_apply, LinearMap.BilinForm.toMatrix_apply,
    QuadraticMap.associated_comp]

open Matrix in
/-- **A quadratic form in the coordinates of a basis**: `Q x = c ⬝ᵥ (M *ᵥ c)` for
`c = b.equivFun x` and the matrix `M` of the polar form of `Q` in `b`. -/
theorem QuadraticForm.apply_eq_dotProduct_toMatrix (Q : QuadraticForm R V)
    (b : Module.Basis ι R V) (x : V) : Q x = b.equivFun x ⬝ᵥ
      (LinearMap.BilinForm.toMatrix b (QuadraticMap.associated Q) *ᵥ b.equivFun x) := by
  rw [← toMatrix'_comp_equivFun_symm, ← apply_eq_dotProduct_toMatrix']
  simp

end Basis
