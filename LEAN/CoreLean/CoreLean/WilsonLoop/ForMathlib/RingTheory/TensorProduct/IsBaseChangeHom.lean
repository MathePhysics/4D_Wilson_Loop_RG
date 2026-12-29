module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-!
# Base change of linear maps: the lift as an equivalence, and the endomorphism algebra

Let `α : M →ₗ[R] P` be a base change of `M` to `S` (`IsBaseChange S α`).  Mathlib's
`IsBaseChange.lift` extends an `R`-linear map `M → Q` into an `S`-module to an `S`-linear map
`P → Q`, and `IsBaseChange.endHom` sends an endomorphism `f` of `M` to the endomorphism of `P`
which extends `α ∘ f`.  This file adds:

* `IsBaseChange.liftEquiv`: the lift as an `S`-linear equivalence
  `(M →ₗ[R] Q) ≃ₗ[S] (P →ₗ[S] Q)`, with inverse the restriction along `α`;
* `IsBaseChange.endHom_mul` and `IsBaseChange.endAlgHom`: `endHom` is a homomorphism of
  `R`-algebras `Module.End R M →ₐ[R] Module.End S P`;
* `IsBaseChange.trace_endHom`: for `M` finite free, `Tr_S (endHom f) = algebraMap R S (Tr_R f)`,
  the companion of Mathlib's `IsBaseChange.det_endHom`.

For a real form `E` of a complex vector space `V` (`RealForm`, `IsBaseChange ℂ incl`) these are the
complex linear extensions of real linear maps
(`ForMathlib/LinearAlgebra/Complex/RealFormExtend.lean`).
-/

@[expose] public section

open LinearMap TensorProduct Module

namespace IsBaseChange

section Semiring

variable {R S M P Q : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] [AddCommMonoid M]
  [Module R M] [AddCommMonoid P] [Module R P] [Module S P] [IsScalarTower R S P] [AddCommMonoid Q]
  [Module R Q] [Module S Q] [IsScalarTower R S Q] {α : M →ₗ[R] P} (j : IsBaseChange S α)

/-- **The lift as an equivalence**: `R`-linear maps `M → Q` into an `S`-module are the `S`-linear
maps `P → Q`, `g ↦ j.lift g`, with inverse the restriction along `α`
(`liftEquiv_symm_apply`). -/
noncomputable def liftEquiv : (M →ₗ[R] Q) ≃ₗ[S] (P →ₗ[S] Q) :=
  LinearMap.liftBaseChangeEquiv S ≪≫ₗ j.equiv.arrowCongr (LinearEquiv.refl S Q)

@[simp]
theorem liftEquiv_apply (g : M →ₗ[R] Q) : j.liftEquiv g = j.lift g :=
  j.algHom_ext _ _ fun m ↦ by simp [liftEquiv, LinearEquiv.arrowCongr_apply, j.lift_eq,
    j.equiv_symm_apply]

@[simp]
theorem liftEquiv_symm_apply (g : P →ₗ[S] Q) :
    j.liftEquiv.symm g = g.restrictScalars R ∘ₗ α := by
  rw [LinearEquiv.symm_apply_eq, liftEquiv_apply]
  exact j.algHom_ext _ _ fun m ↦ by rw [j.lift_eq]; rfl

/-- `endHom` is multiplicative. -/
theorem endHom_mul (f g : Module.End R M) : j.endHom (f * g) = j.endHom f * j.endHom g :=
  j.algHom_ext _ _ fun m ↦ by simp [endHom_comp_apply]

/-- **The base change of endomorphisms as a homomorphism of `R`-algebras**
`Module.End R M →ₐ[R] Module.End S P`, `f ↦ j.endHom f`. -/
noncomputable def endAlgHom : Module.End R M →ₐ[R] Module.End S P :=
  AlgHom.ofLinearMap ((j.endHom).restrictScalars R) j.endHom_one j.endHom_mul

@[simp]
theorem endAlgHom_apply (f : Module.End R M) : j.endAlgHom f = j.endHom f :=
  rfl

end Semiring

section Ring

variable {R S M P : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [Free R M] [Module.Finite R M] [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
  {α : M →ₗ[R] P} (j : IsBaseChange S α)

/-- **The trace of the base change of an endomorphism** of a finite free module is the image of
its trace: `Tr_S (endHom f) = algebraMap R S (Tr_R f)` (compare `IsBaseChange.det_endHom`). -/
theorem trace_endHom (f : Module.End R M) :
    LinearMap.trace S P (j.endHom f) = algebraMap R S (LinearMap.trace R M f) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    simp [Subsingleton.elim f 0]
  let b := Module.finBasis R M
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.trace_eq_matrix_trace S (j.basis b),
    endHom_toMatrix, Matrix.trace, Matrix.trace, map_sum]
  rfl

end Ring

end IsBaseChange
