module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# The orthogonal projection onto the range of a map between complexifications

Let `V`, `V'` be complexifications of finite-dimensional real inner product spaces `E`, `E'`
(`RealForm`), with the extended inner products (`RealForm.sesqExtend`) and the adjoint
`T^*` of a complex linear map `T : V → V'` (`RealForm.adjoint`).  The operator
`T (T^* T)⁻¹ T^*` on `V'` (`RealForm.rangeProj`), with `Ring.inverse` for the inverse, is the
orthogonal projection onto the range of `T` when `T` is injective: it is idempotent
(`RealForm.rangeProj_comp_self`, for every `T`), self-adjoint (`RealForm.adjoint_rangeProj`,
`RealForm.isAdjointPair_rangeProj`), it fixes `T` (`RealForm.rangeProj_comp_self_of_isUnit`)
and its range is that of `T` (`RealForm.range_rangeProj`).  `T^* T` is invertible exactly when
`T` is injective (`RealForm.isUnit_adjoint_comp_self_iff`).

This is the form of the symbol of the projection `D̄ (D̄ᵀ D̄)⁻¹ D̄ᵀ` of the fields onto the gauge
directions (Supplement `S-sec:symbols`, `S-prop:top-level` (a)), `P_T = 1 - Q` being the projection
onto the transverse fields.

## Main definitions

* `RealForm.rangeProj e e' T`: the operator `T (T^* T)⁻¹ T^*`.

## Main statements

* `RealForm.rangeProj_comp_self`: it is idempotent.
* `RealForm.adjoint_rangeProj`, `RealForm.isAdjointPair_rangeProj`: it is self-adjoint.
* `RealForm.rangeProj_comp_self_of_isUnit`, `RealForm.range_rangeProj`: for `T^* T` invertible it
  fixes the range of `T`, and it is onto that range.
* `RealForm.isUnit_adjoint_comp_self_iff`: `T^* T` is invertible exactly when `T` is injective.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')

/-- **The orthogonal projection onto the range of `T`**: `T (T^* T)⁻¹ T^*`, `T^*` the adjoint for
the extended inner products (`RealForm.adjoint`) and the inverse `Ring.inverse` (so that it is `0`
when `T^* T` is not invertible).  It is the orthogonal projection onto the range of `T` when `T` is
injective (`rangeProj_comp_self`, `adjoint_rangeProj`, `range_rangeProj`). -/
def rangeProj (T : V →ₗ[ℂ] V') : Module.End ℂ V' :=
  T ∘ₗ Ring.inverse (e.adjoint e' T ∘ₗ T) ∘ₗ e.adjoint e' T

/-- **`T^* T` is invertible exactly when `T` is injective** (`ker_adjoint_comp_self`). -/
theorem isUnit_adjoint_comp_self_iff [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V') :
    IsUnit (e.adjoint e' T ∘ₗ T) ↔ Function.Injective T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, ker_adjoint_comp_self, LinearMap.ker_eq_bot]

/-- **The projection fixes the range of `T`**, when `T^* T` is invertible. -/
theorem rangeProj_comp_self_of_isUnit {T : V →ₗ[ℂ] V'} (h : IsUnit (e.adjoint e' T ∘ₗ T)) :
    e.rangeProj e' T ∘ₗ T = T := by
  rw [rangeProj, LinearMap.comp_assoc, LinearMap.comp_assoc, ← Module.End.mul_eq_comp
    (Ring.inverse _), Ring.inverse_mul_cancel _ h, Module.End.one_eq_id, LinearMap.comp_id]

/-- **The projection is idempotent**, for every `T`: when `T^* T` is not invertible it is `0`. -/
theorem rangeProj_comp_self (T : V →ₗ[ℂ] V') :
    e.rangeProj e' T ∘ₗ e.rangeProj e' T = e.rangeProj e' T := by
  by_cases h : IsUnit (e.adjoint e' T ∘ₗ T)
  · nth_rw 2 [rangeProj]
    rw [← LinearMap.comp_assoc, e.rangeProj_comp_self_of_isUnit e' h, rangeProj]
  · simp [rangeProj, Ring.inverse_non_unit _ h]

/-- **The projection is self-adjoint**: `(T (T^* T)⁻¹ T^*)^* = T ((T^* T)^*)⁻¹ T^*`
(`adjoint_comp`, `adjoint_adjoint`, `adjoint_ringInverse`). -/
@[simp]
theorem adjoint_rangeProj (T : V →ₗ[ℂ] V') :
    e'.adjoint e' (e.rangeProj e' T) = e.rangeProj e' T := by
  rw [rangeProj, adjoint_comp e' e e', adjoint_comp e' e e, adjoint_adjoint, adjoint_ringInverse,
    adjoint_comp e e' e, adjoint_adjoint, LinearMap.comp_assoc]

/-- **The projection is orthogonal**: it is adjoint to itself for the extended inner product. -/
theorem isAdjointPair_rangeProj (T : V →ₗ[ℂ] V') :
    LinearMap.IsAdjointPair (e'.sesqExtend (innerₗ E')) (e'.sesqExtend (innerₗ E'))
      (e.rangeProj e' T) (e.rangeProj e' T) := by
  simpa using e'.isAdjointPair_adjoint e' (e.rangeProj e' T)

/-- **The projection is onto the range of `T`**, when `T^* T` is invertible. -/
theorem range_rangeProj {T : V →ₗ[ℂ] V'} (h : IsUnit (e.adjoint e' T ∘ₗ T)) :
    LinearMap.range (e.rangeProj e' T) = LinearMap.range T := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  conv_lhs => rw [← e.rangeProj_comp_self_of_isUnit e' h]
  exact LinearMap.range_comp_le_range _ _

end RealForm
