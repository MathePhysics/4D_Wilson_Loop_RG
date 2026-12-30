module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Seminorms on a complex star module and the real and imaginary parts

A complex seminorm which `star` does not increase does not increase under the real part
`ℜ z = (z + star z) / 2` and the imaginary part `ℑ z = -i (z - star z) / 2`.

## Main statements

* `Seminorm.map_realPart_le`, `Seminorm.map_imaginaryPart_le`.

## Implementation notes

These generalise `realPart.norm_le` and `imaginaryPart.norm_le` of
`Mathlib/Analysis/Complex/Basic.lean` from the norm of a normed star group to a seminorm, with no
topology on the module, and would go next to them.

## References

* Supplement, `lem:two-constants-real` (a norm invariant under the conjugation of a real form).
-/

public section

open Complex

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [StarAddMonoid X] [StarModule ℂ X]

namespace Seminorm

/-- A seminorm which does not increase under `star` does not increase under the real part. -/
theorem map_realPart_le (p : Seminorm ℂ X) (hp : ∀ z, p (star z) ≤ p z) (z : X) :
    p (realPart z : X) ≤ p z := by
  calc p (realPart z : X) = ‖((2⁻¹ : ℝ) : ℂ)‖ * p (z + star z) := by
        rw [realPart_apply_coe, ← Complex.coe_smul, map_smul_eq_mul]
    _ ≤ 2⁻¹ * (p z + p z) := by
        rw [norm_real, Real.norm_of_nonneg (by norm_num)]
        gcongr
        exact (map_add_le_add _ _ _).trans (add_le_add le_rfl (hp z))
    _ = p z := by ring

/-- A seminorm which does not increase under `star` does not increase under the imaginary
part. -/
theorem map_imaginaryPart_le (p : Seminorm ℂ X) (hp : ∀ z, p (star z) ≤ p z) (z : X) :
    p (imaginaryPart z : X) ≤ p z := by
  calc p (imaginaryPart z : X) = p (realPart (I • z) : X) := by
        rw [realPart_I_smul, NegMemClass.coe_neg, map_neg_eq_map]
    _ ≤ p (I • z) := p.map_realPart_le hp _
    _ = p z := by rw [map_smul_eq_mul, norm_I, one_mul]

end Seminorm
