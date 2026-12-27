module

public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The weighted action on a support as a function of the weight

`plaquetteActionOn W ζ U` is linear in the weight `ζ`.

## Main statements

* `CoreLean.WilsonLoop.plaquetteActionOn_add_weight`, `plaquetteActionOn_sub_weight`,
  `plaquetteActionOn_smul_weight`.

## References

* Core, `def:support`(iii), `def:box-weight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m : ℕ} [NeZero m] (W : Finset (Site m)) (ζ ζ' : Site m × Fin 4 × Fin 4 → ℝ)
  (U : Config N m)

/-- The weighted action for a sum of two weights. -/
theorem plaquetteActionOn_add_weight :
    plaquetteActionOn W (ζ + ζ') U = plaquetteActionOn W ζ U + plaquetteActionOn W ζ' U := by
  simp only [plaquetteActionOn, Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]

/-- The weighted action for a difference of two weights. -/
theorem plaquetteActionOn_sub_weight :
    plaquetteActionOn W (ζ - ζ') U = plaquetteActionOn W ζ U - plaquetteActionOn W ζ' U := by
  simp only [plaquetteActionOn, Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

/-- The weighted action for a multiple of a weight. -/
theorem plaquetteActionOn_smul_weight (g : ℝ) :
    plaquetteActionOn W (g • ζ) U = g * plaquetteActionOn W ζ U := by
  simp only [plaquetteActionOn, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_sum]

end CoreLean.WilsonLoop
