module

public import Mathlib.MeasureTheory.Group.Prod

/-!
# Shears preserve product measures

For a right-invariant measure `μ` on `α` and a measurable `g : β → α`, the shear
`(x, y) ↦ (x * g y, y)` of `α × β` preserves `μ.prod ν`.  The two factors may be different
types; for `β = α` and `g = id` this is Mathlib's `MeasureTheory.measurePreserving_mul_prod`.

## Main statements

* `MeasureTheory.measurePreserving_mul_comp_snd_prod`, and its additive version
  `MeasureTheory.measurePreserving_add_comp_snd_prod`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Group/Prod.lean`.  It is used for the shears
`(z, y) ↦ (z + D y, y)` of `ker T × F` in the theory of fibre integrals
(`ForMathlib/MeasureTheory/Integral/FiberIntegral.lean`).
-/

@[expose] public section

namespace MeasureTheory

open Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **The shear `(x, y) ↦ (x * g y, y)` preserves `μ.prod ν`** when `μ` is right invariant and `g`
is measurable.  This generalises `MeasureTheory.measurePreserving_mul_prod` (`β = α`, `g = id`). -/
@[to_additive measurePreserving_add_comp_snd_prod
/-- **The shear `(x, y) ↦ (x + g y, y)` preserves `μ.prod ν`** when `μ` is right
invariant and `g` is measurable.  This generalises `MeasureTheory.measurePreserving_add_prod`
(`β = α`, `g = id`). -/]
theorem measurePreserving_mul_comp_snd_prod [Mul α] [MeasurableMul₂ α] (μ : Measure α)
    (ν : Measure β) [SFinite μ] [SFinite ν] [μ.IsMulRightInvariant] {g : β → α}
    (hg : Measurable g) :
    MeasurePreserving (fun p : α × β ↦ (p.1 * g p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hskew : MeasurePreserving (fun p : β × α ↦ (p.1, p.2 * g p.1)) (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun y x ↦ x * g y)
      (measurable_snd.mul (hg.comp measurable_fst))
      (Filter.Eventually.of_forall fun y ↦ map_mul_right_eq_self μ (g y))
  exact (measurePreserving_swap.comp hskew).comp measurePreserving_swap

end MeasureTheory
