module

public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# What the weighted action reads of the configuration

The action `A(w, U)` with the plaquette at `x` weighted by `w(x)` (`weightedAction`; Core
`def:density`(i)) is a function of the plaquettes of `U` at the sites where `w` does not vanish.

## Main statements

* `CoreLean.WilsonLoop.weightedAction_congr_of_plaq`: two configurations with the same plaquettes
  there have the same weighted action.
* `CoreLean.WilsonLoop.weightedAction_congr_of_bondsIn`: so have two configurations which agree on
  the bonds in a set which contains the corners of these plaquettes.

## Implementation notes

These are lemmas on `weightedAction` of `Lattice/WeightedAction.lean`.  They have a file of their
own since `EqOnBondsIn` is not available there.

## References

* Core, `def:density`(i), `lem:action`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {w : Site n → ℝ} {U U' : Config N n}

/-- **The weighted action reads the configuration through the plaquettes of nonzero weight.** -/
theorem weightedAction_congr_of_plaq
    (h : ∀ x, w x ≠ 0 → ∀ μ ν, μ < ν → plaq U μ ν x = plaq U' μ ν x) :
    weightedAction w U = weightedAction w U' := by
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hμν
  · by_cases hx : w x = 0
    · simp only [hx, Complex.ofReal_zero, zero_mul]
    · simp only [actionTerm, h x hx μ ν hμν]
  · rfl

/-- The weighted action depends only on the configuration on the bonds of a set which contains the
corners of the plaquettes with a nonzero weight. -/
theorem weightedAction_congr_of_bondsIn {X : Finset (Site n)} (h : EqOnBondsIn X U U')
    (hw : ∀ x, w x ≠ 0 → ∀ μ ν : Fin 4, μ < ν → plaqCorners x μ ν ⊆ X) :
    weightedAction w U = weightedAction w U' :=
  weightedAction_congr_of_plaq fun x hx μ ν hμν ↦ plaq_congr_of_bondsIn h (hw x hx μ ν hμν)

end CoreLean.WilsonLoop
