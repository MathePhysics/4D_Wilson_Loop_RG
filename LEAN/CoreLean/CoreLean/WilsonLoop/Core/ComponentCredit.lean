module

public import CoreLean.WilsonLoop.Core.ComponentSizes
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentProductSum

/-!
# The credits of the components of a region of large fields

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:large-field-factors`) bounds the factor
of a component `Z` of the region of large fields of the order `j` by `e^{-c(Z)}`, where the *credit*
`c(Z)` contains a fixed reserve `ι_j` and, if `Z` is big, the multiple `μ_j D_j(Z)` of its number of
boxes.  [WL] sums the products of these factors over all regions
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:pattern-sum`).

## Main definitions

* `CubeSystem.componentCredit`: the part `ι + μ D_j(Z) 1_big(Z)` of the credit.

## Main statements

* `CubeSystem.componentCredit_mono`: the credit increases with `ι` and `μ`.
* `Cubes.sum_prod_touchComponents_le`: the sum over the nonempty regions of the product of a
  nonnegative function over their components is at most `e^S - 1`, with its sum `S` over the
  connected unions of cubes.

## Implementation notes

* The components are those for the chains of touching cubes (`Cubes.touchComponents`), as in the
  Core (`def:component-weight`(ii), `def:component-sizes`).  The components for the chains of walls
  (`Cubes.components`) are finer, and a reserve `ι` for each of them would be more than the Core
  proves.
* The part `ω_j (N*_j - b_j(Z))_+` of the credit, for the clock, is not negative, and [WL] drops
  it.

## References

* Core, `def:component-sizes`, `prop:large-field-factors`; [WL] `eq:pattern-sum`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

open Classical in
/-- **The credit `ι + μ D_j(Z) 1_big(Z)`** of a union `Z` of cubes of `𝗋_j` (Core,
`prop:large-field-factors`, `eq:large-field-factor`, without the part of the clock), for the
reserve `ι` and the credit `μ` of a box. -/
def componentCredit (hj : j ≤ C.k) (ι μ : ℝ) (Z : Finset (C.r j hj).Idx) : ℝ :=
  ι + if C.IsBigComponent hj Z then μ * Cubes.boxCount Z else 0

/-- The credit of a component increases with the reserve and with the credit of a box. -/
theorem componentCredit_mono (hj : j ≤ C.k) {ι ι' μ μ' : ℝ} (hι : ι ≤ ι') (hμ : μ ≤ μ')
    (Z : Finset (C.r j hj).Idx) : C.componentCredit hj ι μ Z ≤ C.componentCredit hj ι' μ' Z := by
  unfold componentCredit
  gcongr
  split_ifs
  · gcongr
  · exact le_rfl

end CubeSystem

open Classical in
/-- **The sum over the nonempty regions of the product over their components** of a nonnegative
function is at most `e^S - 1`, where `S` is its sum over the connected unions of cubes, both for the
chains of touching cubes ([WL] `eq:pattern-sum`;
`SimpleGraph.sum_erase_empty_prod_parts_componentsIn_le`). -/
theorem Cubes.sum_prod_touchComponents_le {m : ℕ} [NeZero m] {a : Finset (Fin 4 → ZMod m) → ℝ}
    (ha : ∀ X, 0 ≤ a X) :
    ∑ U ∈ univ.erase ∅, ∏ X ∈ touchComponents U, a X ≤
      Real.exp (∑ X with IsTouchConn X, a X) - 1 := by
  simp only [touchComponents_eq, isTouchConn_iff]
  exact (touchGraph m).sum_erase_empty_prod_parts_componentsIn_le ha

end WilsonLoop

end CoreLean
