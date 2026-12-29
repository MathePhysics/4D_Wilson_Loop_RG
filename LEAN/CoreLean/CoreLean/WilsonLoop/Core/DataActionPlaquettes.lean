module

public import CoreLean.WilsonLoop.Core.DataAction
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn

/-!
# The least action in the data as an action on a support

The increment `Φ` of Core `eq:data-action` is stated for the regions of upstream, with the action
`supportActionC` on a set of sites of the lattice of the sequence.  This action is
`plaquetteActionOn` with the weight `1`, the first term of the splitting `F = Φ - Φ_{1-ζ}` of
`prop:box-denominator`.

## Main statements

* `CoreLean.RetainedVariational.supportActionC_eq_plaquetteActionOn`: the two actions agree.
* `CoreLean.RetainedVariational.dataAction_eq_plaquetteActionOn_sub`: `Φ(B)` is the difference of
  the actions of `e^{iφ(B)} U` and of `U`.

## References

* Core, `eq:data-action`, `lem:data-action`(i), `prop:box-denominator` (“The exponent”).
-/

@[expose] public section

namespace CoreLean.RetainedVariational

open Lattices PairConcrete SequenceIndex WilsonLoop

variable {N : ℕ} {S : SeqDom} (W : Finset (Site (SequenceAverages.N0 S)))
  (U : Config N (SequenceAverages.N0 S))

/-- The action `A_W` of Core `eq:data-action` is the action on `W` with the weight `1`. -/
theorem supportActionC_eq_plaquetteActionOn :
    supportActionC (W : Set (Site (SequenceAverages.N0 S))) U = plaquetteActionOn W 1 U := by
  rw [plaquetteActionOn_eq_plaquetteAction_ite, supportActionC]
  simp only [plaqIn_coe_iff, Pi.one_apply]

/-- `Φ(B) = A_W(e^{iφ(B)} U) - A_W(U)` (Core `eq:data-action`). -/
theorem dataAction_eq_plaquetteActionOn_sub
    (φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S))
    (B : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    dataAction (W : Set (Site (SequenceAverages.N0 S))) U φ B =
      plaquetteActionOn W 1 (expMul (aC S) (φ B) U) - plaquetteActionOn W 1 U := by
  simp only [dataAction, supportActionC_eq_plaquetteActionOn]

end CoreLean.RetainedVariational
