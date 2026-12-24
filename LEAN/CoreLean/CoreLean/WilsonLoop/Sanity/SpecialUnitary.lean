module

public import CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary
public import CoreLean.WilsonLoop.MainTheorem

@[expose] public section

/-!
# Sanity check: the main theorem applies to `SU(N)`

[WL] states its main theorem (`thm:main`) and the nonvanishing of the limits
(`prop:nonvanishing`) for "a compact connected simple Lie group in a fixed unitary realisation
`G ⊂ U(N)`" (`sec:lattice-theory`), with `SU(N)` as its example.  This file discharges the
hypotheses of `CoreLean.WilsonLoop.boundAndLimit` for `SU(N)` in its defining representation,
`N ≥ 2`, so that the theorem is not vacuous for the example of [WL].  For `SU(N)` the window of the
bare coupling is that of the one-loop coefficient `c = 11 N² / (24 π²)`
(`CoreLean.GaugeGroup.oneLoopCoefficient_specialUnitary`).

## Main statements

* `CoreLean.WilsonLoop.boundAndLimit_specialUnitary`: **[WL] `thm:main` (bound and limit) and
  `prop:nonvanishing` for `SU(N)`**, `N ≥ 2`.
* `CoreLean.WilsonLoop.existentialBoundAndLimit_specialUnitary`: its construction-free form.
-/

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-- **[WL] `thm:main` (bound and limit) and `prop:nonvanishing` for `SU(N)`**, `N ≥ 2`:
`boundAndLimit` with its hypotheses discharged: compactness by the instance
`GaugeGroup.compactSpace_specialUnitary`, connectedness by the instance
`GaugeGroup.pathConnectedSpace_specialUnitary` and simplicity by
`GaugeGroup.isSimple_specialUnitary`.  The conclusion contains the bound and the limit
(`BoundAndLimit`) and the nonvanishing of the limits (`Nonvanishing`). -/
theorem boundAndLimit_specialUnitary (hN : 2 ≤ N) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction (specialUnitary N) L, BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar :=
  boundAndLimit _ (isSimple_specialUnitary hN) Λstar L hΛ hOdd hL

/-- **The construction-free form of [WL] `thm:main` and `prop:nonvanishing` for `SU(N)`**,
`N ≥ 2`. -/
theorem existentialBoundAndLimit_specialUnitary (hN : 2 ≤ N) :
    ExistentialBoundAndLimit (specialUnitary N) :=
  existentialBoundAndLimit _ (isSimple_specialUnitary hN)

end WilsonLoop

end CoreLean
