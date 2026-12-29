module

public import CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary
public import CoreLean.WilsonLoop.MainTheorem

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
  `prop:nonvanishing` for `SU(N)`**, `N ≥ 2`, for the construction of [WL].
* `CoreLean.WilsonLoop.exists_boundAndLimit_specialUnitary`: the same for some RG construction.
* `CoreLean.WilsonLoop.existentialBoundAndLimit_specialUnitary`: its construction-free form.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ}

/-- **[WL] `thm:main` (bound and limit) and `prop:nonvanishing` for `SU(N)`**, `N ≥ 2`, for the
construction of [WL]: `boundAndLimit` with its hypotheses discharged: compactness by the instance
`GaugeGroup.compactSpace_specialUnitary`, connectedness by the instance
`GaugeGroup.pathConnectedSpace_specialUnitary` and simplicity by
`GaugeGroup.isSimple_specialUnitary`.  The conclusion contains the identities of the construction
(`RGConstruction.IsWLConstruction`), the bound and the limit (`BoundAndLimit`) and the
nonvanishing of the limits (`Nonvanishing`). -/
theorem boundAndLimit_specialUnitary (hN : 2 ≤ N) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    haveI : NeZero N := ⟨by omega⟩
    ∀ᶠ P in ZeroCouplingSetting.wlRegime (specialUnitary N) L,
      ∃ (T : TermConstants) (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
        (𝔇 : PC.RunFamily _) (rg : RGConstruction (specialUnitary N) L),
        rg.IsWLConstruction PC T P βc 𝔇 ∧
          BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar :=
  boundAndLimit _ (isSimple_specialUnitary hN) Λstar L hΛ hOdd hL

/-- **[WL] `thm:main` (bound and limit) and `prop:nonvanishing` for `SU(N)`**, `N ≥ 2`, for some
RG construction: `exists_boundAndLimit` with its hypotheses discharged as in
`boundAndLimit_specialUnitary`. -/
theorem exists_boundAndLimit_specialUnitary (hN : 2 ≤ N) (Λstar : ℝ) (L : ℕ) [NeZero L]
    (hΛ : 2 ≤ Λstar) (hOdd : Odd L) (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction (specialUnitary N) L, BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar :=
  exists_boundAndLimit _ (isSimple_specialUnitary hN) Λstar L hΛ hOdd hL

/-- **The construction-free form of [WL] `thm:main` and `prop:nonvanishing` for `SU(N)`**,
`N ≥ 2`. -/
theorem existentialBoundAndLimit_specialUnitary (hN : 2 ≤ N) :
    ExistentialBoundAndLimit (specialUnitary N) :=
  existentialBoundAndLimit _ (isSimple_specialUnitary hN)

end WilsonLoop

end CoreLean
