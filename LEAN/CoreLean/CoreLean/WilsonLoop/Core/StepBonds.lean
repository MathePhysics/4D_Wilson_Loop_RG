module

public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# The bonds `𝖻(Ω_{n+1})` of a step to a region

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`,
`thm:step-identity`) from the order `n` to the order `n + 1`, to a region `Ω_{n+1}` (a set of cubes
of the grid `𝗋_{n+1}`), integrates the field of `T^{(n)}` on the bonds `𝖻(Ω_{n+1})` with an end in
the region; off them the field `eq:step-field` is `V^{out}_n`.  The objects of a step which read a
field of `T^{(n)}` off these bonds only are stated with `GField.extensions (C.stepBonds hk Ω) V`:
`V' ∈ GField.extensions (C.stepBonds hk Ω) V` says that `V'` agrees with `V` off `𝖻(Ω_{n+1})`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.stepBonds hk Ω`: the bonds `𝖻(Ω_{n+1})`, that is
  `Scales.bondsMeeting n` of the union of the cubes of `Ω`.

## Main statements

* `CubeSystem.mem_stepBonds`: a bond is in `𝖻(Ω_{n+1})` iff one of its ends is in the region.
* `CubeSystem.stepBonds_mono`: `𝖻(Ω_{n+1})` grows with the region.

## Implementation notes

The bonds `𝖻^*(𝒪)` of `def:step-setting`(ii) are `Scales.stepStarBonds` (`Core/StepSetting.lean`),
for a set `𝒪` of fine sites; `𝖻(Ω_{n+1})` is its set `𝖻(𝒪)` at `𝒪` the union of the cubes of the
region.  This file sits apart from `Core/StepSetting.lean` so that the files which read a field
off `𝖻(Ω_{n+1})` need not import the combinatorics of the central bonds.

## References

* Core, `def:step-setting`, `thm:step-identity`, `eq:step-field`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace CubeSystem

variable (C : CubeSystem) {n : ℕ} (hk : n < C.k)

/-- **The bonds `𝖻(Ω_{n+1})` of a step to a region** (Core, `def:step-setting`(ii),
`thm:step-identity`): the bonds of `T^{(n)}` with an end in the region `Ω_{n+1}`, a union of cubes
of `𝗋_{n+1}` (`Scales.bondsMeeting`).  The field `eq:step-field` is `V^{out}_n` off them. -/
abbrev stepBonds (Ω : Finset (C.r (n + 1) hk).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n hk.le ((C.r (n + 1) hk).unionSites Ω)

variable {C hk}

/-- A bond is in `𝖻(Ω_{n+1})` if and only if one of its ends is in the region. -/
theorem mem_stepBonds {Ω : Finset (C.r (n + 1) hk).Idx} {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ C.stepBonds hk Ω ↔ (C.cells n hk.le).centre b.2 ∈ (C.r (n + 1) hk).unionSites Ω ∨
      (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ (C.r (n + 1) hk).unionSites Ω :=
  Scales.mem_bondsMeeting

/-- `𝖻(Ω_{n+1})` grows with the region. -/
theorem stepBonds_mono {Ω Ω' : Finset (C.r (n + 1) hk).Idx} (h : Ω ⊆ Ω') :
    C.stepBonds hk Ω ⊆ C.stepBonds hk Ω' :=
  Scales.bondsMeeting_mono (CubeGrid.unionSites_mono h)

end CubeSystem

end WilsonLoop

end CoreLean
