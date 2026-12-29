module

public import CoreLean.WilsonLoop.Core.ComponentForm

/-!
# The bonds of a component of the region of large fields (Core, `def:density`(iv))
-/


@[expose] public section

open MeasureTheory Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The bonds of `T^{(n)}` which meet a component** `X` (Core, `def:density`(iv)), or any union
`X` of cubes of `π_n`. -/
abbrev regionBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)

/-- **The bonds of a component** (Core, `def:density`(iv)): the bonds of `T^{(n)}` which meet the
union `X` of cubes of `π_n` and are not among the Haar distributed bonds `haarBonds` (ledger #79):
those which have no end in `Ω_n`, and those which meet a relic region of the scale `n`. -/
def componentBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.regionBonds X \ ℓ.haarBonds

variable {ℓ X} in
theorem mem_componentBonds {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ ℓ.componentBonds X ↔ b ∈ ℓ.regionBonds X ∧ b ∉ ℓ.haarBonds :=
  mem_sdiff

theorem componentBonds_disjoint_haarBonds : Disjoint (ℓ.componentBonds X) ℓ.haarBonds :=
  sdiff_disjoint

end Label

namespace DensityTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : DensityTerm C G n)

variable [CompactSpace G.carrier]

attribute [instance] ComponentForm.measurableSpace ComponentForm.sigmaFinite

namespace ComponentForm

variable {t} (f : t.ComponentForm)

variable {t' : DensityTerm C G n} (f' : t'.ComponentForm)

end ComponentForm

end DensityTerm

end WilsonLoop

end CoreLean
