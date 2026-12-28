module

public import CoreLean.WilsonLoop.Core.LocalisedSetting

/-!
# The trivial localisation of a sequence of domains

The norms in the units of a sequence (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:unit-norms`) are defined for a `LocalisedSetting`, which contains a second sequence and two
sets.  For a sequence alone they are those of its trivial localisation.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedSetting.ofSeq`: the localised sequence is the sequence itself, and
  the support and the set of the fields are empty.

## References

* Core, `sec:chain-estimates`, `eq:unit-norms`, `def:localised-sequence`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT}

/-- **The trivial localisation of a sequence** (Core, `eq:unit-norms`): the norms of the units read
the sequence only, not its localisation, which is empty here. -/
@[simps]
def LocalisedSetting.ofSeq (D : DomainSeq S e he R) : LocalisedSetting he R he R where
  D := D
  D' := D
  Y := ∅
  X := ∅
  Ω_subset _ := Subset.rfl
  unitCube_subset x hx := absurd hx (notMem_empty x)

end CoreLean.WilsonLoop
