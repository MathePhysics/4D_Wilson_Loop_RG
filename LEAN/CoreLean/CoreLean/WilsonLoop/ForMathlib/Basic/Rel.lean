module

public import Mathlib.Basic.Rel

@[expose] public section

/-!
# The preimage under a relation as a projection

The preimage `R.preimage t` of a set `t ⊆ Y` under a relation `R ⊆ X × Y` is the projection to
`X` of `R ∩ (univ ×ˢ t)`. This is how closedness or measurability of the preimage is derived from
that of `R`: by the closed projection `isClosedMap_fst_of_compactSpace` for a compact `Y`, or by
the Lusin–Souslin theorem for an injective projection.

## Main results

* `SetRel.preimage_eq_image_fst`: `R.preimage t = Prod.fst '' (R ∩ univ ×ˢ t)`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Basic/Rel.lean`.
-/

open Set

namespace SetRel

variable {X Y : Type*}

/-- The preimage of `t` under `R` is the projection to the first factor of the points of `R`
whose second coordinate lies in `t`. -/
theorem preimage_eq_image_fst (R : SetRel X Y) (t : Set Y) :
    R.preimage t = Prod.fst '' (R ∩ univ ×ˢ t) := by
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨(x, y), ⟨hxy, mem_univ x, hy⟩, rfl⟩, ?_⟩
  rintro ⟨⟨x, y⟩, ⟨hxy, -, hy⟩, rfl⟩
  exact ⟨y, hy, hxy⟩

end SetRel
