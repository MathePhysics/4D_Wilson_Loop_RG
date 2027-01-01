module

public import CoreLean.WilsonLoop.Core.LabelShift

/-!
# Blocking the whole torus

`blockPreimage_univ` complements `blockPreimage_empty` for the two extreme regions of a
shifted history. Both runs start with the whole torus (Supplement `def:equal-data`).
The Lean region history also uses it beyond the last order when computing birth scales
for [WL] `eq:young-old`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {n m s : ℕ} [NeZero n]

/-- The preimage of the whole lattice is the whole lattice. -/
@[simp]
theorem blockPreimage_univ [NeZero m] : blockPreimage s n (univ : Finset (Site m)) = univ := by
  ext x
  simp

end CoreLean.WilsonLoop
