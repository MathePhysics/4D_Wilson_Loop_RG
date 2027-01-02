module

public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# Collection at the stopping order

## Main definitions

* `CollectionRadii.stoppedScale` is the order charged for missing operation domains.
* `Label.collectionVolume` bounds their local cost in points of the source grid.

## Main statements

The `_of_lt` and `_of_le` lemmas give the two cases. `CollectionRadii.stoppedScale_le`
places the charge within the history.

## Implementation notes

Before collection, one layer of neighbours costs at most `3⁴` times the point count.
Once the collection order is reached, each coarse cell accounts for `L^(4 D_j)` points.

## References

Core `def:collection`, `eq:collection-depth`. Supplement `prop:two-run-stopping`,
`eq:stopped-density`, comparison of constants.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- Charge order `j` to its collection scale if reached by order `n`, and to itself
otherwise (Core `def:collection`, Supplement `prop:two-run-stopping`). -/
noncomputable def CollectionRadii.stoppedScale (R : CollectionRadii) (C : CubeSystem)
    (n j : ℕ) : ℕ :=
  if n < R.collectScale C j then j else R.collectScale C j

variable {C : CubeSystem} {n j : ℕ} {R : CollectionRadii}

@[simp] theorem CollectionRadii.stoppedScale_of_lt (h : n < R.collectScale C j) :
    R.stoppedScale C n j = j :=
  ite_eq_left h

@[simp] theorem CollectionRadii.stoppedScale_of_le (h : R.collectScale C j ≤ n) :
    R.stoppedScale C n j = R.collectScale C j :=
  ite_eq_right h.not_gt

/-- Each charge in Supplement `eq:stopped-density` falls within the stopped history. -/
theorem CollectionRadii.stoppedScale_le (R : CollectionRadii) (C : CubeSystem) (hj : j ≤ n) :
    R.stoppedScale C n j ≤ n := by
  rcases lt_or_ge n (R.collectScale C j) with hm | hm
  · exact (CollectionRadii.stoppedScale_of_lt hm).trans_le hj
  · exact (CollectionRadii.stoppedScale_of_le hm).trans_le hm

/-- Local volume for the missing operation domains of Supplement `prop:two-run-stopping`,
bounding the count in the enlargement of `Z_j` or the fine points of `Z_{m_j}`
(Core `def:collection`). -/
noncomputable def Label.collectionVolume (ℓ : Label C n) (R : CollectionRadii) (j : ℕ) : ℕ :=
  if n < R.collectScale C j then 81 * C.pointCount j (ℓ.Z j)
  else C.L ^ (4 * R.depth C j) * C.pointCount (R.collectScale C j) (ℓ.Z (R.collectScale C j))

@[simp] theorem Label.collectionVolume_of_lt (ℓ : Label C n) (h : n < R.collectScale C j) :
    ℓ.collectionVolume R j = 81 * C.pointCount j (ℓ.Z j) :=
  ite_eq_left h

@[simp] theorem Label.collectionVolume_of_le (ℓ : Label C n) (h : R.collectScale C j ≤ n) :
    ℓ.collectionVolume R j =
      C.L ^ (4 * R.depth C j) * C.pointCount (R.collectScale C j) (ℓ.Z (R.collectScale C j)) :=
  ite_eq_right h.not_gt

end CoreLean.WilsonLoop
