module

public import CoreLean.RelativeAverageLevelsLocal
public import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# The centre of a block

The points of a block of the unit lattice are upstream's offsets `BlockPaths.Pts (L / 2)`
(`blockPts`), and its centre is upstream's `RelativeAverage.ctr (L / 2)`, the point with the
offset `0` (`offP_eq_zero_iff_eq_ctr`).  The points other than the centre (`blockPtsNonCentre`)
are all the points but one (`card_blockPtsNonCentre`).

This file sits downstream of `Core/UnitGaugeFixing.lean`, which upstream's modules import, so
that these lemmas do not rebuild them.

## Main statements

* `CoreLean.WilsonLoop.offP_eq_zero_iff_eq_ctr`: a point has the offset `0` iff it is the centre.
* `CoreLean.WilsonLoop.card_blockPtsNonCentre`: `|B^1(y) \ {y}| = |B^1(y)| - 1`.

## References

* Core `def:group-mean`, `eq:unit-gauge-fixing`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open RelativeAverage BlockPaths

/-- **A point of a block has the offset `0` iff it is the centre** `RelativeAverage.ctr h`. -/
theorem offP_eq_zero_iff_eq_ctr {h : ℕ} {x : Pts h} : offP h x = 0 ↔ x = ctr h := by
  simp only [funext_iff, offP, Pi.zero_apply, sub_eq_zero, ctr, Fin.ext_iff]
  exact forall_congr' fun _ ↦ by omega

/-- **The points of a block other than its centre** are all the points but the centre. -/
theorem blockPtsNonCentre_eq_erase (L : ℕ) :
    blockPtsNonCentre L = Finset.univ.erase (ctr (L / 2)) := by
  ext x
  simp [offP_eq_zero_iff_eq_ctr]

/-- **A block has one centre**: `|B^1(y) \ {y}| = |B^1(y)| - 1`. -/
theorem card_blockPtsNonCentre (L : ℕ) :
    (blockPtsNonCentre L).card = Fintype.card (blockPts L) - 1 := by
  rw [blockPtsNonCentre_eq_erase, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ]

end CoreLean.WilsonLoop
