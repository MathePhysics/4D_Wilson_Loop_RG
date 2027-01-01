module

public import CoreLean.WilsonLoop.Core.GridLift
public import CoreLean.WilsonLoop.Proof.HistoryVolume

/-!
# Region histories at the shared scales of two runs

## Main definitions

`RegionHistory.AgreeShifted` compares the large-field regions at shared orders, with
an empty region at the extra step of run B.

## Main statements

* `RegionHistory.AgreeShifted.birthScale_blockPreimage` shifts the birth of a nonempty set
  by one order, including when the set misses every region in the run.
* `RegionHistory.AgreeShifted.historyVolume_blockPreimage` preserves volume under blocking.
* `Label.AgreeShifted.toRegionHistory` gives agreement for the regions recorded by two
  labels when run B has no large fields at the extra step.

## Implementation notes

The same comparison applies to the regions read from labels and to descent regions
constructed from marks. A second-class treatment can erase an earlier region from the
label while the descent history continues through the relic.

## References

* [WL] `lem:shared-parameters`(i), `eq:history-quantities`, `eq:young-old`, `sec:cauchy-proof`.
* Supplement `S-def:matched-terms`(iii), `S-lem:matched-terms`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {C C' : CubeSystem} {n : ℕ}

/-- The point count of `Y` at order `j` in run A equals that of its preimage at order
`j + 1` in run B ([WL] `lem:shared-parameters`(i), `eq:history-quantities`). Blocking sends
the centre of each lifted cell to the centre of the original cell. Above the last scale
both counts vanish. -/
theorem CubeSystem.IsShift.pointCount_succ_blockPreimage (hC : C.IsShift C') (j : ℕ)
    (Y : Finset (Site C.size)) :
    C'.pointCount (j + 1) (blockPreimage C.L C'.size Y) = C.pointCount j Y := by
  by_cases hj : j ≤ C.k
  · have hj' : j + 1 ≤ C'.k := by rw [hC.k_eq]; omega
    rw [Scales.pointCount_of_le hj', Scales.pointCount_of_le hj]
    exact (hC.isLift_cells hj hj').card_pointsIn_blockPreimage Y
  · rw [Scales.pointCount, Scales.pointCount, dite_eq_right hj,
      dite_eq_right (by rw [hC.k_eq]; omega)]

/-- The large-field histories agree at shared scales, with no large fields at run B's
extra step ([WL] `lem:matched-decomposition`, Supplement `S-def:matched-terms`(iii)). -/
structure RegionHistory.AgreeShifted (R : RegionHistory C n)
    (R' : RegionHistory C' (n + 1)) : Prop where
  Z_one : R'.Z 1 = ∅
  Z_succ : ∀ j, 1 ≤ j → j ≤ n → R'.Z (j + 1) = blockPreimage C.L C'.size (R.Z j)

namespace RegionHistory.AgreeShifted

variable {R : RegionHistory C n} {R' : RegionHistory C' (n + 1)}

/-- Agreement also covers scale zero and the full torus above the final order.
This includes the birth of a nonempty set missed throughout the run ([WL] `eq:young-old`). -/
theorem Z_succ_all (h : R.AgreeShifted R') (j : ℕ) :
    R'.Z (j + 1) = blockPreimage C.L C'.size (R.Z j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_add, h.Z_one, R.Z_zero, blockPreimage_empty]
  rcases le_or_gt j n with hjn | hjn
  · exact h.Z_succ j hj hjn
  rw [R'.Z_of_lt _ (Nat.succ_lt_succ hjn), R.Z_of_lt _ hjn]
  simpa using (blockPreimage_compl (n := C'.size) C.L (∅ : Finset (Site C.size))).symm

/-- Birth of a nonempty set occurs at the same shared scale, numbered one higher in run B
(Supplement `S-def:matched-terms`(iii), [WL] `eq:young-old`). -/
theorem birthScale_blockPreimage (h : R.AgreeShifted R') (hC : C.IsShift C')
    {X : Finset (Site C.size)} (hX : X.Nonempty) :
    R'.birthScale (blockPreimage C.L C'.size X) = R.birthScale X + 1 := by
  have hX' := (blockPreimage_nonempty hC.size_eq.symm C.odd_L).2 hX
  have hle (j : ℕ) : R'.birthScale (blockPreimage C.L C'.size X) ≤ j + 1 ↔
      R.birthScale X ≤ j := by
    rw [← nonempty_inter_Z_iff hX', ← nonempty_inter_Z_iff hX, h.Z_succ_all,
      ← blockPreimage_inter, blockPreimage_nonempty hC.size_eq.symm C.odd_L]
  refine le_antisymm ((hle _).2 le_rfl) ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 (one_le_birthScale (R := R') hX'))
  rw [hj]
  exact Nat.succ_le_succ ((hle j).1 hj.le)

/-- Blocking preserves the history volume of every set ([WL] `eq:history-quantities`).
For descent regions this includes the predecessors retained through relics. -/
theorem historyVolume_blockPreimage (h : R.AgreeShifted R') (hC : C.IsShift C')
    (X : Finset (Site C.size)) :
    R'.historyVolume (blockPreimage C.L C'.size X) = R.historyVolume X := by
  rw [R'.historyVolume_eq_sum_range_succ, historyVolume]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h.Z_succ_all, ← blockPreimage_inter, hC.pointCount_succ_blockPreimage, hC.L_eq]

end RegionHistory.AgreeShifted

variable {ℓA : Label C n} {ℓB : Label C' (n + 1)}

/-- Agreement of the labels at the shared scales and an empty extra-step region give
agreement of the regions recorded by the labels (Supplement `S-lem:matched-terms`). -/
theorem Label.AgreeShifted.toRegionHistory (h : ℓA.AgreeShifted ℓB) (h₁ : ℓB.Z 1 = ∅) :
    ℓA.toRegionHistory.AgreeShifted ℓB.toRegionHistory where
  Z_one := h₁
  Z_succ _ hj _ := h.Z_succ hj

end CoreLean.WilsonLoop
