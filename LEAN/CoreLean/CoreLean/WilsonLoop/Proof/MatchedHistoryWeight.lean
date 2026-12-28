module

public import CoreLean.WilsonLoop.Core.GridLift
public import CoreLean.WilsonLoop.Proof.HistoryWeight
public import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# Matched terms have the same history factor — [WL] `sec:cauchy-proof`

The proof of [WL] `thm:cauchy` (`sec:cauchy-proof`) bounds each young pair of the two runs with one
history volume `P = ∑_X P(X)` for the two terms: the labels of matched terms agree at the shared
scales (Supplement `S-lem:matched-terms`), and the extra step of run B is trivial on them
(`lem:matched-decomposition`).  This file proves it from the matching of the terms
(`StoppingTerms.Matching`): the regions of large fields of run B are the preimages under the
blocking of those of run A, and the blocking keeps the point counts of the shared scales.

## Main statements

* `CubeSystem.IsShift.pointCount_succ_blockPreimage`: the points of `T^{(j+1)}` of run B in the
  preimage of a set under the blocking are as many as the points of `T^{(j)}` of run A in the set.
* `Label.AgreeShifted.Z_succ_of_Z_one_eq_empty`: for labels which agree at the shared scales, run B
  without large fields at the extra step, `Z^B_{j+1} = φ⁻¹ Z^A_j` at every scale `j`.
* `Label.AgreeShifted.historyVolume_blockPreimage`, `Label.AgreeShifted.historyVolume_Z`: such
  labels give the preimage of a set the history volume of the set, and their regions of large
  fields the same history volume.
* `StoppingTerms.Matching.historyWeight_apply`: **matched terms have the same history factor**,
  `e^{b P_B(M ℓ)} = e^{b P_A(ℓ)}`.

## Implementation notes

* The point counts of the two runs agree because the cells of `T^{(j+1)}` of run B are the lifts by
  the blocking of the cells of `T^{(j)}` of run A (`CubeSystem.IsShift.isLift_cells`), the blocking
  sending the centre of the lift of a cell to its centre (`CubeGrid.IsLift.pointsIn_blockPreimage`,
  [WL] `lem:shared-parameters`(i)).

## References

* [WL] `eq:history-quantities`, `lem:shared-parameters`, `lem:matched-decomposition`,
  `sec:cauchy-proof`.
* Supplement `S-lem:matched-terms`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

/-! ### The point counts and the history volumes of two runs -/

namespace CubeSystem

variable {C C' : CubeSystem}

/-- **The point counts of two runs at the shared scales** ([WL] `lem:shared-parameters`(i), with
`eq:history-quantities`): the points of `T^{(j+1)}` of run B in the preimage `φ⁻¹ Y` of a set
under the blocking are as many as the points of `T^{(j)}` of run A in `Y`.  The cells of
`T^{(j+1)}` of run B are the lifts of the cells of `T^{(j)}` of run A, as many, and the blocking
sends the centre of the lift of a cell to the centre of the cell (`L^{j+1} u ↦ L^j u`;
`CubeGrid.IsLift.card_pointsIn_blockPreimage`); above the last scale both counts vanish. -/
theorem IsShift.pointCount_succ_blockPreimage (hC : C.IsShift C') (j : ℕ)
    (Y : Finset (Site C.size)) :
    C'.pointCount (j + 1) (blockPreimage C.L C'.size Y) = C.pointCount j Y := by
  by_cases hj : j ≤ C.k
  · have hj' : j + 1 ≤ C'.k := by rw [hC.k_eq]; omega
    rw [Scales.pointCount_of_le hj', Scales.pointCount_of_le hj]
    exact (hC.isLift_cells hj hj').card_pointsIn_blockPreimage Y
  · rw [Scales.pointCount, Scales.pointCount, dite_eq_right hj,
      dite_eq_right (by rw [hC.k_eq]; omega)]

end CubeSystem

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓA : Label C n} {ℓB : Label C' (n + 1)}

/-- **The regions of large fields of run B without large fields at the extra step**:
`Z^B_{j+1} = φ⁻¹ Z^A_j` at every scale `j`, the scale `0` included (`Z^A_0 = ∅`). -/
theorem AgreeShifted.Z_succ_of_Z_one_eq_empty (h : ℓA.AgreeShifted ℓB) (h₁ : ℓB.Z 1 = ∅)
    (j : ℕ) : ℓB.Z (j + 1) = blockPreimage C.L C'.size (ℓA.Z j) := by
  rcases j with _ | j
  · rw [zero_add, h₁, Z_zero, blockPreimage_empty]
  · exact h.Z_succ (Nat.le_add_left 1 j)

/-- **The history volume of a preimage under the blocking** ([WL] `sec:cauchy-proof`, with
Supplement `S-lem:matched-terms`): for labels which agree at the shared scales, run B without large
fields at the extra step, `P^B(φ⁻¹ X) = P^A(X)`. -/
theorem AgreeShifted.historyVolume_blockPreimage (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h₁ : ℓB.Z 1 = ∅) (X : Finset (Site C.size)) :
    ℓB.historyVolume (blockPreimage C.L C'.size X) = ℓA.historyVolume X := by
  unfold historyVolume
  rw [sum_range_succ', ℓB.Z_zero, empty_inter, Scales.pointCount_empty, mul_zero, add_zero]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [h.Z_succ_of_Z_one_eq_empty h₁, ← blockPreimage_inter, hC.pointCount_succ_blockPreimage,
    hC.L_eq]

/-- **The history volumes of the regions of large fields of two labels which agree at the shared
scales**, run B without large fields at the extra step, are equal. -/
theorem AgreeShifted.historyVolume_Z (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h₁ : ℓB.Z 1 = ∅) : ℓB.historyVolume (ℓB.Z (n + 1)) = ℓA.historyVolume (ℓA.Z n) := by
  rw [h.Z_succ_of_Z_one_eq_empty h₁, h.historyVolume_blockPreimage hC h₁]

end Label

/-! ### Matched terms -/

namespace StoppingTerms

namespace Matching

variable {W W' : ℂ} {L K' : ℕ} {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)}
  (M : A.Matching B)

/-- **The history volume of a matched term** ([WL] `sec:cauchy-proof`, with
`lem:matched-decomposition` and Supplement `S-lem:matched-terms`): `P_B(M ℓ) = P_A(ℓ)`, for the
cube system of run B a shift of that of run A. -/
theorem sum_historyVolume_apply (hC : A.cubeSystem.IsShift B.cubeSystem) (ℓ : A.expansion.Index) :
    ∑ X, B.historyVolume (M ℓ) X = ∑ X, A.historyVolume ℓ X := by
  rw [sum_historyVolume, sum_historyVolume,
    (M.label_agree ℓ).historyVolume_Z hC (M.Z_one_eq_empty ℓ)]

/-- **Matched terms have the same history factor** ([WL] `sec:cauchy-proof`, which uses one `P` for
the two terms of a young pair): `e^{b P_B(M ℓ)} = e^{b P_A(ℓ)}`, for the cube system of run B a
shift of that of run A. -/
theorem historyWeight_apply (hC : A.cubeSystem.IsShift B.cubeSystem) (b : ℝ)
    (ℓ : A.expansion.Index) : B.historyWeight b (M ℓ) = A.historyWeight b ℓ := by
  rw [historyWeight_eq_exp, historyWeight_eq_exp, M.sum_historyVolume_apply hC]

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
