module

public import CoreLean.WilsonLoop.Proof.HistoryWeight
public import CoreLean.WilsonLoop.Proof.ShiftedRegionHistory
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

* `Label.AgreeShifted.Z_succ_of_Z_one_eq_empty`: for labels which agree at the shared scales, run B
  without large fields at the extra step, `Z^B_{j+1} = φ⁻¹ Z^A_j` at every scale `j`.
* `Label.AgreeShifted.historyVolume_blockPreimage`, `Label.AgreeShifted.historyVolume_Z`: such
  labels give the preimage of a set the history volume of the set, and their regions of large
  fields the same history volume.
* `StoppingTerms.Matching.sum_historyVolume_apply`: **matched terms have the same history volume**,
  `P_B(M ℓ) = P_A(ℓ)`.  Their history factors agree (`StoppingTerms.Matching.historyWeight_apply`,
  `Proof/ComponentHistory.lean`).

## Implementation notes

`Label.AgreeShifted.toRegionHistory` compares the regions recorded by the labels.
The volume here uses those regions. A descent history can retain additional predecessors
through a relic of the second class (Supplement `S-def:matched-terms`(iii)).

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

/-! ### The history volumes read from two labels -/

namespace Label

variable {C C' : CubeSystem} {n : ℕ} {ℓA : Label C n} {ℓB : Label C' (n + 1)}

/-- With no large fields at the extra step, `Z^B_{j+1} = φ⁻¹ Z^A_j` at every scale `j`,
including scale zero (Supplement `S-lem:matched-terms`). -/
theorem AgreeShifted.Z_succ_of_Z_one_eq_empty (h : ℓA.AgreeShifted ℓB) (h₁ : ℓB.Z 1 = ∅)
    (j : ℕ) : ℓB.Z (j + 1) = blockPreimage C.L C'.size (ℓA.Z j) := by
  simpa only [toRegionHistory_Z] using (h.toRegionHistory h₁).Z_succ_all j

/-- **The history volume of a preimage under the blocking** ([WL] `sec:cauchy-proof`, with
Supplement `S-lem:matched-terms`): for labels which agree at the shared scales, run B without large
fields at the extra step, `P^B(φ⁻¹ X) = P^A(X)`. -/
theorem AgreeShifted.historyVolume_blockPreimage (h : ℓA.AgreeShifted ℓB) (hC : C.IsShift C')
    (h₁ : ℓB.Z 1 = ∅) (X : Finset (Site C.size)) :
    ℓB.historyVolume (blockPreimage C.L C'.size X) = ℓA.historyVolume X := by
  simpa only [historyVolume_toRegionHistory] using
    (h.toRegionHistory h₁).historyVolume_blockPreimage hC X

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

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
