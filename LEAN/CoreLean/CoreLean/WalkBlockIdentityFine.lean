/-
`eq:first-remainder-block` of BALABAN_CORE.tex on the fine model, assembled over all the indices of the partition of
unity: with the local operators of the cubes of `𝒟` (`XqD`, `YqD`, `CqD`) and `0` for the other indices (where
`h_q = 0`), for every operator `X` on the site functions, `XC₀E = E - R_CE` on the corner `E = 1_𝐁π`, given the
invertibility of the compressed local block kernels at `𝐔` (`hX_cube`, `hY_cube`, `chiq_hq`, `hpart_End`).

* `hq_zero`, `XqA`, `YqA`, `CqA`, `first_remainder_block_fine`.
-/
module

public import CoreLean.WalkBlockData

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse WalkIdentities

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- `h_q = 0` for the indices which are not cubes of `𝒟`. -/
lemma hq_zero {q : (WalkBridge.toScales S hM hR).Idx} (hq : ¬ (WalkBridge.toDomains S hM hR).InD q) :
    CoreLean.WalkLocal.hq (N := N) hM hR q = 0 := by
  refine LinearMap.ext fun f => funext fun x => ?_
  show ((hW S hM hR q x : ℝ) : ℂ) • f x = 0
  rw [hW_zero_of_not_InD hM hR hq x]; simp

open Classical in
/-- `X'_q` for all indices. -/
def XqA [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then XqD hM hR hq hme heM hG U else 0

open Classical in
/-- `Y_q` for all indices. -/
def YqA [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then YqD hM hR hq hme heM hG U else 0

open Classical in
/-- `C'_q` for all indices. -/
def CqA [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  if hq : (WalkBridge.toDomains S hM hR).InD q then CqD hM hR hq hme heM hG U else 0

/-- **`eq:first-remainder-block` on the fine model**: `XC₀E = E - R_CE`. -/
theorem first_remainder_block_fine [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) (X : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
      IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
        (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM))
          (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    X * G0 (fun q => CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U) * EB hG =
      EB hG - (-∑ q, RCterm' X (YqA hM hR hme heM hG U q) (XqA hM hR hme heM hG U q) (chiq hM hR q)
        (CoreLean.WalkLocal.hq hM hR q) (CqA hM hR hme heM hG U q)) * EB hG := by
  classical
  refine first_remainder_block_E X (EB hG) _ _ _ _ _ (fun q => ?_) (fun q => ?_) (fun q => chiq_hq hM hR q)
    (hpart_End hM hR)
  · by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [YqA, XqA, CqA, dif_pos hq]
      rw [hY_cube hM hR hq hme heM hG U]
    · simp only [hq_zero hM hR hq, mul_zero, zero_mul]
  · by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · simp only [XqA, CqA, dif_pos hq]
      exact hX_cube hM hR hq hme heM hG U (hKl q hq)
    · simp only [hq_zero hM hR hq, mul_zero, zero_mul]

end WalkLocal
end CoreLean

end
