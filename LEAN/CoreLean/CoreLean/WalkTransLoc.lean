/-
The transports of the blocks of the local sequence of a cube of the walks (BALABAN_CORE.tex, the proof of
`lem:domain-difference`: "the transports of Lemma `lem:block-average-transports` for the block concerned"): at a point
`y` of the determining set of the local sequence, `W^□(y, x) = W_j(y, x)` with the local scale `j = j^□(y)`, the
transports of the levels of the given sequence (they depend on the sequence only through the scale), and `y ∈ Ω_j` of
the given sequence (`Ωl_subset`). So bounds of the transports `W_j` at the points of `Ω_j` (`Wlev_bounds_wide`) bound
the local transports.

* `WfT_eq_Wlev`, `WfT_bounds_of`.
-/
module

public import CoreLean.WalkTransportsC
public import CoreLean.WalkZBound

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds WalkBridge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **The local transports are the transports of the levels at the local scale.** -/
lemma WfT_eq_Wlev (U : Config N (SequenceAverages.N0 S)) {y : Site (SequenceAverages.N0 S)}
    (hlat : Blocks.InLat S.L ((cubeT hM hR hq hme heM).toDomSeq.sc y) y) (x : Site (SequenceAverages.N0 S)) :
    Wf (cubeT hM hR hq hme heM) U y x = Wlev S U ((cubeT hM hR hq hme heM).toDomSeq.sc y) y hlat x := by
  unfold Wf
  exact dif_pos hlat

include hq in
/-- **The bounds of the local transports** from those of the transports of the levels at the points of `Ω_j`. -/
theorem WfT_bounds_of (U : Config N (SequenceAverages.N0 S))
    (hWl : ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : Blocks.InLat S.L j y), j ≤ S.k →
      y ∈ (S.toDomSeq).Ω j → ∀ (x : Site (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  intro y hy x _ Z
  obtain ⟨hlat, hjk, -⟩ := detB_facts (cubeT hM hR hq hme heM) hy
  have hlat' : Blocks.InLat S.L ((cubeT hM hR hq hme heM).toDomSeq.sc y) y := hlat
  have hmem : y ∈ (cubeT hM hR hq hme heM).toDomSeq.Ω ((cubeT hM hR hq hme heM).toDomSeq.sc y) :=
    (cubeT hM hR hq hme heM).toDomSeq.mem_sc y
  have hΩ : y ∈ (S.toDomSeq).Ω ((cubeT hM hR hq hme heM).toDomSeq.sc y) :=
    Ωl_subset hM hR hme heM hq (r := 0) (by norm_num) _ hmem
  rw [WfT_eq_Wlev hM hR hq hme heM U hlat' x]
  exact hWl _ y hlat' hjk hΩ x Z

end WalkLocal
end CoreLean

end
