module

public import CoreLean.SupW2
public import CoreLean.MW2e3
public import CoreLean.MW2e4

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the blocks of the support of a bond near the first cube

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10437–10445): the sites of the support of
a layer bond `c` lie in its box `Xc`, whose points are at a weighted distance `≤ 16L` from each other (`Xc_dF`); the block
point of a site of the block of `y` is `y`, at the weighted distance `≤ 2`; and the block points of the support of a bond
with `c₋ ∈ □̃⁰` lie in `□̃²`.
* `supp_mem_Xc`, `dF_block_le`, `bcB_supp_enl`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- The sites of the support of a layer bond lie in its box. -/
lemma supp_mem_Xc (c : SequenceIndex.LBond S) {b : Site (SequenceAverages.N0 S) × Fin 4}
    (hb : b ∈ WalkLocal.layerAverageSupport S c) : b.1 ∈ SFBounds.Xc S c.scale (cm c) c.1.2.2 := by
  have := hb
  simp only [WalkLocal.layerAverageSupport, SFBounds.Bq, Finset.mem_filter] at this
  exact this.2.1

/-- A site of the block of `y` is at the weighted distance at most `2` from `y`. -/
lemma dF_block_le (y : Bp S) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ blockOf y) : S.dF y.1 x ≤ 2 := by
  have hbc : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  rw [← hbc, S.dF_comm]
  exact SFBounds.dF_bc_le S x

/-- **The block points of the support of a bond with `c₋ ∈ □̃⁰`** lie in `□̃²`, if `j(c) ≤ j(□) + 1`. -/
lemma bcB_supp_enl {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (c : SequenceIndex.LBond S)
    (hc : cm c ∈ enl q 0) (hsc : c.scale ≤ (q.1 : ℕ) + 1) {b : Site (SequenceAverages.N0 S) × Fin 4}
    (hb : b ∈ WalkLocal.layerAverageSupport S c) : (bcB S b.1).1 ∈ enl q 2 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := sM_pos (S := S) q.1
  have hpp : (0 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by positivity
  -- the site of the support
  have hb1 : b.1 ∈ enl q 1 := by
    apply enl_succ_of_dinf hM3 hc
    have h1 : (Blocks.dinf b.1 (cm c) : ℝ) ≤ 2 * (S.L : ℝ) ^ c.scale := by exact_mod_cast support_dinf c hb
    have h2 : (S.L : ℝ) ^ c.scale ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := pow_le_pow_right₀ hL1 (by omega)
    linarith
  -- its scale
  have hsb : S.toDomSeq.sc b.1 ≤ (q.1 : ℕ) + 1 := by
    have : dist (S.ef b.1) (cubeC hM hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM S q.1 := hb1
    push_cast at this
    exact sc_le_of_near10 hD hq (by linarith)
  -- the block point
  apply enl_succ_of_dinf hM3 hb1
  have h1 : Blocks.dinf b.1 (bc S.toDomSeq b.1) < S.L ^ S.toDomSeq.sc b.1 := dinf_bc_lt b.1
  have h1' : (Blocks.dinf (bc S.toDomSeq b.1) b.1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc b.1 := by
    rw [Blocks.dinf_comm]; exact_mod_cast h1.le
  have h2 : (S.L : ℝ) ^ S.toDomSeq.sc b.1 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := pow_le_pow_right₀ hL1 (by omega)
  show (Blocks.dinf (bc S.toDomSeq b.1) b.1 : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2)
  linarith

end WalkFamilies
end CoreLean

end
