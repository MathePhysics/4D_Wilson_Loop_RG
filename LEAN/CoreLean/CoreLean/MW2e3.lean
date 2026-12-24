module

public import CoreLean.MW2e2

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the geometry near the first cube of a term

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10433–10445): the bonds `c` with
`c₋ ∈ □̃_0^r`, the sites of their supports, and the blocks of these sites lie within `2L^{j(□₀)+2}` of each other, so
in `□̃_0^{r+1}`, `□̃_0^{r+2}`; their scales differ by at most one where their weighted distance is below `RM`.
* `enl_succ_of_dinf`, `layer_scale_near`, `layer_region_dinf`, `sc_le_succ_of_dF`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

omit [NeZero N] in
/-- **A site within `2L^{j(□)+2}` of a point of `□̃^r` lies in `□̃^{r+1}`** (`2L^{j+2}a₀ ≤ s_j`). -/
lemma enl_succ_of_dinf (hM3 : 3 ≤ S.mM) {q : Cube S hM hR} {r : ℕ} {p z : Site (SequenceAverages.N0 S)}
    (hz : z ∈ enl q r) (hd : (Blocks.dinf p z : ℝ) ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2)) : p ∈ enl q (r + 1) := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hz' : dist (S.ef z) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hz
  have hP := pow_succ_a0_le3 S q.1 hM3
  have hpp : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by positivity
  have hq2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 2) = (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * S.L := pow_succ _ _
  have h3 : 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hq2]
    have hX : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S := by positivity
    have hL2 : 2 * (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
    calc 2 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * S.L) * SequenceAverages.a0 S
        = (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (2 * S.L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hX.le
      _ ≤ sM S q.1 := hP
  have hdist : dist (S.ef p) (S.ef z) ≤ sM S q.1 := by
    rw [dist_ef_le_dinf]
    have he : eta S.L S.k = SequenceAverages.a0 S := rfl
    rw [he]
    exact (mul_le_mul_of_nonneg_right hd ha0.le).trans h3
  show dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  have := dist_triangle (S.ef p) (S.ef z) (cubeC hM hR (q := q))
  linarith

omit [NeZero N] in
/-- **The scale of a layer bond near a cube**: if `c₋ ∈ □̃^r`, `r ≤ 8`, then `j(c₋) ≤ j(□) + 1` and
`j(c) ≤ j(□) + 2`. -/
lemma layer_scale_near {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (c : SequenceIndex.LBond S) {r : ℕ}
    (hr : r ≤ 8) (hc : cm c ∈ enl q r) :
    S.toDomSeq.sc (cm c) ≤ (q.1 : ℕ) + 1 ∧ c.scale ≤ (q.1 : ℕ) + 2 := by
  have hs := sM_pos (S := S) q.1
  have hc' : dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hc
  have hr' : (r : ℝ) ≤ 8 := by exact_mod_cast hr
  have hsc : S.toDomSeq.sc (cm c) ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by nlinarith)
  have hcs := (layer_scale hRM c).2
  refine ⟨hsc, ?_⟩
  have : c.scale ≤ S.toDomSeq.sc (cm c) + 1 := hcs
  omega

omit [NeZero N] in
/-- **The sites of the region of a layer bond** lie within `2L^{j(c)}` of `c₋`. -/
lemma layer_region_dinf (c : SequenceIndex.LBond S) (x : Fin 4 → ℤ)
    (hx : RelativeAverage.Rg (hS S) c.scale c.1.2.2 0 x) :
    (Blocks.dinf (img (hS S) (layerChartBase S c 0) 0 x) (cm c) : ℝ) ≤ 2 * (S.L : ℝ) ^ c.scale := by
  have himg : img (hS S) (layerChartBase S c 0) 0 x =
      BlockFormDirichlet.LayerBump.initialFine S c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    rw [img_zero, show layerChartBase S c 0 = BlockFormDirichlet.LayerBump.initialFine S c from
      baseOf_zero S (BlockFormDirichlet.LayerBump.initialFine_inLat S c)]
  rw [himg]
  have hLn : ∀ σ, (x σ).natAbs ≤ 2 * S.L ^ c.scale := by
    intro σ
    obtain ⟨h1, h2⟩ := hx σ
    have hH := RegularAverages.two_Hw (hS S) c.scale 0
    rw [Lz_hS S] at hH h2
    simp only [pow_zero] at hH
    have hp : (0 : ℤ) ≤ (S.L : ℤ) ^ c.scale := by positivity
    have hite : (if σ = c.1.2.2 ∨ σ = c.1.2.2 then (S.L : ℤ) ^ c.scale else 0) ≤ (S.L : ℤ) ^ c.scale := by
      split_ifs <;> omega
    have : |x σ| ≤ 2 * (S.L : ℤ) ^ c.scale := by
      rw [abs_le]; constructor <;> nlinarith
    have h' : ((x σ).natAbs : ℤ) ≤ ((2 * S.L ^ c.scale : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact this
    exact_mod_cast h'
  have hd := dinf_cast_le (cm c) x _ hLn
  exact_mod_cast hd

omit [NeZero N] in
/-- **Points at a weighted distance below `RM` have scales differing by at most one** (`lem:distance`(ii)). -/
lemma sc_le_succ_of_dF {x x' : Site (SequenceAverages.N0 S)}
    (hd : S.dF x x' < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) : S.toDomSeq.sc x' ≤ S.toDomSeq.sc x + 1 := by
  have h := S.sc_sub_le_dF x x'
  have hRM : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := lt_of_le_of_lt (S.dF_nonneg x x') hd
  have h1 : S.dF x x' / ((S.R * S.L ^ S.mM : ℕ) : ℝ) < 1 := (div_lt_one hRM).2 hd
  have h2 : ((S.toDomSeq).sc x' : ℝ) - (S.toDomSeq).sc x < 2 := by
    have := (abs_le.1 h).1
    have := (abs_le.1 h).2
    linarith [abs_sub_comm ((S.toDomSeq.sc x : ℝ)) (S.toDomSeq.sc x'), neg_abs_le
      (((S.toDomSeq).sc x' : ℝ) - (S.toDomSeq).sc x), le_abs_self (((S.toDomSeq).sc x' : ℝ) - (S.toDomSeq).sc x)]
  have h3 : ((S.toDomSeq).sc x' : ℤ) < (S.toDomSeq).sc x + 2 := by
    have : (((S.toDomSeq).sc x' : ℤ) : ℝ) < (((S.toDomSeq).sc x + 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

end WalkFamilies
end CoreLean

end
