module

public import CoreLean.GT1
public import CoreLean.MW2e1

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the region of a layer bond near a cube

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10433): for a layer bond `c` with
`c₋ ∈ □̃⁴`, the support of `𝖢^{(2)}(·,·)(c)` lies in `□̃⁹`, so that the smallness of the quadruple on `□̃⁹` gives the second
bound of `eq:average-kernels` at `c` (`C2_small_le`). The region of the level `0` of the chart of `c` consists of the sites
`c₋ + x` with `|x|_∞ ≤ 2L^{j(c)}`, and `j(c) ≤ j(c₋) + 1 ≤ j(□) + 2`.
* `dinf_cast_le`, `layer_region_in9`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- The distance of a site from its shift by an integer vector is at most the sup norm of the vector. -/
lemma dinf_cast_le {n : ℕ} [NeZero n] (y : Site n) (v : Fin 4 → ℤ) (B : ℕ) (hv : ∀ σ, (v σ).natAbs ≤ B) :
    Blocks.dinf (y + fun σ => ((v σ : ℤ) : ZMod n)) y ≤ B := by
  unfold Blocks.dinf
  refine Finset.sup_le fun σ _ => ?_
  simp only [Pi.add_apply, add_sub_cancel_left]
  exact (Blocks.cd_intCast_le (v σ)).trans (hv σ)

/-- **The region of a layer bond near a cube**: if `c₋ ∈ □̃⁴`, the sites of the level-`0` region of the chart of `c`
lie in `□̃⁹`. -/
lemma layer_region_in9 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (c : SequenceIndex.LBond S)
    (hc : cm c ∈ enl q 4) (x : Fin 4 → ℤ) (hx : RelativeAverage.Rg (hS S) c.scale c.1.2.2 0 x) :
    img (hS S) (layerChartBase S c 0) 0 x ∈ enl q 9 := by
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  -- the site
  have himg : img (hS S) (layerChartBase S c 0) 0 x =
      BlockFormDirichlet.LayerBump.initialFine S c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)) := by
    rw [img_zero, show layerChartBase S c 0 = BlockFormDirichlet.LayerBump.initialFine S c from
      baseOf_zero S (BlockFormDirichlet.LayerBump.initialFine_inLat S c)]
  rw [himg]
  -- the scale of `c`
  have hc5 : dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hc
  push_cast at hc5
  have hsc : S.toDomSeq.sc (cm c) ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hcs := (layer_scale hRM c).2
  have hnq : c.scale ≤ (q.1 : ℕ) + 2 := by
    have : c.scale ≤ S.toDomSeq.sc (cm c) + 1 := hcs
    omega
  -- the offset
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
  have hdist : dist (S.ef (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)))) (S.ef (cm c)) ≤
      sM S q.1 := by
    rw [dist_ef_le_dinf]
    have he : eta S.L S.k = SequenceAverages.a0 S := rfl
    rw [he]
    have hd' : (Blocks.dinf (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) (cm c) : ℝ) ≤
        2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by
      have h1 : (Blocks.dinf (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) (cm c) : ℝ) ≤
          2 * (S.L : ℝ) ^ c.scale := by exact_mod_cast hd
      have h2 : (S.L : ℝ) ^ c.scale ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := pow_le_pow_right₀ (by linarith) hnq
      linarith
    have hP := pow_succ_a0_le3 S q.1 hM3
    have hpp : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := by positivity
    have hq2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 2) = (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * S.L := pow_succ _ _
    have h3 : 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * SequenceAverages.a0 S ≤ sM S q.1 := by
      rw [hq2]
      have : 2 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * S.L) * SequenceAverages.a0 S ≤
          (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (S.L : ℝ) ^ 2 := by
        have hX : 0 < (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S := by positivity
        have hL2 : 2 * (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by nlinarith
        calc 2 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * S.L) * SequenceAverages.a0 S
            = (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * SequenceAverages.a0 S * (2 * S.L) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hL2 hX.le
      linarith
    calc (Blocks.dinf (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S))) (cm c) : ℝ) *
          SequenceAverages.a0 S ≤ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) + 2) * SequenceAverages.a0 S :=
            mul_le_mul_of_nonneg_right hd' ha0.le
      _ ≤ sM S q.1 := h3
  show dist (S.ef (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)))) (cubeC hM hR (q := q)) ≤
    (((9 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  have := dist_triangle (S.ef (cm c + fun σ => ((x σ : ℤ) : ZMod (SequenceAverages.N0 S)))) (S.ef (cm c))
    (cubeC hM hR (q := q))
  linarith

end WalkFamilies
end CoreLean

end
