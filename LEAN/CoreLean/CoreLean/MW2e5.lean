module

public import CoreLean.MW2e3
public import CoreLean.MW2e4

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the scales and the exponentials of a term

BALABAN_CORE.tex, proof of `lem:minimiser-walks`(iv), *the bound of a term* (l. 10437–10447):
* `layer_scale_cube`: a layer bond `c` with `c₋ ∈ □̃^r`, `r ≤ 7`, has `j(c) ≤ j(□) + 1` (an end of `c` lies in
  `Ω_{j(c)}` and in `□̃^{r+1}`, whose points have scales at most `j(□) + 1`), so that `C2_small_le` applies at `c` with the
  smallness on `□̃⁹` in the unit `a_{j(□)}`;
* `vbs_inv_cube_le`: `a_{j(y'')}^{-3} ≤ L³a_{j(x)}^{-3}e^{3(log L/RM)d(x, y'')}` (`lem:distance`(ii));
* `scale_ratio_le`: `a_c a_{j(y')} a_{j(y)} ≤ L³a_{j(c₋)}³` when the four scales exceed `j(c₋)` by at most one;
* `exp_chain`: the exponentials, `e^{-δd_ω}e^{3(log L/RM)d} ≤ e^{-δd/4}e^{(2D₁+D₂)/4}e^{-δd_ω̂/4}` (the core writes
  `e^{18L²}` for the middle factor, with its bound of the weighted distances of the three nearby points).
* `layer_scale_cube`, `vbs_inv_cube_le`, `scale_ratio_le`, `exp_chain`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

omit [NeZero N] in
/-- **The scale of a layer bond with `c₋` near a cube**: `j(c) ≤ j(□) + 1` if `c₋ ∈ □̃^r`, `r ≤ 7`. -/
lemma layer_scale_cube {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (hM3 : 3 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (c : SequenceIndex.LBond S) {r : ℕ}
    (hr : r ≤ 7) (hc : cm c ∈ enl q r) : c.scale ≤ (q.1 : ℕ) + 1 := by
  have hs := sM_pos (S := S) q.1
  have hn2 := (layer_scale_near hD hRM hq c (by omega) hc).2
  -- a site of `Ω_{j(c)}` among the ends of `c` with its scale
  have hend : ∃ p : Site (SequenceAverages.N0 S), p ∈ enl q (r + 1) ∧ c.scale ≤ S.toDomSeq.sc p := by
    rcases c.property.2.2.1 with h | h
    · refine ⟨cm c, ?_, ?_⟩
      · have : dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hc
        show dist (S.ef (cm c)) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1
        push_cast; nlinarith
      · have hm : cm c ∈ (S.toDomSeq).Ω c.scale := by
          rw [S.mem_toDomSeq_Ω]
          show S.ef (BlockFormDirichlet.LayerBump.initialFine S c) ∈ S.Ω c.1.1
          rw [BlockFormDirichlet.LayerBump.ef_initialFine]
          exact h
        exact ((S.toDomSeq).mem_iff _ _).1 hm
    · refine ⟨ynext S c.scale (cm c) c.1.2.2, ?_, ?_⟩
      · apply enl_succ_of_dinf hM3 hc
        have h1 := dinf_ynext_le S c.scale (cm c) c.1.2.2
        have h2 : (S.L : ℝ) ^ c.scale ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) :=
          pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hn2
        have h1' : (Blocks.dinf (ynext S c.scale (cm c) c.1.2.2) (cm c) : ℝ) ≤ (S.L : ℝ) ^ c.scale := by
          exact_mod_cast h1
        have h3 : (0 : ℝ) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 2) := by positivity
        linarith
      · have hm : ynext S c.scale (cm c) c.1.2.2 ∈ (S.toDomSeq).Ω c.scale := by
          rw [S.mem_toDomSeq_Ω, ef_ynext]
          show S.ef (BlockFormDirichlet.LayerBump.initialFine S c) + S.shj c.1.1 c.1.2.2 ∈ S.Ω c.1.1
          rw [BlockFormDirichlet.LayerBump.ef_initialFine]
          have hst : S.shj c.1.1 c.1.2.2 = SequenceIndex.step S c.1.1 c.1.2.2 := by
            funext ν
            simp only [shj, SequenceIndex.step, Pi.single_apply]
          rw [hst]
          exact h
        exact ((S.toDomSeq).mem_iff _ _).1 hm
  obtain ⟨p, hp, hcp⟩ := hend
  have hp' : dist (S.ef p) (cubeC hM hR (q := q)) ≤ (((r + 1 : ℕ) : ℝ) + 1) * sM S q.1 := hp
  push_cast at hp'
  have hr' : (r : ℝ) ≤ 7 := by exact_mod_cast hr
  have hsc : S.toDomSeq.sc p ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by nlinarith)
  omega

omit [NeZero N] in
/-- **`a_{j(y'')}^{-3} ≤ L³a_{j(x)}^{-3}e^{3(log L/RM)d(x, y'')}`.** -/
lemma vbs_inv_cube_le (x x' : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x' ^ (-3 : ℤ) ≤ (S.L : ℝ) ^ 3 * vectorBlockSpacing S x ^ (-3 : ℤ) *
      Real.exp (3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF x x') := by
  have h := (pow_sc_le_dF S x x').2
  have ha0 := SequenceAverages.a0_pos S
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set k := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have h0 : 0 ≤ ((S.L : ℝ) ^ (S.toDomSeq).sc x')⁻¹ := by positivity
  have h3 := pow_le_pow_left₀ h0 h 3
  have e1 : ∀ z, vectorBlockSpacing S z ^ (-3 : ℤ) = (SequenceAverages.a0 S ^ 3)⁻¹ *
      (((S.L : ℝ) ^ (S.toDomSeq).sc z)⁻¹) ^ 3 := fun z => by
    rw [zpow_neg, zpow_ofNat]
    unfold vectorBlockSpacing
    rw [mul_pow, mul_inv, inv_pow]
  rw [e1, e1]
  have hexp : Real.exp (3 * k * S.dF x x') = Real.exp (k * S.dF x x') ^ 3 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [hexp]
  have hpos : 0 ≤ (SequenceAverages.a0 S ^ 3)⁻¹ := by positivity
  calc (SequenceAverages.a0 S ^ 3)⁻¹ * (((S.L : ℝ) ^ (S.toDomSeq).sc x')⁻¹) ^ 3
      ≤ (SequenceAverages.a0 S ^ 3)⁻¹ *
          ((S.L : ℝ) * ((S.L : ℝ) ^ (S.toDomSeq).sc x)⁻¹ * Real.exp (k * S.dF x x')) ^ 3 :=
        mul_le_mul_of_nonneg_left h3 hpos
    _ = _ := by ring

omit [NeZero N] in
/-- **The spacings near `c₋`**: `a_c a_{j(y')} a_{j(y)} ≤ L³a_{j(c₋)}³` if `j(c), j(y'), j(y) ≤ j(c₋) + 1`. -/
lemma scale_ratio_le (c : SequenceIndex.LBond S) (y y' : Site (SequenceAverages.N0 S))
    (hc : c.scale ≤ S.toDomSeq.sc (cm c) + 1) (hy : S.toDomSeq.sc y ≤ S.toDomSeq.sc (cm c) + 1)
    (hy' : S.toDomSeq.sc y' ≤ S.toDomSeq.sc (cm c) + 1) :
    c.ac * vectorBlockSpacing S y' * vectorBlockSpacing S y ≤
      (S.L : ℝ) ^ 3 * vectorBlockSpacing S (cm c) ^ 3 := by
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set s := S.toDomSeq.sc (cm c)
  have hac : c.ac = SequenceAverages.a0 S * (S.L : ℝ) ^ c.scale := by
    show sp S.L S.k c.1.1 = _
    unfold sp
    rw [mul_comm]; rfl
  rw [hac]
  unfold vectorBlockSpacing
  have h1 : (S.L : ℝ) ^ c.scale ≤ (S.L : ℝ) ^ (s + 1) := pow_le_pow_right₀ hL1 hc
  have h2 : (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (S.L : ℝ) ^ (s + 1) := pow_le_pow_right₀ hL1 hy'
  have h3 : (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ (S.L : ℝ) ^ (s + 1) := pow_le_pow_right₀ hL1 hy
  have e : (S.L : ℝ) ^ 3 * (SequenceAverages.a0 S * (S.L : ℝ) ^ s) ^ 3 =
      SequenceAverages.a0 S ^ 3 * ((S.L : ℝ) ^ (s + 1) * (S.L : ℝ) ^ (s + 1) * (S.L : ℝ) ^ (s + 1)) := by ring
  rw [e]
  have hp1 : (0 : ℝ) ≤ (S.L : ℝ) ^ c.scale := by positivity
  have hp2 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := by positivity
  have hp3 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y := by positivity
  calc SequenceAverages.a0 S * (S.L : ℝ) ^ c.scale * (SequenceAverages.a0 S * (S.L : ℝ) ^ (S.toDomSeq).sc y') *
        (SequenceAverages.a0 S * (S.L : ℝ) ^ (S.toDomSeq).sc y)
      = SequenceAverages.a0 S ^ 3 * ((S.L : ℝ) ^ c.scale * (S.L : ℝ) ^ (S.toDomSeq).sc y' *
          (S.L : ℝ) ^ (S.toDomSeq).sc y) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul h1 h2 hp2 (by positivity)) h3 hp3 (by positivity)

/-- **The exponentials of a term**: with `D ≥ d ≥ 0`, `D̂ ≤ 2D₁ + 2D + D₂`, `3k ≤ δ/4`, `0 < δ ≤ 1`,
`e^{-δD}e^{3kd} ≤ e^{-δd/4}e^{(2D₁ + D₂)/4}e^{-δD̂/4}`. -/
lemma exp_chain {δ k d D Dh D1 D2 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hk : 3 * k ≤ δ / 4) (hd : 0 ≤ d)
    (hD : d ≤ D) (hDh : Dh ≤ 2 * D1 + 2 * D + D2) (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) :
    Real.exp (-(δ * D)) * Real.exp (3 * k * d) ≤
      Real.exp (-(1 / 4 * δ * d)) * Real.exp ((2 * D1 + D2) / 4) * Real.exp (-(δ / 4 * Dh)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : 3 * k * d ≤ δ / 4 * d := mul_le_mul_of_nonneg_right hk hd
  have h2 : δ / 4 * Dh ≤ δ / 4 * (2 * D1 + 2 * D + D2) := mul_le_mul_of_nonneg_left hDh (by positivity)
  have h3 : δ * (2 * D1 + D2) ≤ 2 * D1 + D2 := by nlinarith
  nlinarith

end WalkFamilies
end CoreLean

end
