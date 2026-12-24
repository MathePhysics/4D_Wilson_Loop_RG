module

public import CoreLean.LocalUnitsNorms
public import CoreLean.WalkBlockData
public import CoreLean.WalkCubeOps
public import CoreLean.RetainedUnitLatticeReblock

@[expose] public section

/-! # `lem:local-units`(iii): the layers of the reblocked local sequence near a cube

BALABAN_CORE.tex, l. 2453–2457 ("The layers near a cube", "Agreement"): the layers of the local sequence have indices at
most `j + 1`, and within `3s_j` of the centre of `□` they are those of the given sequence (`sc_near_eq`); for the
sequence regarded with the block size `M_sf` (`cubeTR`) the same holds (`reblock_toDomSeq`). A point of `𝐁` of the
local sequence whose cube `{x | |x − y|_∞ < a_{j(y)}}` meets `{h_□ ≠ 0}` lies within `(5/3)s_j` of the centre, and its
cube within `(8/3)s_j` (`cube_meets_h_near`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The layers of the reblocked local sequence have indices at most `j + 1`.** -/
lemma cubeTR_sc_le {q : Cube S hM hR} (hq : (WalkBridge.toDomains S hM hR).InD q) {m : ℕ} (hm : m ≤ m')
    (x : Site (SequenceAverages.N0 S)) :
    (cubeTR hM hR hme heM (r := 0) hq hm).toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra h
  push_neg at h
  have h1 := ((cubeTR hM hR hme heM (r := 0) hq hm).toDomSeq.mem_iff x ((q.1 : ℕ) + 2)).2 (by omega)
  have h2 : (cubeTR hM hR hme heM (r := 0) hq hm).ef x ∈
      (cubeLoc hM hR hme heM (r := 0) hq).Ωl ((q.1 : ℕ) + 2) := h1
  have := layer_le hM hR hme heM (r := 0) hq h2
  omega

/-- **Within `3s_j` of the centre the layers of the reblocked local sequence are those of `S`.** -/
lemma cubeTR_sc_eq {q : Cube S hM hR} (hq : (WalkBridge.toDomains S hM hR).InD q) {m : ℕ} (hm : m ≤ m')
    {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    (cubeTR hM hR hme heM (r := 0) hq hm).toDomSeq.sc x = S.toDomSeq.sc x := by
  have h := congrArg (fun D : Blocks.DomSeq (SequenceAverages.N0 S) => D.sc x)
    (RetainedUnit.reblock_toDomSeq (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom m hm (retained_base_cells hm))
  exact h.trans (sc_near_eq hM hR hq hme heM hx)

/-- The fine distance of two sites is `dinf · η`. -/
lemma dist_ef_le_dinf (x z : Site (SequenceAverages.N0 S)) :
    dist (S.ef x) (S.ef z) = (Blocks.dinf x z : ℝ) * eta S.L S.k := by
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT x - emb S.L S.k S.mT z‖ = _
  rw [norm_emb_sub S.Lpos (N0_eq S)]

/-- **A block cube of the reblocked local sequence which meets `{h_□ ≠ 0}`** lies within `(8/3)s_j` of the centre, and
its point of `𝐁` within `(5/3)s_j`. -/
lemma cube_meets_h_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y z : Site (SequenceAverages.N0 S))
    (hz : Blocks.dinf z y < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y)
    (h0 : hWDir S hM hR hD q z ≠ 0) :
    dist (S.ef y) (cubeC hM hR (q := q)) < 5 / 3 * sM S q.1 ∧
      ∀ x, Blocks.dinf x y < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y →
        dist (S.ef x) (cubeC hM hR (q := q)) < 8 / 3 * sM S q.1 := by
  set T := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm
  have hs := sM_pos (S := S) q.1
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hsc := cubeTR_sc_le hme heM (inD_of_inDdir S hM hR hD hq) hm y
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hη := eta_pos (k := S.k) S.Lpos
  have hpow : (S.L : ℝ) ^ T.toDomSeq.sc y * eta S.L S.k ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) hη.le).trans (pow_succ_a0_le q.1 hM)
  have hrad (x : Site (SequenceAverages.N0 S)) (hx : Blocks.dinf x y < S.L ^ T.toDomSeq.sc y) :
      dist (S.ef x) (S.ef y) < sM S q.1 := by
    rw [dist_ef_le_dinf]
    have : (Blocks.dinf x y : ℝ) < (S.L : ℝ) ^ T.toDomSeq.sc y := by exact_mod_cast hx
    calc (Blocks.dinf x y : ℝ) * eta S.L S.k < (S.L : ℝ) ^ T.toDomSeq.sc y * eta S.L S.k :=
          mul_lt_mul_of_pos_right this hη
      _ ≤ _ := hpow
  have hy : dist (S.ef y) (cubeC hM hR (q := q)) < 5 / 3 * sM S q.1 := by
    have t := dist_triangle (S.ef y) (S.ef z) (cubeC hM hR (q := q))
    have := hrad z hz
    rw [dist_comm] at this
    linarith
  refine ⟨hy, fun x hx => ?_⟩
  have t := dist_triangle (S.ef x) (S.ef y) (cubeC hM hR (q := q))
  have := hrad x hx
  linarith

/-- `4(e^t − 1)e^t ≤ 16t` for `0 ≤ t ≤ 1/2` (`e^t − 1 ≤ 2t` and `e^t ≤ 2` there). -/
lemma four_exp_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    4 * (Real.exp t - 1) * Real.exp t ≤ 16 * t := by
  have hden : 0 < 1 - t := by linarith
  have hb := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : t < 1)
  have hsub : Real.exp t - 1 ≤ 2 * t := by
    have h2 : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ hden]
      nlinarith
    linarith
  have hexp : Real.exp t ≤ 2 := by
    have h2 : 1 / (1 - t) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    linarith
  have hpos : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp h0]
  nlinarith [Real.exp_pos t]

/-- `d ≤ a(d/a)^β` for `0 < d ≤ a` and `β ≤ 1`. -/
lemma le_mul_rpow_ratio {d a β : ℝ} (hd : 0 < d) (hda : d ≤ a) (hβ1 : β ≤ 1) :
    d ≤ a * (d / a) ^ β := by
  have ha : 0 < a := hd.trans_le hda
  have ht : 0 < d / a := div_pos hd ha
  have ht1 : d / a ≤ 1 := (div_le_one ha).2 hda
  have hpow : d / a ≤ (d / a) ^ β := by
    calc d / a = (d / a) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d / a) ^ β := Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ1
  calc d = a * (d / a) := by field_simp
    _ ≤ a * (d / a) ^ β := mul_le_mul_of_nonneg_left hpow ha.le

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The frame defect at a block cube which meets `{h_□ ≠ 0}`**: if `U = (e^{iB})^u`, `V = (e^{iB'})^u` on the bonds of
`□̃⁵` with `‖B‖, ‖B'‖ ≤ ε` there and `L^{j+1}ε ≤ 1/2`, then along a shortest path `γ` between two sites of the cube of
`y`, `‖Ad_{V(γ)}Z − Ad_{U(γ)}Z‖ ≤ (|x − x'|₁/a_y)^β·16a_yε·‖Z‖` (`a_y` in units `a₀`). -/
lemma cube_frame_defect {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hLT : 3 < S.L ^ S.mT) (U V : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (B B' : Form1 N (SequenceAverages.N0 S))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    (y z : Site (SequenceAverages.N0 S))
    (hz : Blocks.dinf z y < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y)
    (h0 : hWDir S hM hR hD q z ≠ 0) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : Blocks.dinf x y < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y)
    (hx' : Blocks.dinf x' y < S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y)
    (hne : x ≠ x')
    (hd : Blocks.d1 x x' ≤ S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y)
    (hp : Transports.IsShortest x x' γ) {β : ℝ} (hβ1 : β ≤ 1) (Z : Mat) :
    ‖Ad (V.hol γ) Z - Ad (U.hol γ) Z‖ ≤
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y) ^ β *
        (16 * (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y * ε) *
          ‖Z‖ := by
  have hjq := cubeTR_sc_le hme heM (inD_of_inDdir S hM hR hD hq) hm y
  have hjk := Blocks.DomSeq.sc_le (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq y
  have hnear := (cube_meets_h_near hme heM hD hq hm y z hz h0).2
  generalize hj : (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y = j
    at hjq hjk hnear hx hx' hz hd ⊢
  have hs := sM_pos (S := S) q.1
  have hLpos : 0 < S.L ^ j := pow_pos S.Lpos _
  -- the bonds of the path lie in `□̃⁵`
  have hn : 2 * (2 * (S.L ^ j - 1) + Blocks.d1 x x') < SequenceAverages.N0 S := by
    have h1 : S.L ^ j ≤ S.L ^ S.k := Nat.pow_le_pow_right S.Lpos hjk
    have h2 : 3 * S.L ^ S.k < S.L ^ S.mT * S.L ^ S.k := Nat.mul_lt_mul_of_pos_right hLT (pow_pos S.Lpos _)
    rw [← pow_add] at h2
    have h3 : 2 * (2 * (S.L ^ j - 1) + Blocks.d1 x x') < 2 * S.L ^ (S.mT + S.k) := by omega
    exact lt_of_lt_of_eq h3 (SequenceAverages.N0_eq S).symm
  have hball := Transports.shortest_in_cube hp (r := S.L ^ j - 1) (Nat.le_sub_one_of_lt hx)
    (Nat.le_sub_one_of_lt hx') hn
  have hmem (w : Site (SequenceAverages.N0 S)) (hw : Blocks.dinf w y ≤ S.L ^ j - 1) : w ∈ enl q 5 := by
    have := hnear w (lt_of_le_of_lt hw (Nat.sub_lt hLpos one_pos))
    show dist (S.ef w) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast
    linarith
  have hγQ : ∀ b ∈ γ, b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 := fun b hb =>
    ⟨hmem _ (hball b hb).1, hmem _ (hball b hb).2⟩
  have hfr := RetainedUnit.norm_Ad_hol_frame_sub U V u hu (enl q 5) B B' hε hB hB' hU hV γ x
    (CoreLean.SFBounds.chain_of_isPath γ x hp.1) hγQ Z
  rw [norm_sub_rev]
  have hlen : (γ.length : ℝ) = Blocks.d1 x x' := by exact_mod_cast hp.2.2
  rw [hlen] at hfr
  have hd1pos : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
  have hdR : (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hd
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ht : (Blocks.d1 x x' : ℝ) * ε ≤ 1 / 2 := by
    have : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ hL1 hjq
    calc (Blocks.d1 x x' : ℝ) * ε ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε :=
          mul_le_mul_of_nonneg_right (hdR.trans this) hε
      _ ≤ 1 / 2 := hsmall
  have he := four_exp_sub_le (mul_nonneg hd1pos.le hε) ht
  have hr := le_mul_rpow_ratio hd1pos hdR hβ1
  calc _ ≤ 4 * (Real.exp ((Blocks.d1 x x' : ℝ) * ε) - 1) * Real.exp ((Blocks.d1 x x' : ℝ) * ε) * ‖Z‖ := hfr
    _ ≤ 16 * ((Blocks.d1 x x' : ℝ) * ε) * ‖Z‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
    _ ≤ 16 * ((S.L : ℝ) ^ j * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β * ε) * ‖Z‖ := by
        gcongr
    _ = _ := by ring

end WalkFamilies
end CoreLean

end
