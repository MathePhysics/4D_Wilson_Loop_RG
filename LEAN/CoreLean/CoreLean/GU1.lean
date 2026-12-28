module

public import CoreLean.GS3
public import CoreLean.GWB3c

@[expose] public section

/-! # `lem:g-walks`: supports of `𝒢_□J` near `□` and the local bound of `G'_□` from bounds of block pieces

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒵^u_□ = Z_□G'_□𝒢_□`. The values of
`𝒢_□J = D^*h_□G_□h_□J` vanish at the sites farther than `⅔M_wa_j + a₀` from the centre of `□` (`gwG_zero_far`), so the
blocks on which `𝒢_□J` does not vanish have their centres within `2M_wa_j` of it (`gwG_piece_near`: a site lies within
`L^{j(x)}a₀ ≤ M_wa_j` of the centre of its block, `dist_bc_lt`). A source `J` supported in one block reaches `𝒢_□` only
if that block meets the support of `h_□` (`gwG_piece_zero`), and its centre then lies within `2M_wa_j` of the centre of
`□` (`src_piece_near`). The local bound of an operator `P` on sources in one block gives a bound of `Pw` from bounds of
the block pieces of `w` (`P_piece_sum`, the second half of `Gq_single`).
* `dist_bc_lt`, `gwG_zero_far`, `gwG_piece_near`, `gwG_piece_zero`, `src_piece_near`, `P_piece_sum`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

open BlockFormDirichlet.LayerBump in
omit [NeZero N] in
/-- **A site lies within `L^{j(x)}a₀` of the centre of its block.** -/
lemma dist_bc_lt (S : SeqDom) (z : Site (SequenceAverages.N0 S)) :
    dist (S.ef (bc S.toDomSeq z)) (S.ef z) < (S.L : ℝ) ^ S.toDomSeq.sc z * SequenceAverages.a0 S := by
  have hzb := SFBounds.mem_blk_bc S z
  have hscy' : S.toDomSeq.sc (bc S.toDomSeq z) = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) hzb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  rw [← hscy', dist_eq_norm]
  show ‖emb S.L S.k S.mT (bc S.toDomSeq z) - emb S.L S.k S.mT z‖ < _
  rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
  exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)

/-- **`𝒢_□J` vanishes at the sites farther than `⅔M_wa_j + a₀` from the centre of `□`.** -/
lemma gwG_zero_far {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) {x : Fine}
    (hx : 2 / 3 * sM S q.1 + SequenceAverages.a0 S ≤ dist (S.ef x) (cubeC hM hR (q := q))) :
    gwG hG hM hR hme heM hD U q J x = 0 := by
  classical
  have hzero : ∀ z : Fine, dist (S.ef z) (S.ef x) ≤ SequenceAverages.a0 S → hWDir S hM hR hD q z = 0 := by
    intro z hz
    by_contra h0
    have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
    have := dist_triangle (S.ef x) (S.ef z) (cubeC hM hR (q := q))
    rw [dist_comm] at hz
    linarith
  have ha0 := SequenceAverages.a0_pos S
  set X := vectorCubeGreen hM hR hme heM hD hG U q (HL (hWDir S hM hR hD q) J) with hX
  set w := HL (hWDir S hM hR hD q) X with hw
  have hwz : ∀ μ (z : Fine), hWDir S hM hR hD q z = 0 → w μ z = 0 := by
    intro μ z hz
    show hmul (hWDir S hM hR hD q) (X μ) z = 0
    simp [hmul, hz]
  change Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U w x = 0
  unfold Ds1
  refine Finset.sum_eq_zero fun μ _ => ?_
  have h1 : w μ x = 0 := hwz μ x (hzero x (by simp [ha0.le]))
  have h2 : w μ (x - unit _ μ) = 0 := by
    refine hwz μ _ (hzero _ ?_)
    have := dist_ef_add_unit (S := S) (x - unit _ μ) μ
    rwa [sub_add_cancel, dist_comm] at this
  simp [Dbw, h1, h2, Ad]

/-- **The blocks on which `𝒢_□J` does not vanish have their centres within `2M_wa_j` of the centre of `□`.** -/
lemma gwG_piece_near {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (J : Form1 N (SequenceAverages.N0 S)) (y₂ : Bp S)
    (h : blockPiece (gwG hG hM hR hme heM hD U q J) y₂ ≠ 0) :
    dist (S.ef y₂.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
  obtain ⟨x, hx⟩ : ∃ x, blockPiece (gwG hG hM hR hme heM hD U q J) y₂ x ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h (funext hc)
  have hxB : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1 := by
    by_contra hn
    exact hx (blockPiece_of_not_mem _ y₂ hn)
  have hgx : gwG hG hM hR hme heM hD U q J x ≠ 0 := by
    simpa [blockPiece, if_pos hxB] using hx
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hxc : dist (S.ef x) (cubeC hM hR (q := q)) < 2 / 3 * sM S q.1 + SequenceAverages.a0 S := by
    by_contra hc
    push_neg at hc
    exact hgx (gwG_zero_far hme heM hD hG U q J hc)
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hb : bc S.toDomSeq x = y₂.1 := bc_of_mem_blk S.toDomSeq y₂.2 hxB
  have hd := dist_bc_lt S x
  rw [hb] at hd
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc x * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscx) (SequenceAverages.a0_pos S).le).trans
      (pow_succ_a0_le q.1 hM)
  have := dist_triangle (S.ef y₂.1) (S.ef x) (cubeC hM hR (q := q))
  linarith

/-- **A source supported in a block which does not meet the support of `h_□` does not reach `𝒢_□`.** -/
lemma gwG_piece_zero {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (J : Form1 N (SequenceAverages.N0 S)) (y' : Bp S)
    (hJ : ∀ μ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1 → J μ x = 0)
    (h0 : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1, hWDir S hM hR hD q x = 0) :
    gwG hG hM hR hme heM hD U q J = 0 := by
  have hH : HL (hWDir S hM hR hD q) J = HL (hWDir S hM hR hD q) 0 := by
    funext μ x
    rw [HL_apply, HL_apply]
    unfold hmul
    by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1
    · simp [h0 x hx]
    · simp [hJ μ x hx]
  rw [gwG_HL hme heM hD hG U q hH, map_zero]

/-- **A block meeting the support of `h_□`** has its centre within `2M_wa_j` of the centre of `□`, in `□̃⁴`, and at the
scales `j - 1 ≤ j(y') ≤ j + 1`. -/
lemma src_piece_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (y' : Bp S) {x : Fine}
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y'.1) y'.1) (h0 : hWDir S hM hR hD q x ≠ 0) :
    dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 ∧ y'.1 ∈ enl q 4 ∧
      S.toDomSeq.sc y'.1 ≤ (q.1 : ℕ) + 1 ∧ (q.1 : ℕ) ≤ S.toDomSeq.sc y'.1 + 1 := by
  have hs := sM_pos (S := S) q.1
  have hxc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hb : bc S.toDomSeq x = y'.1 := bc_of_mem_blk S.toDomSeq y'.2 hx
  have hsc : S.toDomSeq.sc y'.1 = S.toDomSeq.sc x := by
    rw [← hb]; exact (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S x) (SFBounds.mem_blk_bc S x)).symm
  have hd := dist_bc_lt S x
  rw [hb] at hd
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc x * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscx) (SequenceAverages.a0_pos S).le).trans
      (pow_succ_a0_le q.1 hM)
  have := dist_triangle (S.ef y'.1) (S.ef x) (cubeC hM hR (q := q))
  have hyc : dist (S.ef y'.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by linarith
  refine ⟨hyc, ?_, by rw [hsc]; exact hscx,
    sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)⟩
  have h4 := bc_mem_enl4 hD hq h0
  rwa [hb] at h4

open scoped Classical in
omit hD [NeZero N] in
/-- **The local bound of `Pw` from bounds of the block pieces of `w`**: if the pieces on which `w` does not vanish lie
near `□` and `‖w‖_{∞,Δ(y₂)} ≤ K₀e^{-θd(y₂, y')}`, then `‖Pw(z')‖ ≤ C_lK₀e^θc·wt(z')e^{-(θ/2)d(β(z'), y')}`. -/
lemma P_piece_sum (P : Op) (β : Fine → Fine) (wt : Fine → ℝ) (hwt : ∀ z, 0 ≤ wt z) (NearP : Fine → Prop)
    {θ ρ Cl c K₀ : ℝ} (hθ : 0 ≤ θ) (hθρ : θ ≤ ρ) (hCl : 0 ≤ Cl) (hK₀ : 0 ≤ K₀) (w : Fine → Mat) (y' : Fine)
    (hnear : ∀ y₂ : Bp S, blockPiece w y₂ ≠ 0 → NearP y₂.1)
    (hpb : ∀ (y₂ : Bp S) x, ‖blockPiece w y₂ x‖ ≤ K₀ * Real.exp (-(θ * S.dF y₂.1 y')))
    (hloc : ∀ (g : Fine → Mat) (y₂ : Bp S), NearP y₂.1 → ∀ gs : ℝ, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc y₂.1) y₂.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ z', ‖P g z'‖ ≤ Cl * wt z' * Real.exp (-(ρ * S.dF (β z') y₂.1)) * gs)
    (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(θ / 2 * dB S y z)) ≤ c) (z' : Fine) :
    ‖P w z'‖ ≤ (Cl * K₀ * Real.exp θ * c) * wt z' * Real.exp (-(θ / 2 * S.dF (β z') y')) := by
  set K := Cl * wt z' * K₀ with hK
  have hK0 : 0 ≤ K := by have := hwt z'; positivity
  have hterm : ∀ y₂ : Bp S, ‖P (blockPiece w y₂) z'‖ ≤
      K * (Real.exp (-(θ * S.dF (β z') y₂.1)) * Real.exp (-(θ * S.dF y₂.1 y'))) := by
    intro y₂
    by_cases h0 : blockPiece w y₂ = 0
    · rw [h0, map_zero, Pi.zero_apply, norm_zero]
      positivity
    · have hl := hloc (blockPiece w y₂) y₂ (hnear y₂ h0) (K₀ * Real.exp (-(θ * S.dF y₂.1 y'))) (by positivity)
        (fun x hx => blockPiece_of_not_mem _ y₂ hx) (hpb y₂) z'
      refine hl.trans ?_
      have hE : Real.exp (-(ρ * S.dF (β z') y₂.1)) ≤ Real.exp (-(θ * S.dF (β z') y₂.1)) :=
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hθρ ENNReal.toReal_nonneg))
      have hw0 := hwt z'
      calc Cl * wt z' * Real.exp (-(ρ * S.dF (β z') y₂.1)) * (K₀ * Real.exp (-(θ * S.dF y₂.1 y')))
          ≤ Cl * wt z' * Real.exp (-(θ * S.dF (β z') y₂.1)) * (K₀ * Real.exp (-(θ * S.dF y₂.1 y'))) := by
            gcongr
        _ = K * (Real.exp (-(θ * S.dF (β z') y₂.1)) * Real.exp (-(θ * S.dF y₂.1 y'))) := by
            simp only [K]; ring
  have hsplit : P w z' = ∑ y₂ : Bp S, P (blockPiece w y₂) z' := by
    conv_lhs => rw [← sum_blockPiece w]
    rw [map_sum, Finset.sum_apply]
  rw [hsplit]
  have hsite := sum_exp_site (by linarith : (0 : ℝ) ≤ θ / 2) hdS hsum (β z')
  calc ‖∑ y₂ : Bp S, P (blockPiece w y₂) z'‖
      ≤ ∑ y₂ : Bp S, ‖P (blockPiece w y₂) z'‖ := norm_sum_le _ _
    _ ≤ ∑ y₂ : Bp S, K * (Real.exp (-(θ / 2 * S.dF (β z') y')) * Real.exp (-(θ / 2 * S.dF (β z') y₂.1))) :=
        Finset.sum_le_sum fun y₂ _ => (hterm y₂).trans
          (mul_le_mul_of_nonneg_left (exp_tri_half hθ (β z') y₂.1 y') hK0)
    _ = K * Real.exp (-(θ / 2 * S.dF (β z') y')) *
          ∑ y₂ : Bp S, Real.exp (-(θ / 2 * S.dF (β z') y₂.1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ K * Real.exp (-(θ / 2 * S.dF (β z') y')) * (Real.exp (2 * (θ / 2)) * c) :=
        mul_le_mul_of_nonneg_left hsite (by positivity)
    _ = _ := by
        rw [show 2 * (θ / 2) = θ by ring]
        simp only [K]; ring

end WalkFamilies
end CoreLean

end
