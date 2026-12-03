/-
`lem:projection-difference`(iii) for `P_𝒟 = 𝒟P𝒟'` with the inner point at the output (BALABAN_CORE.tex: "suppose that `g`
is supported in `□_h` or that `x ∈ □_h` … we call this point the inner point"; the case `x ∈ □_h` is the one of the
transposed factor of the expansion of `G`): the outputs are restricted to the blocks of a set `Y_o` of inner points, at
the distance at least `D` from every site outside `□` (`hinner`), and the gain `e^{-(δ/2)D}` is taken on the part of the
chain between the output and the point outside `□`. The right factor is `G'𝒟'` (of the order `1`).

* `ptI_outF`, `Qsd_ptI_outF`, `EB_congr_detB`, `CB_congr_detB`;
* `P_BBr`: (i) with the right factor `G'𝒟'`;
* `T4ao_BB`, `T4bo_BB`: the fourth term with the gain at the output; `outPo_BB`: one point outside `□`, the output
  inner.
-/
import CoreLean.WalkProjIIIR

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}

open scoped Classical in
lemma ptI_outF {z : Site (SequenceAverages.N0 S)} (hz : z ∈ detB S.toDomSeq) :
    ptI S (outF hM hR (q := q)) z = 1 - inC hM hR (q := q) z := by
  unfold ptI
  rw [dif_pos hz]
  by_cases h0 : inC hM hR (q := q) z = 0
  · have hm : (⟨z, hz⟩ : Bp S) ∈ outF hM hR (q := q) := by
      unfold outF; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    rw [if_pos hm, h0]; ring
  · have hn : (⟨z, hz⟩ : Bp S) ∉ outF hM hR (q := q) := by
      unfold outF; rw [Finset.mem_filter]; exact fun h => h0 h.2
    rw [if_neg hn]
    unfold inC at h0 ⊢
    split_ifs at h0 ⊢ <;> simp_all

open scoped Classical in
lemma Qsd_ptI_outF [NeZero N] (U : Config N (SequenceAverages.N0 S)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    Qsd S U (hmul (ptI S (outF hM hR (q := q))) (hmul (fun z => 1 - inC hM hR (q := q) z) μ)) =
      Qsd S U (hmul (fun z => 1 - inC hM hR (q := q) z) μ) := by
  rw [hmul_hmul]
  refine Qsd_congr S U (fun z hz => ?_) μ
  rw [ptI_outF hM hR hz]
  unfold inC; split_ifs <;> norm_num

/-- `E` reads its argument at the points of `𝐁` only. -/
lemma EB_congr_detB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {ψ₁ ψ₂ : Site (SequenceAverages.N0 S) → ℝ}
    (h : ∀ z ∈ detB S.toDomSeq, ψ₁ z = ψ₂ z) (X : Site (SequenceAverages.N0 S) → Mat) :
    EB (S := S) hG (hmul ψ₁ X) = EB hG (hmul ψ₂ X) := by
  show extBL S (piFun hG _ (RpL S (hmul ψ₁ X))) = extBL S (piFun hG _ (RpL S (hmul ψ₂ X)))
  congr 2
  funext b
  show ((ψ₁ (ptOfBP S b) : ℝ) : ℂ) • X (ptOfBP S b) = ((ψ₂ (ptOfBP S b) : ℝ) : ℂ) • X (ptOfBP S b)
  rw [h _ (ptOfBP_spec S b).1]

/-- `C` reads its argument at the points of `𝐁` only. -/
lemma CB_congr_detB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {ψ₁ ψ₂ : Site (SequenceAverages.N0 S) → ℝ} (h : ∀ z ∈ detB S.toDomSeq, ψ₁ z = ψ₂ z)
    (X : Site (SequenceAverages.N0 S) → Mat) : CB hG U (hmul ψ₁ X) = CB hG U (hmul ψ₂ X) := by
  unfold CB; rw [EB_congr_detB hG h]

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **`lem:projection-difference`(i) with the right factor `G'𝒟'`**: `LQ'^*CQ'G'𝒟'` has the block bound
`(cL³(b_L·cL(4b_Cb_G)), p_L - 3, ρ/4)` as a map of sources. -/
theorem P_BBr [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Lf : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    (Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {bL bG bC ρ c : ℝ} {pL : ℤ}
    (hbL : 0 ≤ bL) (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hρ : 0 ≤ ρ)
    (hL : BB (aB S) (dB S) Lf (nrmB S) (nrmB S) Finset.univ Finset.univ bL pL ρ)
    (hGr : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => Lf (Qsd S U (CB hG U (Qd S U (GpS hG U (Dr f))))))
      (nrmB S) (nrmB S) Finset.univ Finset.univ
      (c * (S.L : ℝ) ^ 3 * (bL * (c * (S.L : ℝ) * (2 * bC * 2 * bG)))) (pL + (-4 + 1)) (ρ / 4) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have h1 := BB_diag_right (fun y => S.dF_self y.1) hnB hnD (by norm_num : (0 : ℝ) ≤ 2) hC
    (fun v y => Qd_le S U hWS v y) (fun y _ => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le)
  have h2 := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qsd_le S U hWS v y) h1 hnB
  have h3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnB
    (by positivity : (0 : ℝ) ≤ 2 * (bC * 2)) hbG hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)) h2 hGr
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at h3
  have hL' := BB_rate_mono hd hnB (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 ≤ ρ) hL
  have h4 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnB
    hbL (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) hL' h3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at h4
  refine BB_mono hnB (aB_pos S) (le_of_eq ?_) h4
  ring

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The first part of the fourth term, the output inner**: `1_{Y_o}𝒟G'Q'^*(1 - χ)CQ'G'𝒟'1_Y`; the gain is taken on
`1_{Y_o}𝒟G'Q'^*` from the points outside `□`. -/
theorem T4ao_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin Yout : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGr : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout) (Dl (GpS hG U (Qsd S U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CB hG U (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) Yout Yin
      (c * (S.L : ℝ) ^ 3 * (bD * 2 * Real.exp (-(ρ / 2 * D)) * (c * (S.L : ℝ) * (bC * (2 * bG)))))
      (pD + (-4 + 1)) (ρ / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  -- the right part `(1 - χ)CQ'G'𝒟'1_Y`
  have r0 : BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))) (nrmB S) (nrmD S)
      Finset.univ Yin (2 * bG) 1 ρ :=
    BB_diag_left (T₁ := ⇑(Qd S U)) (T₂ := fun f => GpS hG U (Dr (hmul (blkI S Yin) f)))
      (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) (BB_blk_in hbG hGr) hnD
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith) hsum4 hC r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num, pow_one] at r1
  have r2 := BB_hmul_out' S (φ := fun z => 1 - inC hM hR (q := q) z) (one_sub_inC_abs hM hR) r1
  -- the left part `1_{Y_o}𝒟G'Q'^*` on the data outside `□`, with the gain
  have l0 := L4_BB hG U hWS Dl hbD hDG
  have l1 := BB_ptI_in (Ys := outF hM hR (q := q)) (by positivity) l0
  have l2 := BB_blk_out (Xo := Yout) l1
  have hfar : ∀ y ∈ Yout, ∀ z ∈ outF hM hR (q := q), D ≤ dB S y z := fun y hy z hz =>
    hinner y hy z.1 (Finset.mem_filter.1 hz).2
  have l3 := BB_gain hnD hρ (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hfar l2
  have r3 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ bD * 2 * Real.exp (-(ρ / 2 * D))) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsum y) l3 r2
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 2 / 2 by ring, show ((-4 + 1 : ℤ).natAbs) = 3 by norm_num] at r3
  refine BB_congr (fun f => ?_) r3
  simp only [Function.comp_apply]
  rw [Qsd_ptI_outF hM hR U]

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The second part of the fourth term, the output inner**: `1_{Y_o}𝒟G'Q'^*χC(1 - χ)Q'G'𝒟'1_Y`; the gain is taken
on `1_{Y_o}𝒟G'Q'^*χC` from the points outside `□`. -/
theorem T4bo_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin Yout : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGr : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout) (Dl (GpS hG U (Qsd S U (hmul (inC hM hR (q := q)) (CB hG U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))))))))))
      (nrmB S) (nrmB S) Yout Yin
      (c * (S.L : ℝ) * (c * (S.L : ℝ) ^ 4 * (bD * 2 * bC) * Real.exp (-(ρ / 2 / 2 * D)) * (2 * bG)))
      (pD + -4 + 1) (ρ / 2 / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c := fun y =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)
  -- the left part `1_{Y_o}𝒟G'Q'^*χC` on the data outside `□`, with the gain
  have m0 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) hC
  have m0u := BB_out_univ hnD (fun y => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le) m0
  have l0 := L4_BB hG U hWS Dl hbD hDG
  have m1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnD hnD
    (by positivity : (0 : ℝ) ≤ bD * 2) hbC hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 : ℤ).natAbs) = 4 by norm_num, Nat.cast_ofNat]; linarith) hsum4 l0 m0u
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((-4 : ℤ).natAbs) = 4 by norm_num] at m1
  have m2 := BB_ptI_in (Ys := outF hM hR (q := q)) (by positivity) m1
  have m3 := BB_blk_out (Xo := Yout) m2
  have hfar : ∀ y ∈ Yout, ∀ z ∈ outF hM hR (q := q), D ≤ dB S y z := fun y hy z hz =>
    hinner y hy z.1 (Finset.mem_filter.1 hz).2
  have m4 := BB_gain hnD (by positivity : (0 : ℝ) ≤ ρ / 2)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hfar m3
  -- the right part `(1 - χ)Q'G'𝒟'1_Y`
  have r0 : BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (Dr (hmul (blkI S Yin) f)))) (nrmB S) (nrmD S)
      Finset.univ Yin (2 * bG) 1 ρ :=
    BB_diag_left (T₁ := ⇑(Qd S U)) (T₂ := fun f => GpS hG U (Dr (hmul (blkI S Yin) f)))
      (by norm_num : (0 : ℝ) ≤ 2) (fun v y => Qd_le S U hWS v y) (BB_blk_in hbG hGr) hnD
  have r1 := BB_hmul_out' S (φ := fun z => 1 - inC hM hR (q := q) z) (one_sub_inC_abs hM hR) r0
  have r1' := BB_rate_mono hd hnB (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) r1
  have r2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity) (by positivity : (0 : ℝ) ≤ 2 * bG) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((1 : ℤ).natAbs) = 1 by norm_num, Nat.cast_one]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsum y) m4 r1'
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((1 : ℤ).natAbs) = 1 by norm_num,
    pow_one] at r2
  refine BB_congr (fun f => ?_) r2
  simp only [Function.comp_apply]
  rw [hmul_hmul, CB_congr_detB hG U (ψ₂ := fun z => 1 - inC hM hR (q := q) z) (fun z hz => by
    show ptI S (outF hM hR (q := q)) z * (1 - inC hM hR (q := q) z) = 1 - inC hM hR (q := q) z
    rw [ptI_outF hM hR hz]; unfold inC; split_ifs <;> norm_num)]

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **One point outside `□`, the output inner**: `1_{Y_o}𝒟P𝒟'1_{𝐁∖□}`, by (i) and the gain from the distance `D`. -/
theorem outPo_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yout : Finset (Bp S)) (Dl Dr : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGr : BB (aB S) (dB S) (fun g => GpS hG U (Dr g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bG 1 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y ∈ Yout, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF y.1 z)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S Yout)
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
          (Dr (hmul (blkI S (outF hM hR (q := q))) f)))))
      (nrmB S) (nrmB S) Yout (outF hM hR (q := q))
      (c * (S.L : ℝ) ^ 3 * (bD * (c * (S.L : ℝ) * (2 * bC * 2 * bG))) * Real.exp (-(ρ / 4 / 2 * D)))
      (pD + (-4 + 1)) (ρ / 4 / 2) := by
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have h1 := P_BBr hG U hWS (fun g => Dl (GpS hG U g)) Dr hbD hbG hbC hρ hDG hGr hC hε hsum
  have h2 := BB_blk_in (Ys := outF hM hR (q := q)) (by positivity) h1
  have h3 := BB_blk_out (Xo := Yout) h2
  have hfar : ∀ y ∈ Yout, ∀ y' ∈ outF hM hR (q := q), D ≤ dB S y y' := fun y hy y' hy' =>
    hinner y hy y'.1 (Finset.mem_filter.1 hy').2
  have h4 := BB_gain hnB (by positivity : (0 : ℝ) ≤ ρ / 4)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hfar h3
  refine BB_congr (fun f => ?_) h4
  rw [Ps_eq_site hG U hA]

end WalkLocal
end CoreLean

end
