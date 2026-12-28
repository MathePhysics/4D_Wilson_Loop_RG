module

public import CoreLean.GT1

@[expose] public section

/-! # `lem:g-walks`: the two parts of `T₅` as block bounds in the local sequence, all outputs

BALABAN_CORE.tex, proof of `lem:projection-difference`(iii), the fifth term, and of `lem:g-walks`, `𝒯⁵_□`: the products
`𝒟G'_□Q'^*_□(1 − χ)C_□Q'_□G'_□1_Y` and `𝒟G'_□Q'^*_□χC_□(1 − χ)Q'_□G'_□1_Y` are bounded in the local sequence with the
gain `e^{-(ρ/4)D}` where the chain leaves `□` (`hfar_local`). These are the bounds of `T5a_BB`, `T5b_BB` before the
passage to the given sequence: in the identity of `R_G` the output of `T₅` is not restricted to `□`, and it is read at
every site from the local block bound (`GT3`). Each bound is split in two (the inner chain with the gain, then the outer
factor `𝒟G'_□Q'^*_□`).
* `T5a_inner`, `T5a_local`, `T5b_inner`, `T5b_local`. -/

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
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
include hq in
/-- **The inner chain of the first part**: `(1 − χ)C_□Q'_□G'_□1_Y` in the local sequence, with the gain. -/
theorem T5a_inner {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (hY : NearPts hM hR (q := q) Yin)
    {bGT Kc θ ρ cT D : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB TT) (dB TT) (GpX hM hR hq hme heM Ωq hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          Ωq (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB TT) (dB TT)
      (fun f => hmul (fun z => 1 - inC hM hR (q := q) z) (CqX hM hR hq hme heM Ωq hG U (QdT hM hR hq hme heM U
          (GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f)))))
      (nrmB TT) (nrmD TT) (Finset.univ.filter fun y : Bp TT => 1 - inC (S := S) hM hR (q := q) y.1 ≠ 0)
      (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0)
      (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT)) * Real.exp (-(ρ / 2 / 2 * D))) (-4 + 2)
      (ρ / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmB TT v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have a0 := BB_blk_in_local hM hR hq hme heM hY hbGT hGT
  have a1 : BB (aB TT) (dB TT) (fun f => QdT hM hR hq hme heM U (GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f)))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGT) 2 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) hθ
    (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have a2 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) cq a1
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at a2
  have a3 := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a2
  exact BB_gain hnB (by positivity : (0 : ℝ) ≤ ρ / 2)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local hM hR hq hme heM hY hinner) a3

open scoped Classical in
include hq in
/-- **The outer factor `𝒟G'_□Q'^*_□`** composed with an inner chain in the local sequence. -/
theorem T5_outer {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {Inner : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat)}
    {Xo Xi : Finset (Bp TT)} {bI bDT ρ cT : ℝ} {pD : ℤ} (hbI : 0 ≤ bI) (hbDT : 0 ≤ bDT) (hρ : 0 ≤ ρ)
    (hDGT : BB (aB TT) (dB TT) (fun g => Dl (GpX hM hR hq hme heM Ωq hG U g)) (nrmB TT) (nrmB TT) Finset.univ
      Finset.univ bDT pD ρ)
    (hI : BB (aB TT) (dB TT) Inner (nrmB TT) (nrmD TT) Xo Xi bI (-4 + 2) (ρ / 2 / 2))
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB TT) (dB TT) (fun f => Dl (GpX hM hR hq hme heM Ωq hG U (QsdT hM hR hq hme heM U (Inner f))))
      (nrmB TT) (nrmB TT) Finset.univ Xi (cT * ((TT).L : ℝ) ^ 2 * (bDT * 2 * bI)) (pD + (-4 + 2))
      (ρ / 2 / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmB TT v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have l5 : BB (aB TT) (dB TT) (fun μ => Dl (GpX hM hR hq hme heM Ωq hG U (QsdT hM hR hq hme heM U μ))) (nrmD TT)
      (nrmB TT) Finset.univ Finset.univ (bDT * 2) pD ρ :=
    BB_diag_right (T₁ := fun g => Dl (GpX hM hR hq hme heM Ωq hG U g)) (T₂ := ⇑(QsdT hM hR hq hme heM U))
      (fun y => (TT).dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2) hDGT (fun v y => Qsd_le TT U hWST v y)
      (fun y _ => mul_nonneg hbDT (zpow_pos (aB_pos TT y) _).le)
  have l5' := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) l5
  have a5 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ bDT * 2) hbI (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsumT y) l5' hI
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at a5
  exact a5

open scoped Classical in
include hq in
/-- **The inner chain of the second part**: `χC_□(1 − χ)Q'_□G'_□1_Y` in the local sequence, with the gain. -/
theorem T5b_inner {Ωq : Set (Site (SequenceAverages.N0 S))} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (hY : NearPts hM hR (q := q) Yin)
    {bGT Kc θ ρ cT D : ℝ} (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hGT : BB (aB TT) (dB TT) (GpX hM hR hq hme heM Ωq hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          Ωq (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hεT : 32 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 16 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB TT) (dB TT)
      (fun f => hmul (inC hM hR (q := q)) (CqX hM hR hq hme heM Ωq hG U (hmul (fun z => 1 - inC hM hR (q := q) z)
          (QdT hM hR hq hme heM U (GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f))))))
      (nrmB TT) (nrmD TT) (Finset.univ.filter fun y : Bp TT => inC (S := S) hM hR (q := q) y.1 ≠ 0)
      (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0)
      (cT * ((TT).L : ℝ) ^ 2 * (Real.sqrt N * Kc * (2 * bGT * Real.exp (-(ρ / 2 * D))))) (-4 + 2) (ρ / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ (TT).L := by exact_mod_cast (TT).Lpos
  have hε0 : 0 ≤ Real.log (TT).L / (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmD TT v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 (TT)) → Mat) y, 0 ≤ nrmB TT v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp TT, 0 ≤ dB TT y z := fun y z => dB_nonneg _ y z
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (TT) 0⟩⟩ : Nonempty (Bp (TT)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have a0 := BB_blk_in_local hM hR hq hme heM hY hbGT hGT
  have a1 : BB (aB TT) (dB TT) (fun f => QdT hM hR hq hme heM U (GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f)))
      (nrmB TT) (nrmD TT) Finset.univ (Finset.univ.filter fun y' : Bp TT => blkI S Yin y'.1 ≠ 0) (2 * bGT) 2 ρ :=
    BB_diag_left (T₁ := ⇑(QdT hM hR hq hme heM U))
      (T₂ := fun f => GpX hM hR hq hme heM Ωq hG U (hmul (blkI S Yin) f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le TT U hWST v y) a0 hnD
  have a1' := BB_hmul_out' TT (φ := fun z => 1 - inC (S := S) hM hR (q := q) z) (one_sub_inC_abs (S := S) hM hR) a1
  have a1g := BB_gain hnB hρ (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (hfar_local hM hR hq hme heM hY hinner) a1'
  have cq := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 ≤ θ) (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  have a2 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnD (by positivity : (0 : ℝ) ≤ Real.sqrt N * Kc) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) cq a1g
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 2 / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at a2
  exact BB_hmul_out' TT (φ := inC (S := S) hM hR (q := q)) (inC_abs (S := S) hM hR) a2

end WalkLocal
end CoreLean

end
