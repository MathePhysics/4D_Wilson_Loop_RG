/-
The local half of `lem:projection-difference`(i) (BALABAN_CORE.tex: "The local projection
`P_□ = G'_□Q'^*_□C_□Q'_□G'_□` is treated in the same way in the local sequence, with the rate `δ`, which gives the bounds
of `P_{𝒟,□}`"): with `P_□ = G'_□Q'^*_□C_□Q'_□G'_□` on the site functions (`PsD_eq_site`), the averages of the local
sequence are pointwise factors with the constant `2`, `C_□` has the block bound `(√NK_c, -4, θ)` (`Cq_kernel_T`), and
`lem:composition` in the local sequence with `G'_□` on the right and a left factor `L` (`G'_□` or `𝒟G'_□`) gives the bound
of `LQ'^*_□C_□Q'_□G'_□`.

* `PT_BB`.
-/
module

public import CoreLean.WalkProjIII

@[expose] public section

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
set_option maxHeartbeats 1600000 in
include hq in
/-- **`lem:projection-difference`(i) in the local sequence**: `LQ'^*_□C_□Q'_□G'_□` has the block bound
`(c_□L²(b_L·c_□L²(2√NK_c·2b_{G_□})), p_L - 2, ρ/4)` as a map of sources of the local sequence. -/
theorem PT_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWST : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y, ∀ Z : Mat,
        ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧
          ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Lf : (Site (SequenceAverages.N0 S) → Mat) → (Site (SequenceAverages.N0 S) → Mat))
    {bL bGT Kc θ ρ cT : ℝ} {pL : ℤ} (hbL : 0 ≤ bL) (hbGT : 0 ≤ bGT) (hKc : 0 ≤ Kc) (hρ : 0 ≤ ρ) (hθ : ρ ≤ θ)
    (hL : BB (aB TT) (dB TT) Lf (nrmB TT) (nrmB TT) Finset.univ Finset.univ bL pL ρ)
    (hGT : BB (aB TT) (dB TT) (GpT hM hR hq hme heM hG U) (nrmB TT) (nrmB TT) Finset.univ Finset.univ bGT 2 ρ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hεT : 16 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ ρ)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(ρ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) :
    BB (aB TT) (dB TT)
      (fun f => Lf (QsdT hM hR hq hme heM U (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U
        (GpT hM hR hq hme heM hG U f)))))
      (nrmB TT) (nrmB TT) Finset.univ Finset.univ
      (cT * ((TT).L : ℝ) ^ 2 * (bL * (cT * ((TT).L : ℝ) ^ 2 * (2 * (Real.sqrt N * Kc) * 2 * bGT))))
      (pL + (-4 + 2)) (ρ / 4) := by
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
  have hC := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le) hθ
    (Cq_kernel_T hM hR hq hme heM hG U hKc hloc)
  -- `Q'^*_□C_□Q'_□`, with the pointwise factors
  have h1 : BB (aB TT) (dB TT) (fun f => CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U f)) (nrmB TT) (nrmD TT)
      Finset.univ Finset.univ (Real.sqrt N * Kc * 2) (-4) ρ :=
    BB_diag_right (T₁ := ⇑(CqD hM hR hq hme heM hG U)) (T₂ := ⇑(QdT hM hR hq hme heM U)) (fun y => (TT).dF_self y.1)
      hnB hnD (by norm_num : (0 : ℝ) ≤ 2) hC (fun v y => Qd_le TT U hWST v y)
      (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos TT y) _).le)
  have h2 : BB (aB TT) (dB TT)
      (fun f => QsdT hM hR hq hme heM U (CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U f))) (nrmB TT) (nrmB TT)
      Finset.univ Finset.univ (2 * (Real.sqrt N * Kc * 2)) (-4) ρ :=
    BB_diag_left (T₁ := ⇑(QsdT hM hR hq hme heM U))
      (T₂ := fun f => CqD hM hR hq hme heM hG U (QdT hM hR hq hme heM U f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qsd_le TT U hWST v y) h1 hnB
  -- with `G'_□` on the right
  have h3 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnB (by positivity : (0 : ℝ) ≤ 2 * (Real.sqrt N * Kc * 2)) hbGT hρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsumT y)) h2 hGT
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at h3
  -- with `L` on the left
  have hL' := BB_rate_mono hd hnB (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos TT y) _).le)
    (by linarith : ρ / 2 ≤ ρ) hL
  have h4 := BB_comp (aB_pos (TT)) hd (fun x y z => (TT).dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up (TT)) (aB_dn (TT))
    hnB hnB hbL (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2) / 2 = ρ / 8 by ring]; exact hsumT y) hL' h3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 4 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at h4
  refine BB_mono hnB (aB_pos TT) (le_of_eq ?_) h4
  ring

end WalkLocal
end CoreLean

end
