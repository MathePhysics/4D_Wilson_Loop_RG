module

public import CoreLean.RetainedProjectionDifferenceMiddle

@[expose] public section

/-! The order-four block kernel on Lie-algebra-valued data. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds SequenceOperators BlockCalc RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "eps" => (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))

set_option maxHeartbeats 1500000 in
/-- Squaring the Green bound and using both averages gives the
order-four bound of the ambient or local kernel on Lie data. -/
theorem retained_projection_block_kernel
    (D : Set Fine) (U : Config N (SequenceAverages.N0 S))
    {B ρ cSum : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hc : 0 ≤ cSum)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hF : RetainedProjectionSourceBound G
      (Gp S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U 1 D) B ρ 2)
    (hε : 2 * eps ≤ ρ / 4)
    (hSum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ cSum) :
    BB (aB S) (dB S) (fun f : RetainedProjectionLieData S G => blockSiteOp hG S D U f.1)
      (retainedProjectionLieDataNorm S G) (nrmD S) Finset.univ Finset.univ
      (a^4 * (2^8 * cSum * (S.L : ℝ)^2 * B^2)) 4 (ρ / 2) := by
  classical
  let V := RetainedProjectionLieData S G
  let F : Op := Gp S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U 1 D
  let E : Op := blockSiteCorner hG S D
  let nB (f : V) := nrmB S f.1
  let nD (f : V) := retainedProjectionLieDataNorm S G f
  let P (f : V) : V := ⟨F f.1, retained_projection_green_lie hG S D U f.1⟩
  let hWS := fun y hy x hx => (hW y hy x hx).2
  let hWG := fun y hy x hx => (hW y hy x hx).1
  have hEn (f : V) (x : Fine) : E f.1 x ∈ G.lieC := by
    change blockSiteCorner hG S D f.1 x ∈ G.lieC
    rw [blockSiteCorner_apply]
    split_ifs
    · exact proj_mem hG _
    · exact (G.lieCSubmodule hG).zero_mem
  let Qt (f : V) : V := ⟨Qsd S U (E f.1), retained_projection_Qsd_lie hG U hWG (E f.1) (hEn f)⟩
  let Q (f : V) : Form := E (Qd S U f.1)
  have hQ (f : V) (y : Bp S) : nrmD S (Q f) y ≤ 2 * nB f y := by
    change ‖blockSiteCorner hG S D (Qd S U f.1) y.1‖ ≤ _
    rw [blockSiteCorner_apply]
    split_ifs
    · rw [piProj_self hG (retained_projection_Qd_lie hG U hWG f.1 f.2 y)]
      exact Qd_le S U hWS f.1 y
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) (nrmB_nonneg _ _)
  have hQt (f : V) (y : Bp S) : nB (Qt f) y ≤ 2 * nD f y := by
    refine (Qsd_le S U hWS (E f.1) y).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    change ‖blockSiteCorner hG S D f.1 y.1‖ ≤ ‖f.1 y.1‖
    rw [blockSiteCorner_apply]
    split_ifs
    · rw [piProj_self hG (f.2 _)]
    · rw [norm_zero]
      exact norm_nonneg _
  have hP : BB (aB S) (dB S) P nB nB Finset.univ Finset.univ (a^2 * B) 2 ρ := by
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => ?_⟩
    have hf := hF f.1 f.2 y
    change nB (P f) y ≤ _
    rw [mul_zpow, zpow_ofNat, zpow_ofNat] at hf
    exact hf.trans_eq (by simp only [nB, zpow_ofNat]; ring)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 := zero_le_one.trans hL
  have ha := SequenceAverages.a0_pos S
  have hnB (v : V) (y : Bp S) : 0 ≤ nB v y := nrmB_nonneg v.1 y
  have hnD (v : V) (y : Bp S) : 0 ≤ nD v y := nrmD_nonneg S v.1 y
  have hRate : (1 / 2 : ℝ) * ρ / 2 = ρ / 4 := by ring
  have hPP := BB_comp (aB_pos S) (dB_nonneg S) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL
    (div_nonneg (Real.log_nonneg hL) S.RMS_pos.le) (aB_up S) (aB_dn S) hnB hnB
    (by positivity : 0 ≤ a^2 * B) (by positivity : 0 ≤ a^2 * B) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hRate, show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat])
    (by rwa [hRate]) hP hP
  rw [show (2 : ℤ).natAbs = 2 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num,
    show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring] at hPP
  have hPPQt := BB_diag_right (fun y => S.dF_self y.1) hnD hnB (by norm_num : (0 : ℝ) ≤ 2)
    hPP hQt (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
  have hAll := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) hQ hPPQt (nrmD_nonneg S)
  have hCoeff : 2 * (cSum * (S.L : ℝ)^2 * (a^2 * B * (a^2 * B)) * 2) ≤
      a^4 * (2^8 * cSum * (S.L : ℝ)^2 * B^2) := by
    calc
      _ = 4 * (a^4 * cSum * (S.L : ℝ)^2 * B^2) := by ring
      _ ≤ 2^8 * (a^4 * cSum * (S.L : ℝ)^2 * B^2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have h := BB_mono hnD (aB_pos S) hCoeff hAll
  intro f y
  exact h f y

end

end CoreLean.WalkLocal
