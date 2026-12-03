/-
The fourth term of `lem:projection-difference`(iii) and the case of one point outside `□` (BALABAN_CORE.tex: "In each
of the four products of the second line a point of the chain of the proof of `lem:composition` lies outside `□`, at a
distance of at least `M/(4L³)` from the inner point …"; "(iii), one of the points outside `□`. … By (i), the value of
`P_𝒟g` at `x` is at most `B_Pa_{j(y)}^pe^{-δd(y, y')/64}‖g‖_∞`, and `e^{-δd(y, y')/128} ≤ e^{δ/64}e^{-2^{-9}δM/L³}`"):
on the fine model, with the inputs restricted to the blocks of a set `Y` of inner points, at the distance at least `D`
from every site outside `□` (`hinner`, `lem:cube-distance`(ii) with `D = M/(4L³)`), the gain `e^{-(δ/2)D}` is taken
where the chain leaves `□` (`BB_gain`).

* `one_sub_hmulL`; `T4a_BB`: `1_□𝒟G'Q'^*(1 - χ)CQ'G'1_Y`; `T4b_BB`: `1_□𝒟G'Q'^*χC(1 - χ)Q'G'1_Y`;
* `outP_BB`: `1_{𝐁∖□}𝒟P1_Y`.
-/
import CoreLean.WalkProjIIIT123

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `(1 - ψ)X` is the multiplication by `1 - ψ`. -/
lemma one_sub_hmulL {n : ℕ} (ψ : Site n → ℝ) (X : Site n → Mat) :
    (((1 : Module.End ℂ (Site n → Mat)) - hmulL ψ : Module.End ℂ (Site n → Mat)) X) = hmul (fun z => 1 - ψ z) X := by
  funext z
  show X z - ((ψ z : ℝ) : ℂ) • X z = ((1 - ψ z : ℝ) : ℂ) • X z
  push_cast; rw [sub_smul, one_smul]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}

lemma one_sub_inC_ne {x : Site (SequenceAverages.N0 S)} (h : 1 - inC hM hR (q := q) x ≠ 0) :
    inC hM hR (q := q) x = 0 := by
  unfold inC at h ⊢; split_ifs at h ⊢ <;> simp_all

lemma one_sub_inC_abs (x : Site (SequenceAverages.N0 S)) : |1 - inC hM hR (q := q) x| ≤ 1 := by
  unfold inC; split_ifs <;> norm_num

open scoped Classical in
/-- **`Q'G'1_Y`** from `Y`. -/
theorem R0'_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) {bG ρ : ℝ} (hbG : 0 ≤ bG)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ) :
    BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (hmul (blkI S Yin) f))) (nrmB S) (nrmD S) Finset.univ Yin
      (2 * bG) 2 ρ := by
  have h1 : BB (aB S) (dB S) (fun f => GpS hG U (hmul (blkI S Yin) f)) (nrmB S) (nrmB S) Finset.univ Yin bG 2 ρ :=
    BB_blk_in hbG hGp
  have h2 : BB (aB S) (dB S) (fun f => Qd S U (GpS hG U (hmul (blkI S Yin) f))) (nrmB S) (nrmD S) Finset.univ Yin
      (2 * bG) 2 ρ :=
    BB_diag_left (T₁ := ⇑(Qd S U)) (T₂ := fun f => GpS hG U (hmul (blkI S Yin) f)) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v y => Qd_le S U hWS v y) h1 (fun v y => nrmD_nonneg _ v y)
  exact h2

open scoped Classical in
/-- **`𝒟G'Q'^*`** as a map from data to sources. -/
theorem L4_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {bD ρ : ℝ} {pD : ℤ} (hbD : 0 ≤ bD)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ) :
    BB (aB S) (dB S) (fun μ => Dl (GpS hG U (Qsd S U μ))) (nrmD S) (nrmB S) Finset.univ Finset.univ (bD * 2) pD ρ :=
  BB_diag_right (T₁ := fun g => Dl (GpS hG U g)) (T₂ := ⇑(Qsd S U)) (fun y => S.dF_self y.1)
    (fun v y => nrmD_nonneg _ v y) (fun v y => nrmB_nonneg v y) (by norm_num : (0 : ℝ) ≤ 2) hDG (fun v y => Qsd_le S U hWS v y)
    (fun y _ => mul_nonneg hbD (zpow_pos (aB_pos S y) _).le)

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The first part of the fourth term** `1_□𝒟G'Q'^*(1 - χ)CQ'G'1_Y`: the outputs of `(1 - χ)CQ'G'1_Y` lie outside
`□`, at the distance at least `D` from `Y`. -/
theorem T4a_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpS hG U (Qsd S U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (CB hG U (Qd S U (GpS hG U (hmul (blkI S Yin) f)))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (bD * 2 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG)) * Real.exp (-(ρ / 2 / 2 * D)))))
      (pD + (-4 + 2)) (ρ / 2 / 2 / 2) := by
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
  have r0 := R0'_BB hG U hWS Yin hbG hGp
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) hρ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith) hsum4 hC r0
  rw [show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at r1
  have r2 := BB_hmul_out' S (φ := fun z => 1 - inC hM hR (q := q) z) (one_sub_inC_abs hM hR) r1
  have hfar : ∀ y ∈ Finset.univ.filter (fun y : Bp S => 1 - inC hM hR (q := q) y.1 ≠ 0), ∀ y' ∈ Yin,
      D ≤ dB S y y' := fun y hy y' hy' =>
    hinner y' hy' y.1 (one_sub_inC_ne hM hR (Finset.mem_filter.1 hy).2)
  have r3 := BB_gain hnB (by positivity : (0 : ℝ) ≤ ρ / 2)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hfar r2
  have l4 := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) (L4_BB hG U hWS Dl hbD hDG)
  have r4 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ bD * 2) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsum y) l4 r3
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at r4
  exact BB_blk_out (Xo := inF hM hR (q := q)) r4

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The second part of the fourth term** `1_□𝒟G'Q'^*χC(1 - χ)Q'G'1_Y`: the outputs of `(1 - χ)Q'G'1_Y` lie outside
`□`, at the distance at least `D` from `Y`. -/
theorem T4b_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hε : 32 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (inF hM hR (q := q))) (Dl (GpS hG U (Qsd S U (hmul (inC hM hR (q := q)) (CB hG U
        (hmul (fun z => 1 - inC hM hR (q := q) z) (Qd S U (GpS hG U (hmul (blkI S Yin) f))))))))))
      (nrmB S) (nrmB S) (inF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (bD * 2 * (c * (S.L : ℝ) ^ 2 * (bC * (2 * bG * Real.exp (-(ρ / 2 * D)))))))
      (pD + (-4 + 2)) (ρ / 2 / 2 / 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have r0 := BB_hmul_out' S (φ := fun z => 1 - inC hM hR (q := q) z) (one_sub_inC_abs hM hR)
    (R0'_BB hG U hWS Yin hbG hGp)
  have hfar : ∀ y ∈ Finset.univ.filter (fun y : Bp S => 1 - inC hM hR (q := q) y.1 ≠ 0), ∀ y' ∈ Yin,
      D ≤ dB S y y' := fun y hy y' hy' =>
    hinner y' hy' y.1 (one_sub_inC_ne hM hR (Finset.mem_filter.1 hy).2)
  have r0g := BB_gain hnB hρ (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) hfar r0
  have hC2 := BB_rate_mono hd hnD (fun y _ => mul_nonneg hbC (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 ≤ ρ) hC
  have r1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    hbC (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by nlinarith [hd y z])).trans (hsum y)) hC2 r0g
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2) = ρ / 2 / 2 by ring, show ((2 : ℤ).natAbs) = 2 by norm_num] at r1
  have r2 := BB_hmul_out' S (φ := inC hM hR (q := q)) (inC_abs hM hR) r1
  have r2u := BB_out_univ hnB (fun y => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le) r2
  have l4 := BB_rate_mono hd hnD (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 2 / 2 ≤ ρ) (L4_BB hG U hWS Dl hbD hDG)
  have r4 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnB hnD
    (by positivity : (0 : ℝ) ≤ bD * 2) (by positivity) (by positivity : (0 : ℝ) ≤ ρ / 2 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num, Nat.cast_ofNat]; linarith)
    (fun y => by rw [show (1 : ℝ) / 2 * (ρ / 2 / 2) / 2 = ρ / 16 by ring]; exact hsum y) l4 r2u
  rw [show (1 - 1 / 2 : ℝ) * (ρ / 2 / 2) = ρ / 2 / 2 / 2 by ring, show ((-4 + 2 : ℤ).natAbs) = 2 by norm_num] at r4
  exact BB_blk_out (Xo := inF hM hR (q := q)) r4

open scoped Classical in
/-- The points of `𝐁` outside `□`. -/
def outF : Finset (Bp S) := Finset.univ.filter fun y => inC hM hR (q := q) y.1 = 0

open scoped Classical in
set_option maxHeartbeats 3200000 in
/-- **The case of one point outside `□`**: `1_{𝐁∖□}𝒟P1_Y`, by (i) and the gain from the distance `D` between `Y` and
the sites outside `□`. -/
theorem outP_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yin : Finset (Bp S)) (Dl : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    {bG bC bD ρ c D : ℝ} {pD : ℤ} (hbG : 0 ≤ bG) (hbC : 0 ≤ bC) (hbD : 0 ≤ bD) (hρ : 0 ≤ ρ)
    (hGp : BB (aB S) (dB S) (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ) (nrmB S) (nrmB S)
      Finset.univ Finset.univ bG 2 ρ)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hDG : BB (aB S) (dB S) (fun g => Dl (GpS hG U g)) (nrmB S) (nrmB S) Finset.univ Finset.univ bD pD ρ)
    (hinner : ∀ y' ∈ Yin, ∀ z : Site (SequenceAverages.N0 S), inC hM hR (q := q) z = 0 → D ≤ S.dF z y'.1)
    (hε : 16 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ c) :
    BB (aB S) (dB S)
      (fun f => hmul (blkI S (outF hM hR (q := q)))
        (Dl (Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ (hmul (blkI S Yin) f))))
      (nrmB S) (nrmB S) (outF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (bD * (c * (S.L : ℝ) ^ 2 * (2 * bC * 2 * bG))) * Real.exp (-(ρ / 4 / 2 * D)))
      (pD + (-4 + 2)) (ρ / 4 / 2) := by
  have hnB : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmB S v y := fun v y => nrmB_nonneg v y
  have hc : 0 ≤ c := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum ⟨y0, hy0⟩)
  have h1 := P_BB hG U hWS (fun g => Dl (GpS hG U g)) hbD hbG hbC hρ hDG hGp hC hε hsum
  have h2 := BB_blk_in (Ys := Yin) (by positivity) h1
  have hfar : ∀ y ∈ (Finset.univ : Finset (Bp S)), ∀ y' ∈ Yin, y ∈ outF hM hR (q := q) → D ≤ dB S y y' :=
    fun y _ y' hy' hy => hinner y' hy' y.1 (Finset.mem_filter.1 hy).2
  have h3 : BB (aB S) (dB S)
      (fun f => hmul (blkI S (outF hM hR (q := q))) (Dl (GpS hG U (Qsd S U (CB hG U (Qd S U
        (GpS hG U (hmul (blkI S Yin) f))))))))
      (nrmB S) (nrmB S) (outF hM hR (q := q)) Yin
      (c * (S.L : ℝ) ^ 2 * (bD * (c * (S.L : ℝ) ^ 2 * (2 * bC * 2 * bG)))) (pD + (-4 + 2)) (ρ / 4) :=
    BB_blk_out h2
  have h4 := BB_gain hnB (by positivity : (0 : ℝ) ≤ ρ / 4)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
    (fun y hy y' hy' => hfar y (Finset.mem_univ _) y' hy' hy) h3
  refine BB_congr (fun f => ?_) h4
  rw [Ps_eq_site hG U hA]

end WalkLocal
end CoreLean

end
