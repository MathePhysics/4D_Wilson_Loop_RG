import CoreLean.WalkBlockDirichletAssembly
import CoreLean.WalkDirichletScalarSquare
import CoreLean.WalkRCFar

/-! Block kernel estimates and the separated part of the Dirichlet remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The data projection has the Lie-algebra projection's norm bound at
each determining point. -/
theorem block_site_corner_norm (S : SeqDom) (D : Set (Site (SequenceAverages.N0 S)))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmD S (blockSiteCorner hG S D f) y ≤ Real.sqrt N * nrmD S f y := by
  classical
  change ‖blockSiteCorner hG S D f y.1‖ ≤ Real.sqrt N * ‖f y.1‖
  rw [blockSiteCorner_apply]
  split_ifs
  · exact WalkGSeries.norm_piProj_le hG _
  · rw [norm_zero]
    positivity

set_option maxHeartbeats 2700000 in
-- The physical Green operator is already compressed and in physical units.
/-- Composing the physical scalar kernel twice and applying both averages
gives the order-four estimate for the retained block kernel. -/
theorem block_site_kernel_bound (S : SeqDom) (D : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {B ρ c : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hc : 0 ≤ c)
    (hF : ∀ f (y : Bp S), nrmB S (F f) y ≤ B * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) *
      ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * ρ / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * ρ / 2 * dB S y z)) ≤ c) :
    BB (aB S) (dB S) (blockSiteKernel hG S D U F) (nrmD S) (nrmD S) Finset.univ Finset.univ
      ((2 * Real.sqrt N * (c * (S.L : ℝ) ^ 2 * (B * B) * 2)) * Real.sqrt N) 4
      ((1 - 1 / 2) * ρ) := by
  let E := blockSiteCorner hG S D
  let A := E * Qd S U * F * F * Qsd S U
  have hQ (g) (y : Bp S) : nrmD S (E (Qd S U g)) y ≤ 2 * Real.sqrt N * nrmB S g y := by
    calc
      _ ≤ Real.sqrt N * nrmD S (Qd S U g) y := block_site_corner_norm hG S D _ y
      _ ≤ Real.sqrt N * (2 * nrmB S g y) :=
        mul_le_mul_of_nonneg_left (Qd_le S U hW g y) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hFG : BB (aB S) (dB S) F (nrmB S) (nrmB S) Finset.univ Finset.univ B 2 ρ := by
    intro g y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    have hp : aB S y ^ (2 : ℤ) = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
      unfold aB
      rw [← pow_mul']
    rw [hp]
    exact hF g y
  have hA := X_BB S F id (fun g => E (Qd S U g)) (Qsd S U)
    hB hρ (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ 2 * Real.sqrt N) hc
    hFG (fun _ _ => by simp) hQ (Qsd_le S U hW) hε hsum
  have hA' : BB (aB S) (dB S) A (nrmD S) (nrmD S) Finset.univ Finset.univ
      (2 * Real.sqrt N * (c * (S.L : ℝ) ^ 2 * (B * B) * 2)) 4 ((1 - 1 / 2) * ρ) := by
    intro f y
    simpa only [Function.comp_apply, id_eq, one_mul, Module.End.mul_apply, A,
      show (2 : ℤ).natAbs = 2 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num] using hA f y
  have h := BB_diag_right (fun y => S.dF_self y.1) (nrmD_nonneg S) (nrmD_nonneg S)
    (Real.sqrt_nonneg _) hA' (block_site_corner_norm hG S D)
    (fun y _ => mul_nonneg (by positivity) (zpow_pos (aB_pos S y) _).le)
  intro f y
  exact h f y

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Form" => Site (SequenceAverages.N0 S) → Mat
local notation "Op" => Module.End ℂ Form

set_option maxHeartbeats 2800000 in
-- The gap between the right cutoff and the outer data gives the small factor.
/-- The far part of the block remainder gains an exponential in the
distance from the cutoff, on the actual retained data. -/
theorem blockDirichlet_far_remainder_bound (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {B ρ K θ c : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hX : BB (aB S) (dB S) (blockSiteOp hG S (S.ef ⁻¹' ΩD) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ B 4 ρ)
    (hC : let H : Op := hCDir S hM hR hD q
      let L := blockDirichletLocalInv hM hR hme heM hD hG U q
      let I := blockDirichletCutoffData hM hR hD q
      BB (aB S) (dB S) (H * L * H : Op) (nrmD S) (nrmD S) I I K (-4) θ)
    (hε : (4 : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ min ρ θ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(min ρ θ / 8 * dB S y z)) ≤ c) :
    let H : Op := hCDir S hM hR hD q
    let L := blockDirichletLocalInv hM hR hme heM hD hG U q
    let X := blockSiteOp hG S (S.ef ⁻¹' ΩD) U
    let I := blockDirichletCutoffData hM hR hD q
    let A := (1 - (chiq hM hR q : Op)) * X * (H * L * H)
    BB (aB S) (dB S) A (nrmD S) (nrmD S) (farF hM hR (q := q)) I
      (c * (S.L : ℝ) ^ 4 * (B * K) *
        Real.exp (-(min ρ θ / 8 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))) 0 (min ρ θ / 2) := by
  classical
  dsimp only
  have hχ : (1 - (chiq hM hR q : Op)) = hmulL (fun z => 1 - chiC hM hR (q := q) z) := by
    refine LinearMap.ext fun f => funext fun x => ?_
    change f x - (chiC hM hR (q := q) x : ℂ) • f x =
      ((1 - chiC hM hR (q := q) x : ℝ) : ℂ) • f x
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  rw [hχ]
  let X := blockSiteOp hG S (S.ef ⁻¹' ΩD) U
  let A : Op := hmulL (fun z => 1 - chiC hM hR (q := q) z) * X
  let I := blockDirichletCutoffData hM hR hD q
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let rate := min ρ θ
  have h₁ : BB (aB S) (dB S) A (nrmD S) (nrmD S) (farF hM hR (q := q)) Finset.univ B 4 ρ := by
    intro f y
    have hv : nrmD S (A f) y = |1 - chiC hM hR (q := q) y.1| * nrmD S (X f) y := by
      change ‖((1 - chiC hM hR (q := q) y.1 : ℝ) : ℂ) • X f y.1‖ =
        |1 - chiC hM hR (q := q) y.1| * ‖X f y.1‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have hd : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
        by_contra h
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge h⟩)
      simp [hv, chiC, hd]
    · have hd := not_le.mpr (Finset.mem_filter.mp hy).2
      simpa only [hv, chiC, ite_eq_right hd, sub_zero, abs_one, one_mul] using
        (hX f y).2 (Finset.mem_univ _)
  have hgap (y : Bp S) (hy : y ∈ farF hM hR (q := q)) (z : Bp S) (hz : z ∈ I) :
      (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ dB S y z :=
    dF_far_near hM hR (inD_of_inDdir S hM hR hD hq) (Finset.mem_filter.mp hy).2
      (dir_cutoff_ne_zero hM hR hD (Finset.mem_filter.mp hz).2.2)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have hrate : 0 ≤ rate := le_min hρ hθ
  have hnD : ∀ (v : Form) y, 0 ≤ nrmD S v y := nrmD_nonneg S
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := dB_nonneg S
  have h₁' := BB_rate_mono hd hnD (fun y _ => mul_nonneg hB (zpow_pos (aB_pos S y) _).le)
    (min_le_left ρ θ) h₁
  have h₂' := BB_rate_mono hd hnD (fun y _ => mul_nonneg hK (zpow_pos (aB_pos S y) _).le)
    (min_le_right ρ θ) hC
  have hsp : (-4 : ℤ).natAbs * ε ≤ (1 / 2) * rate / 2 := by
    change 4 * ε ≤ (1 / 2) * rate / 2
    have hh : 4 * ε ≤ rate / 4 := hε
    linarith only [hh]
  have hsu (y : Bp S) : ∑ z : Bp S, Real.exp (-((1 / 2) * rate / 4 * dB S y z)) ≤ c := by
    rw [show (1 / 2) * rate / 4 = rate / 8 by ring]
    exact hsum y
  have h := BB_comp_far (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL hε₀
    (aB_up S) (aB_dn S) hnD hnD hB hK hrate (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hsp hsu hgap h₁' h₂'
  intro f y
  simpa only [A, X, rate, Function.comp_def, Module.End.mul_apply,
    show (4 : ℤ) + -4 = 0 by norm_num, show (-4 : ℤ).natAbs = 4 by norm_num,
    show (1 / 2) * min ρ θ / 4 = min ρ θ / 8 by ring,
    show (1 - 1 / 2 : ℝ) * min ρ θ = min ρ θ / 2 by ring] using h f y

end WalkLocal
end CoreLean
