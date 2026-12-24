module

public import CoreLean.WalkBlockDirichletNorm
public import CoreLean.WalksSeriesKer
public import CoreLean.NeumannSeries

@[expose] public section

/-! The weighted operator kernel and the Dirichlet block Neumann series. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc WalkIdentities WalksG
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The matrix-valued entries of a data operator, weighted by the fourth
power of the output spacing and by exponential distance. The norm of
this family is the uniform weighted kernel norm. -/
noncomputable def weightedBlockKernel (S : SeqDom) (ρ : ℝ) :
    ((Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat)) →L[ℂ]
      (Bp S → Bp S → Mat →L[ℂ] Mat) := by
  classical
  exact LinearMap.toContinuousLinearMap
    { toFun := fun A y z =>
        ((aB S y ^ (4 : ℤ) * Real.exp (ρ * dB S y z) : ℝ) : ℂ) •
          ((ContinuousLinearMap.proj y.1).comp
            (A.comp (ContinuousLinearMap.single ℂ (fun _ : Site (SequenceAverages.N0 S) => Mat) z.1)))
      map_add' := by intro A B; ext y z W; simp [smul_add]
      map_smul' := by intro a A; ext y z W; simp [smul_comm _ a] }

/-- A block bound of order minus four controls the weighted kernel norm. -/
theorem weightedBlockKernel_norm_le (S : SeqDom) {ρ B : ℝ} (hb : 0 ≤ B)
    (A : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat))
    (h : BB (aB S) (dB S) A (nrmD S) (nrmD S) Finset.univ Finset.univ B (-4) ρ) :
    ‖weightedBlockKernel S ρ A‖ ≤ B := by
  classical
  apply (pi_norm_le_iff_of_nonneg hb).2
  intro y
  apply (pi_norm_le_iff_of_nonneg hb).2
  intro z
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun W => ?_
  have H := (h (Pi.single z.1 W) y).2 (Finset.mem_univ y)
  have hsum : (∑ v : Bp S, Real.exp (-(ρ * dB S y v)) * nrmD S (Pi.single z.1 W) v) =
      Real.exp (-(ρ * dB S y z)) * ‖W‖ := by
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _) (fun v _ hv => by
      have hv' : v.1 ≠ z.1 := fun he => hv (Subtype.ext he)
      simp [nrmD, Pi.single_eq_of_ne hv'])]
    simp [nrmD]
  rw [hsum] at H
  change ‖(((aB S y ^ (4 : ℤ) * Real.exp (ρ * dB S y z) : ℝ) : ℂ) • A (Pi.single z.1 W) y.1)‖ ≤ _
  have ha := aB_pos S y
  have hw : 0 ≤ aB S y ^ (4 : ℤ) * Real.exp (ρ * dB S y z) := by positivity
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
  refine (mul_le_mul_of_nonneg_left H hw).trans (le_of_eq ?_)
  have hz : aB S y ^ (4 : ℤ) * aB S y ^ (-4 : ℤ) = 1 := by
    rw [← zpow_add₀ ha.ne', show (4 : ℤ) + -4 = 0 by norm_num, zpow_zero]
  have he : Real.exp (ρ * dB S y z) * Real.exp (-(ρ * dB S y z)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = B * ‖W‖ * (aB S y ^ (4 : ℤ) * aB S y ^ (-4 : ℤ)) *
        (Real.exp (ρ * dB S y z) * Real.exp (-(ρ * dB S y z))) := by ring
    _ = _ := by rw [hz, he, mul_one, mul_one]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "CLM" => Form →L[ℂ] Form

open scoped Classical in
/-- The first block approximation has the same entrywise estimate in
block-bound form. Its right input is already projected onto retained data. -/
theorem blockDirichlet_first_approx_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    : let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
      let L := blockDirichletLocalInv hM hR hme heM hD hG U
      let E := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
      BB (aB S) (dB S) ((WalkIdentities.G0 H L) * E : Op) (nrmD S) (nrmD S)
        Finset.univ Finset.univ (48 * (Real.sqrt N * K)) (-4) θ := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let F := WalkIdentities.G0 H L
  have hFE : F * E = F := by
    change (∑ q, H q * L q * H q) * E = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · exact (blockDirichlet_windowed_inv_fixed hM hR hme heM hD hG U q hq).1
    · have h0 : H q = 0 := by
        refine LinearMap.ext fun f => funext fun x => ?_
        change (hWDir S hM hR hD q x : ℂ) • f x = 0
        have hx : hWDir S hM hR hD q x = 0 := by simp [hWDir, Domains.hpu, hq]
        rw [hx, Complex.ofReal_zero, zero_smul]
      simp [h0]
  change BB (aB S) (dB S) (F * E : Op) (nrmD S) (nrmD S) _ _ _ _ _
  rw [hFE]
  have h := block_data_BBon_of_single hG D F hFE Finset.univ
    (B := 48 * (Real.sqrt N * K)) (θ := θ) (p := -4) (fun y z _ W => by
      have hv := blockDirichlet_first_approx_entry hM hR hme heM hD hG U hM3 hK hθ hloc y z W
      have he : aB S y ^ (-4 : ℤ) = (((S.L : ℝ) ^ (4 * S.toDomSeq.sc y.1)))⁻¹ := by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        unfold aB
        rw [← pow_mul']
      rw [he]
      exact hv.trans_eq (by unfold dB; ring))
  intro f y
  exact h f (fun z h => (h (Finset.mem_univ z)).elim) y

open scoped Classical in
-- The series respects the data corner and each term has a uniform weighted bound.
/-- Absolute convergence in the weighted kernel norm, and the kernel bound
of the actual block inverse. -/
theorem block_inverse_dirichlet_weighted_series (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {K θ b ρ c : ℝ} (hK : 0 ≤ K) (hθ : 0 < θ)
    (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hloc : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
          (Pi.single b' Z) b) ≤ K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E : Op := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Rq := fun q => RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
    let R := LinearMap.toContinuousLinearMap ((-∑ q, Rq q) * E)
    let F := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L * E)
    let C := LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
    let δ := min θ ρ
    let B := 48 * (Real.sqrt N * K)
    BB (aB S) (dB S) R (nrmD S) (nrmD S) Finset.univ Finset.univ b 0 ρ →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 2 * dB S y z)) ≤ c) →
    b * c ≤ 1 / 2 →
      HasSum (fun n : ℕ => weightedBlockKernel S (δ / 2) (F * R ^ n))
          (weightedBlockKernel S (δ / 2) C) ∧
        (∀ n : ℕ, ‖weightedBlockKernel S (δ / 2) (F * R ^ n)‖ ≤ B * (b * c) ^ n) ∧
        Summable (fun n : ℕ => ‖weightedBlockKernel S (δ / 2) (F * R ^ n)‖) ∧
        BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ (2 * B) (-4) (δ / 2) := by
  classical
  dsimp only
  intro hRE hsum hsmall
  let D := S.ef ⁻¹' ΩD
  let E₀ : Op := blockSiteCorner hG S D
  let X := blockSiteOp hG S D U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let Rq := fun q => RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
    (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
  let R₀ : CLM := LinearMap.toContinuousLinearMap (-∑ q, Rq q)
  let E : CLM := LinearMap.toContinuousLinearMap E₀
  let R : CLM := R₀ * E
  let F : CLM := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L * E₀)
  let C := LinearMap.toContinuousLinearMap (blockSiteInverse hG S D U)
  let δ := min θ ρ
  let B := 48 * (Real.sqrt N * K)
  change BB (aB S) (dB S) R (nrmD S) (nrmD S) Finset.univ Finset.univ b 0 ρ at hRE
  have hδ : 0 < δ := lt_min hθ hρ
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hbF (y : Bp S) : 0 ≤ B * aB S y ^ (-4 : ℤ) :=
    mul_nonneg hB (zpow_pos (aB_pos S y) _).le
  have hn (f : Form) (y : Bp S) : 0 ≤ nrmD S f y := norm_nonneg _
  have hd (y z : Bp S) : 0 ≤ dB S y z := dB_nonneg S y z
  have htri (x y z : Bp S) : dB S x z ≤ dB S x y + dB S y z := S.dF_triangle _ _ _
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  have h1 (y : Bp S) : ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ c := by
    refine (Finset.sum_le_sum (fun z _ => Real.exp_le_exp.mpr ?_)).trans (hsum y)
    have hrate : δ / 2 ≤ ρ := by linarith only [min_le_right θ ρ, hδ]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hrate (hd _ _))
  have hr : ‖R‖ < 1 := (blockDirichlet_remainder_norm_of_bound hM hR hme heM hD hG U hb h1 hKl
    hRE).trans_lt (hsmall.trans_lt (by norm_num))
  obtain ⟨_, hseries⟩ := block_inverse_dirichlet_series hG hM hR hme heM hD U hKl hr
  have hE : E * E = E := ContinuousLinearMap.ext fun f =>
    LinearMap.congr_fun (blockSiteCorner_idem hG S D) f
  have hRE' : R * E = R := by dsimp only [R]; rw [mul_assoc, hE]
  have hFE : F * E = F := by
    let F₀ : CLM := LinearMap.toContinuousLinearMap (WalkIdentities.G0 H L)
    change (F₀ * E) * E = F₀ * E
    rw [mul_assoc, hE]
  have hpower (n : ℕ) : F * R ^ n * E = F * R ^ n := by
    cases n with
    | zero => simpa only [pow_zero, mul_one] using hFE
    | succ m => simp only [pow_succ, mul_assoc, hRE']
  have hs : HasSum (fun n : ℕ => F * R ^ n) C := by
    have he : (fun n : ℕ => F * R ^ n * E) = fun n => F * R ^ n := funext hpower
    change HasSum (fun n : ℕ => F * R ^ n * E) C at hseries
    rwa [he] at hseries
  have hF := blockDirichlet_first_approx_bound hM hR hme heM hD hG U hM3 hK hθ.le hloc
  have hFF : FBound (nrmD S) (dB S) δ F Finset.univ fun y => B * aB S y ^ (-4 : ℤ) :=
    BB_rate_mono hd hn (fun y _ => hbF y) (min_le_left θ ρ) hF
  have hRF : FBound (nrmD S) (dB S) δ R Finset.univ fun _ => b := by
    have H := BB_rate_mono hd hn (fun y _ => by simpa only [zpow_zero, mul_one] using hb)
      (min_le_right θ ρ) hRE
    intro f y
    simpa only [δ, zpow_zero, mul_one] using H f y
  have hterm (n : ℕ) (f : Form) (y : Bp S) :
      nrmD S ((F * R ^ n) f) y ≤ B * aB S y ^ (-4 : ℤ) * (b * c) ^ n *
        ∑ z, Real.exp (-(δ / 2 * dB S y z)) * nrmD S f z := by
    have hw := walk_bound (nrm := nrmD S) (pts := fun (_ : Unit) => (Finset.univ : Finset (Bp S)))
      (d := dB S) hn hd hδ (fun (_ : Unit) => ⇑F) (fun (_ : Unit) => ⇑R)
      hbF hb (fun _ => hFF) (fun _ => hRF) hsum () (List.replicate n ()) f y (dB S y)
      (fun z _ => IsLow_dist (fun _ => Finset.univ) htri _ y z)
    rw [applyE_replicate] at hw
    simp only [List.length_replicate] at hw
    rw [ContinuousLinearMap.mul_apply]
    exact hw
  have hW (n : ℕ) : ‖weightedBlockKernel S (δ / 2) (F * R ^ n)‖ ≤ B * (b * c) ^ n := by
    apply weightedBlockKernel_norm_le S (by positivity)
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    exact (hterm n f y).trans_eq (by ring)
  have hgeom := (summable_geometric_of_lt_one (mul_nonneg hb hc)
    (hsmall.trans_lt (by norm_num : (1 / 2 : ℝ) < 1))).mul_left B
  have hC (f : Form) (y : Bp S) :
      nrmD S (C f) y ≤ 2 * (B * aB S y ^ (-4 : ℤ)) *
        ∑ z, Real.exp (-(δ / 2 * dB S y z)) * nrmD S f z := by
    have hmul : F * ∑' n : ℕ, R ^ n = C := by
      rw [← (NeumannSeries.summable hr).tsum_mul_left]
      exact hs.tsum_eq
    have hk := series_kernel F R hn (fun v y => norm_le_pi_norm v y.1)
      (fun u v y => norm_add_le _ _) (fun v y => norm_neg _) hd htri hδ hbF hb hFF hRF
      hr hsum hsmall f y
    rwa [hmul] at hk
  refine ⟨hs.mapL (weightedBlockKernel S (δ / 2)), hW, .of_nonneg_of_le (fun _ => norm_nonneg _) hW hgeom, ?_⟩
  intro f y
  exact ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => (hC f y).trans_eq (by ring)⟩

end WalkLocal
end CoreLean
