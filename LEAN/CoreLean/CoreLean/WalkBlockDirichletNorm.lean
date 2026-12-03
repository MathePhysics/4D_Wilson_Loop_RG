import CoreLean.WalkBlockDirichletSeries
import CoreLean.WalkBlockDirichletMiddle
import CoreLean.BlockCalcDiag

/-! Summation of the block remainder over the retained cutoff data. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc WalkIdentities
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

set_option maxHeartbeats 3100000 in
-- Each source determining point belongs to at most 48 cutoffs.
/-- The cube bounds give the global order-zero block kernel. -/
theorem blockDirichlet_remainder_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {b ρ : ℝ} (hb : 0 ≤ b) :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Rq := fun q => RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      BB (aB S) (dB S) (Rq q * E : Op) (nrmD S) (nrmD S) Finset.univ
        (blockDirichletCutoffData hM hR hD q) b 0 ρ) →
      BB (aB S) (dB S) (((-∑ q, Rq q) * E) : Op) (nrmD S) (nrmD S)
        Finset.univ Finset.univ (48 * b) 0 ρ := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let X := blockSiteOp hG S D U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let Rq (q : (WalkBridge.toScales S hM hR).Idx) :=
    RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
  let I := blockDirichletCutoffData hM hR hD
  let R := -∑ q, Rq q
  intro hterm
  have hcount (y : Bp S) : (Finset.univ.filter fun q => y ∈ I q).card ≤ 48 := by
    refine (Finset.card_le_card (show (Finset.univ.filter fun q => y ∈ I q) ⊆
      Finset.univ.filter (fun q => y ∈ ptsB hM hR q) from ?_)).trans (card_ptsB_le hM hR hM3 y)
    intro q hq
    have hh : y ∈ I q := (Finset.mem_filter.mp hq).2
    have h0 := dir_cutoff_ne_zero hM hR hD (Finset.mem_filter.mp hh).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_ptsB hM hR).mpr ?_⟩
    exact Finset.mem_filter.mpr ⟨y.2, y.1, bc_of_detB S y.2, y.1,
      by rw [dinf_self'' S]; omega, h0⟩
  have hn : ∀ (f : Form) y, 0 ≤ nrmD S f y := nrmD_nonneg S
  have hq (q) : BB (aB S) (dB S) (Rq q * E : Op) (nrmD S) (nrmD S) Finset.univ (I q) b 0 ρ := by
    by_cases h : (toDomainsDirichlet S hM hR hD).InD q
    · exact hterm q h
    have h0 (x : Fine) : hWDir S hM hR hD q x = 0 := by simp [hWDir, Domains.hpu, h]
    have hz : H q = 0 := by
      refine LinearMap.ext fun f => funext fun x => ?_
      change (hWDir S hM hR hD q x : ℂ) • f x = 0
      rw [h0, Complex.ofReal_zero, zero_smul]
    have hz' : Rq q = 0 := by dsimp only [Rq, RCterm']; rw [hz]; simp
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    rw [hz', zero_mul, LinearMap.zero_apply, nrmD, Pi.zero_apply, norm_zero, zpow_zero, mul_one]
    exact mul_nonneg hb (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hn f z))
  have hbb := BB_sum_count hn (fun y => mul_nonneg hb (zpow_pos (aB_pos S y) 0).le)
    (fun f y => by unfold nrmD; rw [Finset.sum_apply]; exact norm_sum_le _ _) hq hcount
  intro f y
  refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
  have he : (R * E) f y.1 = -(∑ q, (Rq q * E) f y.1) := by
    dsimp only [R]
    rw [neg_mul, Finset.sum_mul, LinearMap.neg_apply, LinearMap.sum_apply, Pi.neg_apply,
      Finset.sum_apply]
  change ‖(R * E) f y.1‖ ≤ _
  rw [he, norm_neg]
  simpa only [nrmD, Finset.sum_apply, Nat.cast_ofNat] using (hbb f y).2 (Finset.mem_univ y)

set_option maxHeartbeats 4100000 in
-- The algebraic first remainder controls the support of the norm estimate.
/-- The order-zero block bound controls the operator norm on the data corner. -/
theorem blockDirichlet_remainder_norm_of_bound (U : Config N (SequenceAverages.N0 S))
    {b ρ c : ℝ} (hb : 0 ≤ b)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ c)
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Rq := fun q => RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
    BB (aB S) (dB S) (((-∑ q, Rq q) * E) : Op) (nrmD S) (nrmD S)
      Finset.univ Finset.univ b 0 ρ →
    ‖LinearMap.toContinuousLinearMap ((-∑ q, Rq q) * E)‖ ≤ b * c := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let E := blockSiteCorner hG S D
  let X := blockSiteOp hG S D U
  let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
  let L := blockDirichletLocalInv hM hR hme heM hD hG U
  let Rq (q : (WalkBridge.toScales S hM hR).Idx) :=
    RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
  let R := -∑ q, Rq q
  intro hbb
  have hsup (f : Form) (y : Bp S) : ‖(R * E) f y.1‖ ≤ b * c * ‖f‖ := by
    have hn' := (hbb f y).2 (Finset.mem_univ y)
    change ‖(R * E) f y.1‖ ≤ _ at hn'
    rw [zpow_zero, mul_one] at hn'
    refine hn'.trans ?_
    have hbound : (∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * ‖f z.1‖) ≤ c * ‖f‖ := by
      calc
        _ ≤ ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * ‖f‖ :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (norm_le_pi_norm f z.1) (Real.exp_pos _).le
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hsum y) (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans (le_of_eq (by ring))
  have hId : X * WalkIdentities.G0 H L * E = E - R * E :=
    (first_remainder_block_dirichlet hM hR hme heM hD hG U hKl).1
  have hE : E * E = E := blockSiteCorner_idem hG S D
  have hX : E * X = X := by
    have hx : X = E * (Qd S U * Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D *
      Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D * Qsd S U) * E := by
      dsimp only [X, blockSiteOp, blockSiteKernel, E]
      noncomm_ring
    rw [hx, ← mul_assoc, ← mul_assoc, hE]
  have hr : R * E = E - X * WalkIdentities.G0 H L * E := by rw [hId]; abel
  have hout : E * (R * E) = R * E := by
    rw [hr, mul_sub, hE, ← mul_assoc E (X * WalkIdentities.G0 H L) E,
      ← mul_assoc E X (WalkIdentities.G0 H L), hX]
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  change ‖LinearMap.toContinuousLinearMap (R * E)‖ ≤ b * c
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  change ‖(R * E) f x‖ ≤ _
  by_cases hx : x ∈ detB S.toDomSeq
  · exact hsup f ⟨x, hx⟩
  · have hx' : x ∉ BD S D := fun h => hx (BD_sub S D h)
    have he := congrFun (LinearMap.congr_fun hout f) x
    change blockSiteCorner hG S D ((R * E) f) x = (R * E) f x at he
    rw [blockSiteCorner_apply, ite_eq_right hx'] at he
    rw [← he, norm_zero]
    positivity

set_option maxHeartbeats 4100000 in
-- The algebraic first remainder controls the support of the norm estimate.
/-- Uniform order-zero cube bounds give a norm bound of the actual
compressed block remainder, with at most 48 cubes at each input point. -/
theorem blockDirichlet_remainder_norm (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {b ρ c : ℝ} (hb : 0 ≤ b)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ c)
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Rq := fun q => RCterm' X (blockDirichletMixed hM hR hme heM hD hG U q)
      (blockDirichletLocalOp hM hR hme heM hD hG U q) (chiq hM hR q) (H q) (L q)
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      BB (aB S) (dB S) (Rq q * E : Op) (nrmD S) (nrmD S) Finset.univ
        (blockDirichletCutoffData hM hR hD q) b 0 ρ) →
      ‖LinearMap.toContinuousLinearMap ((-∑ q, Rq q) * E)‖ ≤ 48 * b * c := by
  dsimp only
  intro hterm
  exact blockDirichlet_remainder_norm_of_bound hM hR hme heM hD hG U (by positivity : 0 ≤ 48 * b) hsum hKl
    (blockDirichlet_remainder_bound hM hR hme heM hD hG U hM3 hb hterm)

set_option maxHeartbeats 4400000 in
-- The algebraic summands share the same right cutoff and data corner.
/-- The three cube estimates combine to give the global block kernel. -/
theorem blockDirichlet_remainder_bound_of_terms (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {bF bM bC ρ : ℝ} (hbF : 0 ≤ bF) (hbM : 0 ≤ bM) (hbC : 0 ≤ bC)
 :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Y := blockDirichletMixed hM hR hme heM hD hG U
    let Xl := blockDirichletLocalOp hM hR hme heM hD hG U
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      let χ : Op := chiq hM hR q
      let I := blockDirichletCutoffData hM hR hD q
      let F := (1 - χ) * X * (H q * L q * H q)
      let M := χ * (X - Y q) * (H q * L q * H q)
      let C := (χ * Xl q * H q - H q * (χ * Xl q)) * L q * H q * E
      BB (aB S) (dB S) F (nrmD S) (nrmD S) (farF hM hR (q := q)) I bF 0 ρ ∧
      BB (aB S) (dB S) M (nrmD S) (nrmD S) Finset.univ I bM 0 ρ ∧
      BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ I bC 0 ρ) →
    BB (aB S) (dB S) (((-∑ q, RCterm' X (Y q) (Xl q) (chiq hM hR q) (H q) (L q)) * E) : Op)
      (nrmD S) (nrmD S) Finset.univ Finset.univ (48 * (bF + bM + bC)) 0 ρ := by
  classical
  dsimp only
  intro hterms
  refine blockDirichlet_remainder_bound hM hR hme heM hD hG U hM3
    (show 0 ≤ bF + bM + bC by positivity) ?_
  intro q hq
  let E := blockSiteCorner hG S (S.ef ⁻¹' ΩD)
  let X := blockSiteOp hG S (S.ef ⁻¹' ΩD) U
  let Y := blockDirichletMixed hM hR hme heM hD hG U q
  let Xl := blockDirichletLocalOp hM hR hme heM hD hG U q
  let H : Op := hCDir S hM hR hD q
  let L := blockDirichletLocalInv hM hR hme heM hD hG U q
  let χ : Op := chiq hM hR q
  let I := blockDirichletCutoffData hM hR hD q
  let F := (1 - χ) * X * (H * L * H)
  let M := χ * (X - Y) * (H * L * H)
  let C := (χ * Xl * H - H * (χ * Xl)) * L * H * E
  have hr : (H * L * H) * E = H * L * H :=
    (blockDirichlet_windowed_inv_fixed hM hR hme heM hD hG U q hq).1
  have he : RCterm' X Y Xl χ H L * E = F + M + C := by
    dsimp only [RCterm', F, M, C]
    calc
      _ = (1 - χ) * X * ((H * L * H) * E) + χ * (X - Y) * ((H * L * H) * E) +
          (χ * Xl * H - H * (χ * Xl)) * L * H * E := by noncomm_ring
      _ = _ := by rw [hr]
  change BB (aB S) (dB S) (RCterm' X Y Xl χ H L * E : Op) (nrmD S) (nrmD S)
    Finset.univ I (bF + bM + bC) 0 ρ
  rw [he]
  obtain ⟨hF, hM', hC'⟩ := hterms q hq
  have hn := nrmD_nonneg (N := N) S
  have htri (u v : Form) (y : Bp S) : nrmD S (u + v) y ≤ nrmD S u y + nrmD S v y :=
    norm_add_le _ _
  have hFar := BB_out_univ hn (fun _ => by simpa only [zpow_zero, mul_one] using hbF) hF
  have h := BB_add htri hn (BB_add htri hn hFar hM') hC'
  intro f y
  exact h f y

set_option maxHeartbeats 4400000 in
-- The algebraic summands share the same right cutoff and data corner.
/-- A common block rate and a scalar bound on the three cube constants
give strict contraction of the compressed Dirichlet block remainder. -/
theorem blockDirichlet_remainder_contracts (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {bF bM bC ρ c : ℝ} (hbF : 0 ≤ bF) (hbM : 0 ≤ bM) (hbC : 0 ≤ bC)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ * dB S y z)) ≤ c)
    (hsmall : 48 * (bF + bM + bC) * c < 1)
    (hKl : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      IsUnit (ckern (piB T hG C)
        (Mop (Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C)
          (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
          (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U)))) :
    let D := S.ef ⁻¹' ΩD
    let E := blockSiteCorner hG S D
    let X := blockSiteOp hG S D U
    let H : (WalkBridge.toScales S hM hR).Idx → Op := hCDir S hM hR hD
    let L := blockDirichletLocalInv hM hR hme heM hD hG U
    let Y := blockDirichletMixed hM hR hme heM hD hG U
    let Xl := blockDirichletLocalOp hM hR hme heM hD hG U
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      let χ : Op := chiq hM hR q
      let I := blockDirichletCutoffData hM hR hD q
      let F := (1 - χ) * X * (H q * L q * H q)
      let M := χ * (X - Y q) * (H q * L q * H q)
      let C := (χ * Xl q * H q - H q * (χ * Xl q)) * L q * H q * E
      BB (aB S) (dB S) F (nrmD S) (nrmD S) (farF hM hR (q := q)) I bF 0 ρ ∧
      BB (aB S) (dB S) M (nrmD S) (nrmD S) Finset.univ I bM 0 ρ ∧
      BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ I bC 0 ρ) →
    ‖LinearMap.toContinuousLinearMap
      ((-∑ q, RCterm' X (Y q) (Xl q) (chiq hM hR q) (H q) (L q)) * E)‖ < 1 := by
  dsimp only
  intro hterms
  exact (blockDirichlet_remainder_norm_of_bound hM hR hme heM hD hG U
    (by positivity : 0 ≤ 48 * (bF + bM + bC)) hsum hKl
    (blockDirichlet_remainder_bound_of_terms hM hR hme heM hD hG U hM3 hbF hbM hbC hterms)).trans_lt hsmall

end WalkLocal
end CoreLean
