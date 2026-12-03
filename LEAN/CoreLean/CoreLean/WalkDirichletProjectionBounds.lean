import CoreLean.WalkDirichletScalarSourceDiff
import CoreLean.WalkDirichletProjectionDiff

/-! Block bounds on the retained projection of the given sequence. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)

set_option maxHeartbeats 3000000 in
-- The two scalar kernels from the walk series enter with different spacing orders.
/-- The forward derivative of the actual retained projection has a
block bound of order minus one. -/
theorem block_dirichlet_projection_forward_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (κ : Fin 4) {ρ cSigma bC : ℝ} (hbC : 0 ≤ bC) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 7 / 16 * dsf0 S)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ cSigma)
    (hC : BB (aB S) (dB S) (blockSiteInverse hG S (S.ef ⁻¹' ΩD) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N
    let bL := B * (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    let bR := B * (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
    BB (aB S) (dB S) (fun f => Dfw 1 U κ (P f)) (nrmB S) (nrmB S) Finset.univ Finset.univ
      (cSigma * (S.L : ℝ) ^ 2 * (bL * (cSigma * (S.L : ℝ) ^ 2 * (2 * (bC * 2) * bR))))
      (-1) (ρ / 4) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N
  let bL := B * (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let bR := B * (48 * max 0 (scalarValueCoeff S N (dsf0 S)) * c / (1 - r))
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq (0 : Fine), bc_mem_detB S 0⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hbL : 0 ≤ bL := by
    have := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
    dsimp only [bL, B]
    positivity
  have hbR : 0 ≤ bR := by dsimp only [bR, B]; positivity
  have hder (f : Fine → Mat) : DfwL S U κ f = Dfw 1 U κ f :=
    funext (DfwL_apply S U κ f)
  have hL : BB (aB S) (dB S) (DfwL S U κ * F : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bL 1 (7 / 16 * dsf0 S) := by
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    simpa only [Module.End.mul_apply, hder, aB, dB, zpow_one, bL, B, c, r, k, F, D]
      using block_scalar_green_gradient_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20
        hC2 hsum hframe hK hsmall hU hcomm κ f y
  have hV : BB (aB S) (dB S) (F * 1 : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bR 2 (7 / 16 * dsf0 S) := by
    rw [mul_one]
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    have hs : aB S y ^ (2 : ℤ) = (S.L : ℝ) ^ (2 * S.toDomSeq.sc y.1) := by
      change aB S y ^ ((2 : ℕ) : ℤ) = _
      rw [zpow_natCast, aB, ← pow_mul, mul_comm]
    rw [hs]
    exact block_scalar_green_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20
      hC2 hsum (fun q hq => ⟨(hframe q hq).choose⟩) hK hsmall hcomm f y
  have hL' := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos S y) _).le) hρ hL
  have hV' := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbR (zpow_pos (aB_pos S y) _).le) hρ hV
  have hε' : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4 :=
    hε.trans (by linarith)
  have hP := block_site_projection_chain_bound hG S D U (DfwL S U κ) 1
    hW hbL hbR hbC hρ₀
    (by simpa only [show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hε')
    (by simpa only [show (-4 + 2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hε)
    hsumSigma hL' hV' hC
  intro f y
  simpa only [mul_one, Module.End.mul_apply, hder, bL, bR, B, c, r, k, D,
    show (2 : ℤ).natAbs = 2 by norm_num, show (-4 + 2 : ℤ).natAbs = 2 by norm_num,
    show 1 + (-4 + 2 : ℤ) = -1 by norm_num] using hP f y

set_option maxHeartbeats 3800000 in
-- The composition changes the spacing order by one on each side of the projection.
/-- A forward output difference and a backward source difference of the
global retained projection have a block bound of order minus two. -/
theorem block_dirichlet_projection_Dfw_Dbw_bound (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α C1 C2 : ℝ} (hC10 : 0 ≤ C1)
    (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C2 * (|a| * |b|))
    (hsum : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α (dsf0 S), ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (hK : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q)))
    (hsmall : 48 * (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) *
      (S.toContSeq).c1 (7 / 16) (dsf0 S) < 1)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hAd : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (κ ν : Fin 4) {ρ cSigma bC : ℝ} (hbC : 0 ≤ bC) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 7 / 64 * dsf0 S)
    (hε : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsumSigma : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 8 * dB S y z)) ≤ cSigma)
    (hC : BB (aB S) (dB S) (blockSiteInverse hG S (S.ef ⁻¹' ΩD) U)
      (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
    let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
    let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N
    let bL := B * (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
    let bR := scalarSourceGradientCoeff S N α C1 C2
    BB (aB S) (dB S) (fun f => Dfw 1 U κ (P (Dbw 1 U ν f))) (nrmB S) (nrmB S) Finset.univ Finset.univ
      (cSigma * (S.L : ℝ) ^ 3 * (bL * (cSigma * (S.L : ℝ) * (2 * (bC * 2) * bR))))
      (-2) (ρ / 4) := by
  classical
  dsimp only
  let D := S.ef ⁻¹' ΩD
  let F : Op := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let c := (S.toContSeq).c1 (7 / 16) (dsf0 S)
  let k := Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
  let r := 48 * max 0 k * c
  let B := SequenceAverages.a0 S ^ 2 * Real.sqrt N
  let bL := B * (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let bR := scalarSourceGradientCoeff S N α C1 C2
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum_inst S hsum ⟨bc S.toDomSeq (0 : Fine), bc_mem_detB S 0⟩)
  have hr : r < 1 := by
    by_cases hk : 0 ≤ k
    · simpa only [r, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hbL : 0 ≤ bL := by
    have := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
    dsimp only [bL, B]
    positivity
  have hbR : 0 ≤ bR := by dsimp only [bR, scalarSourceGradientCoeff]; positivity
  have hder (f : Fine → Mat) : DfwL S U κ f = Dfw 1 U κ f :=
    funext (DfwL_apply S U κ f)
  have hsrc (f : Fine → Mat) : DbwL S U ν f = Dbw 1 U ν f :=
    funext (DbwL_apply S U ν f)
  have hρ' : ρ ≤ 7 / 16 * dsf0 S := by linarith [dsf0_pos S]
  have hεR : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 4 := by linarith
  have hεS : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ 7 / 64 * dsf0 S := by
    linarith
  have hL : BB (aB S) (dB S) (DfwL S U κ * F : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bL 1 (7 / 16 * dsf0 S) := by
    intro f y
    refine ⟨fun hy => (hy (Finset.mem_univ y)).elim, fun _ => ?_⟩
    simpa only [Module.End.mul_apply, hder, aB, dB, zpow_one, bL, B, c, r, k, F, D]
      using block_scalar_green_gradient_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20
        hC2 hsum hframe hK hsmall hU hcomm κ f y
  have hV : BB (aB S) (dB S) (F * DbwL S U ν : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bR 1 (7 / 64 * dsf0 S) := by
    intro f y
    simpa only [Module.End.mul_apply, hsrc, bR, F, D] using
      block_scalar_green_Dbw_kernel hG hM hR hme heM hD U hM3 hC10 hC1 hC20 hC2
        hsum hframe hK hsmall hU hcomm hAd hW hWT hcommT hεS hεT ν f y
  have hL' := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbL (zpow_pos (aB_pos S y) _).le) hρ' hL
  have hV' := BB_rate_mono (dB_nonneg S) (fun f y => nrmB_nonneg f y)
    (fun y _ => mul_nonneg hbR (zpow_pos (aB_pos S y) _).le) hρ hV
  have hP := block_site_projection_chain_bound hG S D U (DfwL S U κ) (DbwL S U ν)
    hW hbL hbR hbC hρ₀
    (by simpa only [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hεR)
    (by simpa only [show (-4 + 1 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat] using hε)
    hsumSigma hL' hV' hC
  intro f y
  simpa only [Module.End.mul_apply, hder, hsrc, bL, bR, B, c, r, k, D,
    show (1 : ℤ).natAbs = 1 by norm_num, show (-4 + 1 : ℤ).natAbs = 3 by norm_num,
    pow_one, show 1 + (-4 + 1 : ℤ) = -2 by norm_num] using hP f y

end WalkLocal
end CoreLean
