module

public import CoreLean.WalkDirichletProjectionScalarConstants
public import CoreLean.WalkClippedScalarDerivatives

@[expose] public section

/-! Uniform block kernels for the mixed derivatives of the scalar projection. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFLocal SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- The mixed projection coefficient once the fine-spacing factors in
its three kernels have cancelled. -/
noncomputable def projectionMixedCoefficient (S : SeqDom) (c bL bC bR : ℝ) : ℝ :=
  4 * c ^ 2 * (S.L : ℝ) ^ 4 * bL * bC * bR

private theorem projection_mixed_coefficient_eq {S : SeqDom} {a c bL bC bR : ℝ} (ha : 0 < a) :
    c * (S.L : ℝ) ^ 3 * ((a ^ 2 * bL) *
      (c * (S.L : ℝ) * (2 * (((a ^ 4)⁻¹ * bC) * 2) * (a ^ 2 * bR)))) =
      projectionMixedCoefficient S c bL bC bR := by
  unfold projectionMixedCoefficient
  field_simp
  ring
/-- The two derivatives of the global scalar projection have an order-minus-two
bound whose coefficient is independent of the fine spacing and cube size. -/
theorem block_dirichlet_projection_Dfw_Dbw_uniform (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α A C1 C2 : ℝ} (hα : α ≤ A) (hC10 : 0 ≤ C1)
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
      (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2)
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
      (nrmD S) (nrmD S) Finset.univ Finset.univ ((SequenceAverages.a0 S ^ 4)⁻¹ * bC) (-4) ρ) :
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
    BB (aB S) (dB S) (DfwL S U κ * P * DbwL S U ν : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ
      (projectionMixedCoefficient S cSigma (projectionGlobalGradientCoefficient S N A C1)
        bC (projectionGlobalSourceCoefficient S N)) (-2) (ρ / 4) := by
  dsimp only
  let a := SequenceAverages.a0 S
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (S.ef ⁻¹' ΩD)
  let c := S.toContSeq.c1 (7 / 16) (dsf0 S)
  let r := 48 * max 0 (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c
  let bL := (a ^ 2 * Real.sqrt N) * (48 * scalarFirstGradientCoeff S N α (dsf0 S) C1 * c / (1 - r))
  let bR := scalarSourceGradientCoeff S N α C1 C2
  have ha := SequenceAverages.a0_pos S
  have hL := projectionGlobalGradientCoeff_le_uniform S N hα hsmall
  have hR' := scalarSourceGradientCoeff_le_uniform S N hsmall
  have hcSigma : 0 ≤ cSigma := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsumSigma ⟨bc S.toDomSeq (0 : Fine), bc_mem_detB S 0⟩)
  have hr : r ≤ 1 / 2 := by
    by_cases hk : 0 ≤ Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM
    · simpa only [r, c, max_eq_right hk] using hsmall
    · simp [r, max_eq_left (le_of_not_ge hk)]
  have hp : 0 < 1 - r := by linarith only [hr]
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hnon := scalarFirstGradientCoeff_nonneg S N α (dsf0 S) C1
  have hbL : 0 ≤ bL := by dsimp only [bL]; positivity
  have hbR : 0 ≤ bR := by
    dsimp only [bR, scalarSourceGradientCoeff]
    have he : 0 < 1 - 48 * max 0
        (Cw S N (dsf0 S) α C1 C2 / (S.L : ℝ) ^ S.mM) * c := hp
    positivity
  have h := block_dirichlet_projection_Dfw_Dbw_bound hM hR hme heM hD hG U hM3 hC10
    hC1 hC20 hC2 hsum hframe hK (hsmall.trans_lt (by norm_num)) hU hcomm hW hAd hWT hcommT hεT
    κ ν (by positivity : 0 ≤ (a ^ 4)⁻¹ * bC) hρ₀ hρ hε hsumSigma hC
  have hCoef :
      cSigma * (S.L : ℝ) ^ 3 * (bL * (cSigma * (S.L : ℝ) * (2 * (((a ^ 4)⁻¹ * bC) * 2) * bR))) ≤
        projectionMixedCoefficient S cSigma (projectionGlobalGradientCoefficient S N A C1)
          bC (projectionGlobalSourceCoefficient S N) := by
    rw [← projection_mixed_coefficient_eq ha]
    gcongr
    exact hbL.trans hL
  refine BB_congr (fun f => ?_) (BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hCoef h)
  funext x
  simp only [mul_apply_eq_comp]
  rw [DfwL_apply, show DbwL S U ν f = Dbw 1 U ν f from funext (DbwL_apply S U ν f)]

/-- The mixed derivative of the clipped scalar projection has the same
fine-spacing cancellation as the global projection. -/
theorem clipped_scalar_projection_two_derivative_uniform (T : SeqDom)
    (D : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T))
    {α A : ℝ} (hα : α ≤ A) (frame : ClippedScalarFrame T D U α (dsf0 T))
    (hbond : ∀ μ z, z ∈ nearD T D →
      U μ z = (cfgX (truncD T D frame.field)).gauge frame.gauge μ z)
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
      DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD D) (DeltaS T.toDomSeq U (Wf T U))))
    (κ ν : Fin 4) {ρ c bC : ℝ} (hbC : 0 ≤ bC) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 7 / 8 * dsf0 T)
    (hεR : Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ ρ / 4)
    (hεCR : 3 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c)
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hC : BB (aB T) (dB T) (blockSiteInverse hG T D U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ ((SequenceAverages.a0 T ^ 4)⁻¹ * bC) (-4) ρ) :
    let P := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    BB (aB T) (dB T)
      (DfwL T U κ * P * DbwL T U ν : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ
      (projectionMixedCoefficient T c (Real.sqrt N * max 0 (scalarGradientCoeff T N A (dsf0 T)))
        bC (Real.sqrt N * max 0 (scalarValueCoeff T N (dsf0 T)))) (-2) (ρ / 4) := by
  dsimp only
  let a := SequenceAverages.a0 T
  let δ := dsf0 T
  let bL := Real.sqrt N * scalarGradientCoeff T N α δ
  let bR := Real.sqrt N * scalarValueCoeff T N δ
  have ha := SequenceAverages.a0_pos T
  have hδ := dsf0_pos T
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hc' : 0 ≤ T.toContSeq.c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
  have h₂ : 0 ≤ SFBounds.C2 T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    unfold SFBounds.C2 SFLocal.Ksf CTh CF Csc
    positivity
  have hGrad : scalarGradientCoeff T N α δ ≤ scalarGradientCoeff T N A δ := by
    unfold scalarGradientCoeff Cg
    gcongr <;> first | exact h₂ | unfold Csc; positivity
  have hL : bL ≤ Real.sqrt N * max 0 (scalarGradientCoeff T N A δ) :=
    mul_le_mul_of_nonneg_left (hGrad.trans (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hR : bR ≤ Real.sqrt N * max 0 (scalarValueCoeff T N δ) :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
  have hL₀ : 0 ≤ bL := by
    have h := (consts_nonneg frame.estimate).2
    dsimp only [bL, scalarGradientCoeff]
    positivity
  have hR₀ : 0 ≤ bR := by
    have h := frame.estimate.Cv_nonneg
    dsimp only [bR, scalarValueCoeff]
    positivity
  have h := clipped_scalar_projection_two_derivative_bound hG T D U frame hbond hU hcomm hK κ ν
    (by positivity : 0 ≤ (a ^ 4)⁻¹ * bC) hρ₀ hρ hεR hεCR hsum hW hC
  have heL : a ^ 2 * Real.sqrt N * (Real.sqrt N * Cg T δ (Csc T N)
      (4 * N * (T.L : ℝ) ^ 4) α) = a ^ 2 * bL := by
    dsimp only [bL, scalarGradientCoeff]
    ring
  have heR : a ^ 2 * Real.sqrt N * scalarValueCoeff T N δ = a ^ 2 * bR := by
    dsimp only [bR]
    ring
  dsimp only at h
  rw [heL, heR, projection_mixed_coefficient_eq ha] at h
  have hbound : projectionMixedCoefficient T c bL bC bR ≤
      projectionMixedCoefficient T c (Real.sqrt N * max 0 (scalarGradientCoeff T N A δ))
        bC (Real.sqrt N * max 0 (scalarValueCoeff T N δ)) := by
    unfold projectionMixedCoefficient
    gcongr
  refine BB_congr (fun f => ?_) (BB_mono (fun f y => nrmB_nonneg f y) (aB_pos T) hbound h)
  funext x
  simp only [mul_apply_eq_comp]
  rw [DfwL_apply, show DbwL T U ν f = Dbw 1 U ν f from funext (DbwL_apply T U ν f)]

end WalkLocal
end CoreLean
