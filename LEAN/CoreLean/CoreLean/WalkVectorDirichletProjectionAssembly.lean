import CoreLean.WalkDirichletProjectionScalarMixed
import CoreLean.WalkDirichletProjectionScalarBlocks
import CoreLean.WalkVectorDirichletProjectionDirected
import CoreLean.WalkVectorDirichletProjectionUniformForward

/-! The directed projection kernels in the forward and transposed vector remainders. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldDecay SmallFieldBlocks SFBounds SFBox
  CompressedInverse SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "ScalarOp" => Module.End ℂ (Fine → Mat)
local notation "Op" => Module.End ℂ Forms
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

omit [NeZero N] in
private theorem projection_data_rate (T : SeqDom)
    (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    {b ρ σ : ℝ} (hb : 0 ≤ b) (hr : σ ≤ ρ)
    (h : BB (aB T) (dB T) A (nrmD T) (nrmD T) Finset.univ Finset.univ b (-4) ρ) :
    BB (aB T) (dB T) A (nrmD T) (nrmD T) Finset.univ Finset.univ b (-4) σ :=
  BB_rate_mono (dB_nonneg T) (nrmD_nonneg T)
    (fun y _ => mul_nonneg hb (zpow_pos (aB_pos T y) _).le) hr h

private theorem projection_scalar_sum_mono (T : SeqDom) {δ ρ c : ℝ}
    (hr : δ ≤ ρ) (h : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ * dB T y z)) ≤ c) (y : Bp T) :
    ∑ z : Bp T, Real.exp (-(ρ * dB T y z)) ≤ c :=
  (Finset.sum_le_sum fun z _ =>
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr (dB_nonneg T y z)))).trans (h y)

private theorem scalar_projection_rows_mono (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {b b' bG bL bL' ρ : ℝ} (hb : b ≤ b') (hL : bL ≤ bL')
    (h : ScalarProjectionRows hG hM hR hme heM hD U q hq b bG bL ρ) :
    ScalarProjectionRows hG hM hR hme heM hD U q hq b' bG bL' ρ := by
  intro κ ν
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h κ ν
  have hM₀ : 0 ≤ (S.L : ℝ) ^ S.mM := by positivity
  have hB := div_le_div_of_nonneg_right hb hM₀
  exact ⟨BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hB h₁,
    BB_mono (fun f y => nrmB_nonneg f y) (aB_pos S) hB h₂,
    h₃, BB_mono (fun f y => nrmB_nonneg f y) (aB_pos _) hL h₄⟩

section

variable (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM) {α A C1 C2 : ℝ} (hα : 0 ≤ α) (hαA : α ≤ A)
    (hC10 : 0 ≤ C1)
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
    (hgroup : ∀ μ x, U μ x ∈ G.complexified)
    (hcomm : ∀ f, piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (piF0 hG Set.univ f))
    (hU : ∀ μ x (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Matrix (Fin N) (Fin N) ℂ,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hcommT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ f, piF0 hG Set.univ (DeltaS T.toDomSeq U (Wf T U) f) =
        DeltaS T.toDomSeq U (Wf T U) (piF0 hG Set.univ f))
    (hεT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ) ≤ 7 / 16 * dsf0 S)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {δ c k kl : ℝ} (hδ : 0 < δ) (hδS : δ ≤ 7 / 64 * dsf0 S) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hkl : 0 ≤ kl)
    (hε : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεloc : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumS : (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      (T.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))

include hM3 hα hαA hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT
  hεT hML hδ hδS hc hk hkl hε hεloc hsumS hsumT in
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
/-- Check the global, clipped, and interior scalar projection estimates at
their exact rates before passing them to the vector comparison. -/
theorem retained_scalar_walk_projection_rows :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
    let a := SequenceAverages.a0 S
    let Cv₀ := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
    let Cv₁ := 96 * Cv₀ * S.toContSeq.c1 (7 / 16) (dsf0 S)
    let Cg₀ := Real.sqrt N * max 0 (scalarGradientCoeff S N A (dsf0 S))
    let x := projectionBlockCoefficient S N c Cv₁
    let xl := projectionBlockCoefficient S N c Cv₀
    let b := projectionDifferenceConstant S N A C1 x xl k kl δ c c
    let bG := projectionMixedCoefficient S c (projectionGlobalGradientCoefficient S N A C1)
      k (projectionGlobalSourceCoefficient S N)
    let bL := projectionMixedCoefficient S c Cg₀ kl Cv₀
    let ρ := δ / 16
    let Fg := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Ft := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dt
    IsUnit (ckern (piB S hG D) (Mop Fg (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dt) (Mop Ft (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ ((a ^ 4)⁻¹ * k) (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T Dt U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ ((a ^ 4)⁻¹ * kl) (-4) δ →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ c) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 128 * dB T y z)) ≤ c) →
    0 ≤ b ∧ 0 ≤ bG ∧ 0 ≤ bL ∧ ScalarProjectionRows hG hM hR hme heM hD U q hq b bG bL ρ := by
  classical
  dsimp only
  intro hMX hMLoc hCS hCT hSsum hTsum
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
  let a := SequenceAverages.a0 S
  let Cv₀ := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
  let Cv₁ := 96 * Cv₀ * S.toContSeq.c1 (7 / 16) (dsf0 S)
  let Cg₀ := Real.sqrt N * max 0 (scalarGradientCoeff S N A (dsf0 S))
  let x := projectionBlockCoefficient S N c Cv₁
  let xl := projectionBlockCoefficient S N c Cv₀
  let b := projectionDifferenceConstant S N A C1 x xl k kl δ c c
  let bG := projectionMixedCoefficient S c (projectionGlobalGradientCoefficient S N A C1)
    k (projectionGlobalSourceCoefficient S N)
  let bL := projectionMixedCoefficient S c Cg₀ kl Cv₀
  let I := ptsB hM hR q
  let Z := inF hM hR (q := q)
  let ρ := δ / 16
  have hδs := dsf0_pos S
  have hεS : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8 := hε
  have hεT' : 64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 := hεloc
  have hCv : scalarValueCoeff T N (dsf0 S) = scalarValueCoeff S N (dsf0 S) := by
    have hcL (V : SeqDom) : V.toContSeq.L = V.L := rfl
    simp only [scalarValueCoeff, Cv, SFBounds.C2, CTh, CF, Csc, Summation.ContSeq.c1, hcL, T, L_cubeT]
  have hCg : scalarGradientCoeff T N A (dsf0 S) = scalarGradientCoeff S N A (dsf0 S) := by
    have hcL (V : SeqDom) : V.toContSeq.L = V.L := rfl
    simp only [scalarGradientCoeff, Cg, Cd, SFBounds.C2, CTh, CF, Csc,
      Summation.ContSeq.c1, hcL, T, L_cubeT]
  obtain ⟨F, hBond⟩ := hframe q hq
  have hKL : IsUnit (ckern (piD Dt) (DeltaS T.toDomSeq U (Wf T U))) := by
    have key := hK q hq
    rw [scalarCubeOp, dite_eq_left hq] at key
    exact key
  have hCX : 0 ≤ x := by dsimp only [x, projectionBlockCoefficient]; positivity
  have hCL : 0 ≤ xl := by dsimp only [xl, projectionBlockCoefficient]; positivity
  have hBG : 0 ≤ bG := by
    have hn := scalarFirstGradientCoeff_nonneg S N A (dsf0 S) C1
    dsimp only [bG, projectionMixedCoefficient, projectionGlobalGradientCoefficient,
      projectionGlobalSourceCoefficient, Summation.ContSeq.c1]
    positivity
  have hBL : 0 ≤ bL := by dsimp only [bL, projectionMixedCoefficient, Cg₀, Cv₀]; positivity
  have hb : 0 ≤ b := projectionDifferenceConstant_nonneg S N A C1 x xl k kl δ c c
    (hα.trans hαA) hCX hCL hk hkl hδ.le hc hc
  have hSBlock := retained_projection_global_block_bound hG hM hR hme heM hD U hM3 hC10 hC1
    hC20 hC2 hsum (fun q hq => ⟨(hframe q hq).choose⟩) hK hsmall hcomm hWS hc
    (by linarith only [hεS, hδS, hδs])
    (projection_scalar_sum_mono S (by linarith only [hδS, hδs]) hSsum)
  have hSBlock' := BB_rate_mono (dB_nonneg S) (nrmD_nonneg S)
    (fun y _ => mul_nonneg (mul_nonneg (pow_nonneg (SequenceAverages.a0_pos S).le _) hCX)
      (zpow_pos (aB_pos S y) _).le) (by linarith only [hδS, hδs] : δ ≤ 7 / 32 * dsf0 S)
    (show BB (aB S) (dB S) (blockSiteOp hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ (a ^ 4 * x) 4 (7 / 32 * dsf0 S) by
      simpa only [x, Cv₁, Cv₀, ← mul_assoc] using hSBlock)
  have hTBlock := retained_projection_clipped_block_bound hG T Dt U hδs hc F
    (hcommT q hq) hKL (hWT q hq) (by linarith only [hεT', hδS, hδs])
    (projection_scalar_sum_mono T (by linarith only [hδS, hδs]) hTsum)
  have hTBlock' := BB_rate_mono (dB_nonneg T) (nrmD_nonneg T)
    (fun y _ => mul_nonneg (mul_nonneg (pow_nonneg (SequenceAverages.a0_pos S).le _) hCL)
      (zpow_pos (aB_pos T y) _).le) (by linarith only [hδS, hδs] : δ / 2 ≤ 7 / 16 * dsf0 S)
    (show BB (aB T) (dB T) (blockSiteOp hG T Dt U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ (a ^ 4 * xl) 4 (7 / 16 * dsf0 S) by
      simpa only [projectionBlockCoefficient, xl, Cv₀, hCv, T, L_cubeT, a0_cubeT] using hTBlock)
  have hI : I ⊆ Z := by
    intro y hy
    have hn : y ∈ projectionNearF hM hR q := ptsB_subset_projectionNearF hM hR q hy
    exact (projectionNearF_distance hM hR hqt hML y hn).1
  have hSplitRate : δ / 8 / 16 = δ / 128 := by ring
  have hSumSCmp (y : Bp S) : ∑ z : Bp S, Real.exp (-(δ / 8 / 16 * dB S y z)) ≤ c := by
    rw [hSplitRate]
    exact hSsum y
  have hSumTCmp (y : Bp T) : ∑ z : Bp T, Real.exp (-(δ / 8 / 16 * dB T y z)) ≤ c := by
    rw [hSplitRate]
    exact hTsum y
  have hInterior (κ ν : Fin 4) (Yo Yi : Finset (Bp S)) (hYo : Yo ⊆ Z) (hYi : Yi ⊆ Z)
      (hside : Yi ⊆ projectionNearF hM hR q ∨ Yo ⊆ projectionNearF hM hR q) :=
    block_dirichlet_projection_difference_uniform hM hR hme heM hD hG U hM3 hα hαA hC10 hC1
      hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT
      q hq hML Yo Yi hYo hYi hside κ ν (x := x) (xl := xl)
      (k := k) (kl := kl) (δ := δ) (cSigma := c) (cT := c) hCX hCL hk hkl hδ hδS hε hεloc
      hSumSCmp hsumS hsumT hMX hMLoc hSBlock' hTBlock' hCS hCT hSumTCmp
  have hGlobal (κ ν : Fin 4) :=
    block_dirichlet_projection_Dfw_Dbw_uniform hG hM hR hme heM hD U hM3 hαA hC10 hC1
      hC20 hC2 hsum hframe hK hsmall hgroup hcomm hWS hU hWT hcommT hεT
      κ ν hk (by positivity : 0 ≤ δ / 4) (by linarith only [hδS, hδs] : δ / 4 ≤ 7 / 64 * dsf0 S)
      (by linarith only [hεS, hδ]) (projection_scalar_sum_mono S (by linarith only [hδ]) hSsum)
      (projection_data_rate S _ (by positivity) (by linarith only [hδ] : δ / 4 ≤ δ / 2) hCS)
  have hLocal (κ ν : Fin 4) :=
    clipped_scalar_projection_two_derivative_uniform hG T Dt U hαA F hBond hgroup
      (hcommT q hq) hKL κ ν hkl (by positivity : 0 ≤ δ / 4)
      (by change δ / 4 ≤ 7 / 8 * dsf0 S; linarith only [hδS, hδs])
      (by linarith only [hεT', hδ]) (by linarith only [hεT', hδ])
      (projection_scalar_sum_mono T (by linarith only [hδ]) hTsum) (hWT q hq)
      (projection_data_rate T _ (by positivity : 0 ≤ (a ^ 4)⁻¹ * kl)
        (by linarith only [hδ] : δ / 4 ≤ δ) hCT)
  have hLocal' (κ ν : Fin 4) :
      BB (aB T) (dB T) (DfwL T U κ * PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dt *
        DbwL T U ν : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
        (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) ρ := by
    simpa only [ρ, show δ / 4 / 4 = δ / 16 by ring, bL, projectionMixedCoefficient, Cv₀, Cg₀,
      T, L_cubeT, dsf0_cubeT, hCg, hCv] using hLocal κ ν
  refine ⟨hb, hBG, hBL, ?_⟩
  intro κ ν
  refine ⟨?_, ?_, ?_, hLocal' κ ν⟩
  · simpa only [ρ, show δ / 16 / 4 = δ / 8 / 8 by ring] using
      hInterior κ ν Z I (fun _ h => h) hI (Or.inl (ptsB_subset_projectionNearF hM hR q))
  · simpa only [ρ, show δ / 16 / 4 = δ / 8 / 8 by ring] using
      hInterior κ ν I Z hI (fun _ h => h) (Or.inr (ptsB_subset_projectionNearF hM hR q))
  · simpa only [ρ, show δ / 4 / 4 = δ / 16 by ring] using hGlobal κ ν

include hM3 hα hαA hC10 hC1 hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT
  hεT hML hδ hδS hc hk hkl hε hεloc hsumS hsumT in
set_option linter.constructorNameAsVariable false in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2600000 in
/-- Convert the scalar projection rows into the forward, transposed, and
clipped vector projection bounds needed by the walk remainder. -/
theorem retained_vector_walk_projection_bounds :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
    let a := SequenceAverages.a0 S
    let M := (S.L : ℝ) ^ S.mM
    let L := (S.L : ℝ)
    let Cv₀ := Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))
    let Cv₁ := 96 * Cv₀ * S.toContSeq.c1 (7 / 16) (dsf0 S)
    let Cg₀ := Real.sqrt N * max 0 (scalarGradientCoeff S N A (dsf0 S))
    let x := projectionBlockCoefficient S N c Cv₁
    let xl := projectionBlockCoefficient S N c Cv₀
    let b := projectionDifferenceConstant S N A C1 x xl k kl δ c c
    let bG := projectionMixedCoefficient S c (projectionGlobalGradientCoefficient S N A C1)
      k (projectionGlobalSourceCoefficient S N)
    let bL := projectionMixedCoefficient S c Cg₀ kl Cv₀
    let ρ := δ / 16
    let K := b + (16 * L ^ 3 / ρ) *
      (bG + bL * (L ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * c))
    let Q : Op := vectorDirichletDP hG T U Dt
    let E : Op := vectorDirichletDP hG S U D - Q
    let I := ptsB hM hR q
    let Fg := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Ft := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dt
    IsUnit (ckern (piB S hG D) (Mop Fg (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    IsUnit (ckern (piB T hG Dt) (Mop Ft (Qpseq T (fun _ => True) (fun W => LogM (W : Mat)) U)
      (QpseqStar T (fun _ => True) (fun W => LogM (W : Mat)) U))) →
    BB (aB S) (dB S) (blockSiteInverse hG S D U) (nrmD S) (nrmD S)
      Finset.univ Finset.univ ((a ^ 4)⁻¹ * k) (-4) (δ / 2) →
    BB (aB T) (dB T) (blockSiteInverse hG T Dt U) (nrmD T) (nrmD T)
      Finset.univ Finset.univ ((a ^ 4)⁻¹ * kl) (-4) δ →
    (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 128 * dB S y z)) ≤ c) →
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(δ / 128 * dB T y z)) ≤ c) →
    BB (aB S) (dB S) (E * HL (blkI S I) : Op)
      (nrmB1 S) (nrmB1 S) Finset.univ I (((a ^ 2)⁻¹ * (4 * K)) / M) (-2) (δ / 64) ∧
    BB (aB S) (dB S) (HL (blkI S I) * E : Op)
      (nrmB1 S) (nrmB1 S) I Finset.univ (((a ^ 2)⁻¹ * (4 * K)) / M) (-2) (δ / 64) ∧
    BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T)
      Finset.univ Finset.univ ((a ^ 2)⁻¹ * (4 * bL)) (-2) (δ / 64) ∧
    ScalarProjectionRows hG hM hR hme heM hD U q hq (4 * K) bG (4 * bL) ρ := by
  dsimp only
  intro hMX hMLoc hCS hCT hSsum hTsum
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let Dt := scalarCubeDir (S := S) hM hR hme heM hD q
  let a := SequenceAverages.a0 S
  let ρ := δ / 16
  have hεS : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8 := hε
  have hεT' : 64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ δ / 8 := hεloc
  obtain ⟨hb, hBG, hBL, hRows⟩ :=
    retained_scalar_walk_projection_rows hG hM hR hme heM hD U hM3 hα hαA hC10 hC1
      hC20 hC2 hsum hframe hK hsmall hgroup hcomm hU hWS hWT hcommT hεT q hq hML
      hδ hδS hc hk hkl hε hεloc hsumS hsumT hMX hMLoc hCS hCT hSsum hTsum
  have hBoth := vector_dirichlet_projection_difference_bilateral_BB hG hM hR hme heM hD U q hq hML
    hb hBG hBL (show 0 < ρ by positivity) hc
    (by dsimp only [ρ]; linarith only [hεS, hδ])
    (by change 2 * _ ≤ ρ / 4; dsimp only [ρ]; linarith only [hεT', hδ])
    (projection_scalar_sum_mono T (by dsimp only [ρ]; linarith only [hδ]) hTsum)
    hRows
  have hQ := vector_dirichletDP_BB_of_scalar hG T U Dt hBL (fun κ ν => (hRows κ ν).2.2.2)
  have hRate : δ / 16 / 4 = δ / 64 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [ρ, hRate] using hBoth.1
  · simpa only [ρ, hRate] using hBoth.2
  · exact BB_rate_mono (dB_nonneg T) (fun f y => Finset.sum_nonneg fun _ _ => nrmB_nonneg _ _)
      (fun y _ => mul_nonneg (by positivity)
        (zpow_pos (aB_pos T y) _).le) (by dsimp only [ρ]; linarith only [hδ] : δ / 64 ≤ ρ) hQ
  · refine scalar_projection_rows_mono hG hM hR hme heM hD U q hq ?_ ?_ hRows
    · exact (le_add_of_nonneg_right (by positivity)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    · linarith only [hBL]

end

end WalkLocal
end CoreLean
