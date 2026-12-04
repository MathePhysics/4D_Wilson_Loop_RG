import CoreLean.RetainedDivergenceSources
import CoreLean.PairDirichletGaugeProjection
import CoreLean.RetainedPairDiscGreenWeight

/-! The arbitrary-weight estimates for the two retained gauge
projections used in the pair-operator proposition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SmallFieldBlocks SFBounds
  PairConcrete CompressedInverse SequenceSymmetry LatticeKappa Transports
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "oneField[" f "]" => (fun _ : Unit => f)

set_option quotPrecheck false in
local notation "data[" V "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- The coefficient (1+B_{mathrm g}Lambda_R) of the projection. -/
def retainedPairProjectionValueConstant (S : SeqDom) (δ₀ B₀ : ℝ) : ℝ :=
  let E := retainedHolderNeighbourConstant S δ₀
  let Bg := retainedGlobalBoundConstant S δ₀ B₀
  1 + Bg * (8 * E * (1 + Bg))

/-- The coefficient of the Green response on Lie-valued transpose sources. -/
def retainedPairProjectionLieResponseConstant (S : SeqDom) (δ₀ B₀ Bβ B'₀ : ℝ) : ℝ :=
  let E := retainedHolderNeighbourConstant S δ₀
  let Bg := retainedGlobalBoundConstant S δ₀ B₀
  let Bh := retainedGlobalMixedHolderConstant S δ₀ B₀ B'₀
  let Bph := retainedGlobalSourceHolderConstant S δ₀ B₀ Bβ
  Bg + 80 * (S.L : ℝ)^2 * E * (Bg + Bh) * (4 * Bph + 16 * E * Bg^2)

/-- The physical projection and its transposed Green response, in
every determining-block weight of the pair-operator rate. -/
structure RetainedPairProjectionBounds {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (δ₀ CP CPG : ℝ) : Prop where
  value : ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w →
    ∀ A : Forms, piF1 hG d.ΩD A = A →
      landauValueNorm w (-1) (dirichletPcal hG d A) ≤ CP * landauFieldNorm d.U w A
  response : ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w →
    ∀ f : Forms, landauFieldNorm d.U w
      (GsD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) (dirichletPcalT hG d f)) ≤
        CPG * landauValueNorm w (-3) f

set_option maxHeartbeats 1250000 in
/-- The retained gauge projection in the same arbitrary weight as the
gauge-function estimate. -/
theorem retained_pair_projection_weighted_value {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set Torus} {U V : Config N (SequenceAverages.N0 S)} (J : Forms)
    {r β B₀ Bβ B'₀ B'β : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β β B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) :
    landauValueNorm w (-1) (dirichletPcal hG data[V,J,ΩD] A) ≤
      retainedPairProjectionValueConstant S r B₀ * landauFieldNorm V w A := by
  let d := data[V,J,ΩD]
  let Bg := retainedGlobalBoundConstant S r B₀
  let E := retainedHolderNeighbourConstant S r
  let LR := 8 * E * (1 + Bg)
  let n := landauFieldNorm V w A
  let B := D0L (aC S) V (dirichletGaugeFunction S hG d A)
  have hALie (i : Fin 4) (x : Fine) : A i x ∈ G.lieC := by
    rw [← hA]
    exact QLieC.piF1_mem hG _ A i x
  have hB : landauValueNorm w (-1) B ≤ Bg * LR * n :=
    (retained_divergence_sources_gauge hG hProp hr hB₀ hBβ hSep hSum hRM w hw hTrans hV A hALie).2.2.2
  apply landauValueNorm_le
  intro i x
  let t := landauSiteWeight w x * vectorBlockSpacing S x
  have ht : 0 ≤ t := mul_nonneg (hw.1 _).le (vectorBlockSpacing_pos S x).le
  have ha : t * ‖A i x‖ ≤ n := by
    simpa only [t, n, landauFieldNorm, neg_neg, Real.rpow_one] using
      (landauValue_sample_le w (-1) A i x).trans (le_max_left _ _ :
        landauValueNorm w (-1) A ≤ landauFieldNorm V w A)
  have hb : t * ‖B i x‖ ≤ Bg * LR * n := by
    simpa only [neg_neg, Real.rpow_one] using (landauValue_sample_le w (-1) B i x).trans hB
  rw [neg_neg, Real.rpow_one]
  change t * ‖A i x - B i x‖ ≤ _
  calc
    _ ≤ t * (‖A i x‖ + ‖B i x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht
    _ ≤ n + Bg * LR * n := by rw [mul_add]; exact add_le_add ha hb
    _ = _ := by dsimp only [retainedPairProjectionValueConstant, Bg, E, LR]; ring

set_option maxHeartbeats 1000000 in
private theorem retained_pair_projection_field_sub_le
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ p, 0 < w p)
    (f g : Forms) :
    landauFieldNorm V w (f - g) ≤ landauFieldNorm V w f + landauFieldNorm V w g := by
  have h := landauFieldNorm_smul_le V w (-1 : ℂ) g
  rw [neg_one_smul, norm_neg, norm_one, one_mul] at h
  have he : f - g = f + -g := sub_eq_add_neg f g
  rw [he]
  exact (landauFieldNorm_add_le V w (fun p => (hw p).le) f (-g)).trans
    (add_le_add le_rfl h)

private theorem retained_pair_projection_source_bound {ι : Type*} [Finite ι]
    (w : Bp S → ℝ) (σ : ℝ) (f : ι → Fine → Mat) :
    RetainedWeightedValueBound w σ f (landauValueNorm w σ f) :=
  (retained_pair_disc_weighted_value_iff w σ f _).2 (landauValue_sample_le w σ f)

private theorem retained_pair_projection_source_nonneg {ι : Type*} [Finite ι]
    (w : Bp S → ℝ) (hw : ∀ p, 0 < w p) (σ : ℝ) (f : ι → Fine → Mat) (i : ι) :
    0 ≤ landauValueNorm w σ f :=
  (mul_nonneg (mul_nonneg (hw _).le
    (Real.rpow_nonneg (vectorBlockSpacing_pos S (0 : Fine)).le _)) (norm_nonneg _)).trans
    (landauValue_sample_le w σ f i 0)

set_option maxHeartbeats 1200000 in
private theorem retained_pair_projection_plain_field {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set Torus} {V : Config N (SequenceAverages.N0 S)} {r Bg : ℝ}
    (hGlobal : RetainedGlobalGreenClaims hG ΩD V r Bg)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (f : Forms) {M : ℝ} (hM : 0 ≤ M) (hf : RetainedWeightedValueBound w (-3) f M) :
    landauFieldNorm V w
      (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) f) ≤ Bg * M := by
  let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
  have h := hGlobal.vector w hw (-3) (by norm_num) f M hM hf
  have hValue : RetainedWeightedValueBound w (-1) (F f) (Bg * M) := by
    simpa only [show (-3 : ℝ) + 2 = -1 by norm_num] using h.1
  apply max_le
  · exact landauValueNorm_le w (-1) _ ((retained_pair_disc_weighted_value_iff w (-1) _ _).1 hValue)
  · apply landauValueNorm_le
    intro i x
    have hGrad : RetainedWeightedValueBound w (-2) (vectorSignedDiff true (aC S) V i.1 (F f))
        (Bg * M) := by
      simpa only [show (-3 : ℝ) + 1 = -2 by norm_num] using h.2 i.1
    have hx := (retained_pair_disc_weighted_value_iff w (-2) _ _).1 hGrad i.2 x
    rw [vectorSignedDiff_apply] at hx
    exact hx

/-- The coefficient of the scalar-gradient response used in the
transpose estimate. -/
def retainedPairProjectionGradientConstant (S : SeqDom) (r B₀ B'₀ : ℝ) : ℝ :=
  80 * (S.L : ℝ)^2 * retainedHolderNeighbourConstant S r *
    (retainedGlobalBoundConstant S r B₀ + retainedGlobalMixedHolderConstant S r B₀ B'₀)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The transposed gauge projection followed by the physical Green
operator, on a Lie-valued weighted source. -/
theorem retained_pair_projection_weighted_lie_response {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set Torus} {V : Config N (SequenceAverages.N0 S)} (J : Forms)
    {r B₀ Bβ B'₀ : ℝ} (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hGlobal : RetainedGlobalGreenClaims hG ΩD V r (retainedGlobalBoundConstant S r B₀))
    (hHolder : RetainedGlobalHolderClaims hG ΩD V r (1 / 2) (1 / 2)
      (retainedGlobalMixedHolderConstant S r B₀ B'₀) (retainedGlobalSourceHolderConstant S r B₀ Bβ))
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hGrad : ∀ ψ : Scalars, landauFieldNorm V w
      (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) (D0L (aC S) V ψ)) ≤
        retainedPairProjectionGradientConstant S r B₀ B'₀ *
          landauLocalHolderNorm V w (1 / 2) (-2) oneField[ψ])
    (f : Forms) (hLie : ∀ i x, f i x ∈ G.lieC) :
    landauFieldNorm V w (GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
      (dirichletPcalT hG data[V,J,ΩD] f)) ≤
      retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀ * landauValueNorm w (-3) f := by
  let D := S.ef ⁻¹' ΩD
  let d := data[V,J,ΩD]
  let F := GsD S hG d.inN d.log V 1 D (aC_ne S)
  let Gp' := Gp S hG d.inN d.log V 1 D
  let P := PsD S hG d.inN d.log V 1 D
  let R := RsD S hG d.inN d.log V 1 D
  let Df := D0L (aC S) V
  let dstar := Ds1L (aC S) V f
  let t := Gp' dstar
  let M := landauValueNorm w (-3) f
  let Bg := retainedGlobalBoundConstant S r B₀
  let E := retainedHolderNeighbourConstant S r
  let Bph := retainedGlobalSourceHolderConstant S r B₀ Bβ
  let K := retainedPairProjectionGradientConstant S r B₀ B'₀
  have hBg : 0 ≤ Bg := by dsimp only [Bg, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hE : 0 ≤ E := by dsimp only [E, retainedHolderNeighbourConstant]; positivity
  have hBph : 0 ≤ Bph := by
    dsimp only [Bph, retainedGlobalSourceHolderConstant, retainedGlobalBoundConstant,
      retainedHolderNeighbourConstant, Summation.ContSeq.c1]
    positivity
  have hK : 0 ≤ K := by
    dsimp only [K, retainedPairProjectionGradientConstant, retainedGlobalMixedHolderConstant,
      retainedGlobalBoundConstant, retainedHolderNeighbourConstant, Summation.ContSeq.c1]
    positivity
  have hM : 0 ≤ M := retained_pair_projection_source_nonneg w hw.1 (-3) f 0
  have hf : RetainedWeightedValueBound w (-3) f M :=
    retained_pair_projection_source_bound w (-3) f
  have htFix : piF0 hG D t = t := (Gp_supp S hG V 1 D d.inN d.log dstar).1
  have htLie (x : Fine) : t x ∈ G.lieC := by
    rw [← htFix]
    by_cases hx : x ∈ D
    · simpa only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx] using
        proj_mem hG (t x)
    · simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]
      exact (G.lieCSubmodule hG).zero_mem
  have hTvalue : RetainedWeightedValueBound w (-2) oneField[t] (Bg * M) := by
    simpa only [show (-3 : ℝ) + 1 = -2 by norm_num] using
      hGlobal.scalarDivergence w hw (-3) (by norm_num) f M hM hLie hf
  have hTholder : landauLocalHolderNorm V w (1 / 2) (-2) oneField[t] ≤ Bph * M := by
    simpa only [show (-3 : ℝ) + 1 = -2 by norm_num] using
      hHolder.scalarSource w hw (-3) (by norm_num) (by norm_num) f M hM hLie hf
  have hPbounds := (hGlobal.scalar w hw (-2) (by norm_num) t
    (Bg * M) (mul_nonneg hBg hM) htLie hTvalue).2.2.2
  have hPholder : landauLocalHolderNorm V w (1 / 2) (-2) oneField[P t] ≤
      (4 * E * Bg^2) * M := by
    have hPB : 0 ≤ Bg * (Bg * M) := mul_nonneg hBg (mul_nonneg hBg hM)
    have h := hHolder.scalarField w hw (-2) (by norm_num) (by norm_num) (P t)
      (Bg * (Bg * M)) (Bg * (Bg * M)) hPB hPB hPbounds.1 hPbounds.2
    exact h.trans_eq (by dsimp only [E]; ring)
  have hFt : landauFieldNorm V w (F (Df t)) ≤ K * (Bph * M) :=
    (hGrad t).trans (mul_le_mul_of_nonneg_left hTholder hK)
  have hFP : landauFieldNorm V w (F (Df (P t))) ≤ K * ((4 * E * Bg^2) * M) :=
    (hGrad (P t)).trans (mul_le_mul_of_nonneg_left hPholder hK)
  have hF : landauFieldNorm V w (F f) ≤ Bg * M :=
    retained_pair_projection_plain_field hG hGlobal w hw f hM hf
  have hR : R t = t - P t := by
    change piF0 hG D t - P t = _
    rw [htFix]
  have hSplit : F (dirichletPcalT hG d f) = F f - (F (Df t) - F (Df (P t))) := by
    change F (f - Df (R t)) = _
    rw [hR, map_sub Df, map_sub F, map_sub F]
  change landauFieldNorm V w (F (dirichletPcalT hG d f)) ≤ _
  rw [hSplit]
  calc
    _ ≤ landauFieldNorm V w (F f) +
        landauFieldNorm V w (F (Df t) - F (Df (P t))) :=
      retained_pair_projection_field_sub_le V w hw.1 _ _
    _ ≤ Bg * M + (K * (Bph * M) + K * ((4 * E * Bg^2) * M)) :=
      add_le_add hF ((retained_pair_projection_field_sub_le V w hw.1 _ _).trans (add_le_add hFt hFP))
    _ ≤ Bg * M + K * ((4 * Bph + 16 * E * Bg^2) * M) := by
      have h := mul_le_mul_of_nonneg_right
        (show Bph + 4 * E * Bg^2 ≤ 4 * Bph + 16 * E * Bg^2 by
          nlinarith only [hBph, mul_nonneg hE (sq_nonneg Bg)]) hM
      have h' := mul_le_mul_of_nonneg_left h hK
      linarith only [h']
    _ = _ := by
      dsimp only [retainedPairProjectionLieResponseConstant, K, Bph, E, Bg, M,
        retainedPairProjectionGradientConstant]
      ring

private theorem retained_pair_projection_full_lie_norm {G : GaugeGroup N} (hG : G.LieInput)
    (w : Bp S → ℝ) (hw : ∀ p, 0 < w p) (f : Forms) :
    landauValueNorm w (-3) (piF1 hG Set.univ f) ≤ Real.sqrt N * landauValueNorm w (-3) f := by
  apply landauValueNorm_le
  intro i x
  have hx : x ∈ bondsOf (Set.univ : Set Fine) i := ⟨Set.mem_univ _, Set.mem_univ _⟩
  simp only [piF1, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
  let a := landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have ha : 0 ≤ a := mul_nonneg (hw _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have h : ‖piProj hG (f i x)‖ ≤ Real.sqrt N * ‖f i x‖ := calc
    _ ≤ Real.sqrt N * hs (piProj hG (f i x)) := opNorm_le_sqrt_mul_hs _
    _ ≤ Real.sqrt N * hs (f i x) :=
      mul_le_mul_of_nonneg_left (hs_proj_le hG _) (Real.sqrt_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs_le_opNorm (NeZero.pos N) _) (Real.sqrt_nonneg _)
  change a * ‖piProj hG (f i x)‖ ≤ _
  calc
    _ ≤ a * (Real.sqrt N * ‖f i x‖) := mul_le_mul_of_nonneg_left h ha
    _ = Real.sqrt N * (a * ‖f i x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (landauValue_sample_le w (-3) f i x) (Real.sqrt_nonneg _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
/-- The two projection estimates from the same physical propagator
and regularity data used in the pair-operator proposition. -/
theorem retained_pair_projection_bounds_of_propagators {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Config N (SequenceAverages.N0 S)) (X J : Forms)
    {α r B₀ Bβ B'₀ B'β : ℝ}
    (hU : IsGField G U) (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegA S.toDomSeq X α)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) :
    let V := expMul 1 X U
    let d := data[V,J,ΩD]
    (∀ μ x, V μ x ∈ G.complexified) →
    (∀ y : Bp S, VectorBlockTransports S V y 2) →
    PhysicalPropagatorBounds hG ΩD U V r (1 / 2) (1 / 2) B₀ Bβ B'₀ B'β →
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log V 1 d.ΩD (aC_ne S))) →
    RetainedPairProjectionBounds hG d r (retainedPairProjectionValueConstant S r B₀)
      (Real.sqrt N * retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀) := by
  intro V d hV hTrans hProp hK0 hKD hKG
  have hRM₂ : (S.L : ℝ)^2 ≤ RM := by nlinarith only [hRM, sq_nonneg (S.L : ℝ)]
  have hUU (μ : Fin 4) (x : Fine) : (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (hU μ x)
  have hGlobal := (retained_global_bounds hG hProp hr hB₀ hSep hSum).1
  have hHolder := retained_global_holder hG U X hUU hα hReg hProp hr (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hB₀ hBβ hB'₀ hSep hSum hRM₂
  refine ⟨fun w hw A hA => ?_, fun w hw f => ?_⟩
  · exact retained_pair_projection_weighted_value hG J hProp hr hB₀ hBβ
      hSep hSum hRM hTrans hV w hw A hA
  let C := retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀
  have hC : 0 ≤ C := by
    dsimp only [C, retainedPairProjectionLieResponseConstant, retainedHolderNeighbourConstant,
      retainedGlobalBoundConstant, retainedGlobalMixedHolderConstant,
      retainedGlobalSourceHolderConstant, Summation.ContSeq.c1]
    positivity
  let f' := piF1 hG Set.univ f
  have hF' (i : Fin 4) (x : Fine) : f' i x ∈ G.lieC :=
    QLieC.piF1_mem hG Set.univ f i x
  have hGrad := retained_divergence_sources_vector hG U X hUU hα hReg hProp
    hr (by norm_num) (by norm_num) hB₀ hB'₀ hSep hSum hRM₂ w hw
  have h := retained_pair_projection_weighted_lie_response hG J hr hB₀ hBβ hB'₀ hGlobal hHolder
    w hw (fun ψ => (hGrad 0 ψ).2) f' hF'
  have hEqual := dirichlet_G_PcalT_compress_source hG d hK0 hKD hKG hV f
  rw [hEqual] at h
  have hNorm := mul_le_mul_of_nonneg_left (retained_pair_projection_full_lie_norm hG w hw.1 f) hC
  exact h.trans (hNorm.trans_eq (by dsimp only [C]; ring))

set_option maxHeartbeats 1900000 in
/-- The two arbitrary-weight bounds at the actual supported chart
\(V = e^{i\,\mathrm{trunc}_D X}U\). -/
theorem retained_pair_projection_bounds_at_chart {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Config N (SequenceAverages.N0 S)) (X J : Forms)
    {α r B₀ Bβ B'₀ B'β : ℝ} (hU : IsGField G U) (hα : 32 * (S.L : ℝ) * α ≤ 1)
    (hr : 0 < r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) :
    let D := S.ef ⁻¹' ΩD
    let Y := truncD S D X
    let V := AverageHolo.moveC U Y
    let d := data[V,J,ΩD]
    RegA S.toDomSeq Y α →
    (∀ μ x, V μ x ∈ G.complexified) →
    (∀ y : Bp S, VectorBlockTransports S V y 2) →
    PhysicalPropagatorBounds hG ΩD U V r (1 / 2) (1 / 2) B₀ Bβ B'₀ B'β →
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG D) (DeltaAD S hG d.inN d.log V 1 D (aC_ne S))) →
    RetainedPairProjectionBounds hG d r (retainedPairProjectionValueConstant S r B₀)
      (Real.sqrt N * retainedPairProjectionLieResponseConstant S r B₀ Bβ B'₀) := by
  intro D Y V d hReg hV hTrans hProp hK0 hKD hKG
  have hMove : expMul 1 Y U = V := by
    funext μ x
    simp only [expMul, V, AverageHolo.moveC, mul_one]
  have h := retained_pair_projection_bounds_of_propagators hG ΩD U Y J (B'β := B'β) hU hα hReg
    hr hB₀ hBβ hB'₀ hSep hSum hRM
  dsimp only at h
  rw [hMove] at h
  exact h hV hTrans hProp hK0 hKD hKG

end

end CoreLean.WalkLocal