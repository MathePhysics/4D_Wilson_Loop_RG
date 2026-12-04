import CoreLean.RetainedLandauOperatorsRoughCutoff
import CoreLean.RetainedFluctuationPropagatorUniformConstant

/-! Signed Hölder control of the correction differences at bounded tensor sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The same determining-cutoff coefficient bounds both corrected differences. -/
def retainedLandauRoughGradientConstant (L N : ℕ)
    (r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ : ℝ) : ℝ :=
  let K := retainedLandauRoughCutoffConstants L N ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂
  let A := retainedLandauRoughSourceConstant L N ρ B₀ Dβ D'₀ c C C₂ α γ
  let B := retainedFluctuationC5Coefficient L N ρ (r / 64) α C B₀ Bβ B'β c γ 1 CQ
  (K.1 + K.2) * ((L : ℝ)^2 * Real.exp (ρ * (4 * L + 2)) * Real.sqrt N) + B * A

theorem retainedLandauRoughGradientConstant_nonneg (L N : ℕ)
    {r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ : ℝ}
    (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β) (hDβ : 0 ≤ Dβ) (hD'₀ : 0 ≤ D'₀)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hCQ : 0 ≤ CQ) (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    0 ≤ retainedLandauRoughGradientConstant L N r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ := by
  have hA := retainedLandauRoughSourceConstant_nonneg L N (ρ := ρ) hB₀ hDβ hD'₀ hc hC hC₂ hα hγ
  dsimp only [retainedLandauRoughGradientConstant, retainedLandauRoughCutoffConstants,
    retainedFluctuationC5Coefficient]
  positivity

theorem retainedLandauRoughGradientConstant_mono (L N : ℕ)
    {r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ a g : ℝ}
    (hρ : 0 ≤ ρ) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hDβ : 0 ≤ Dβ) (hD'₀ : 0 ≤ D'₀) (hc : 0 ≤ c) (hC : 0 ≤ C) (hC₂ : 0 ≤ C₂) (hCQ : 0 ≤ CQ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hαa : α ≤ a) (hγg : γ ≤ g) :
    retainedLandauRoughGradientConstant L N r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ ≤
      retainedLandauRoughGradientConstant L N r ρ B₀ Bβ B'β Dβ D'₀ c C a g C₂ CQ := by
  have ha := hα.trans hαa
  have hg := hγ.trans hγg
  have hA := retainedLandauRoughSourceConstant_nonneg L N (ρ := ρ) hB₀ hDβ hD'₀ hc hC hC₂ hα hγ
  have hAA := retainedLandauRoughSourceConstant_mono L N (ρ := ρ)
    hB₀ hDβ hD'₀ hc hC hC₂ hα hγ hαa hγg
  dsimp only [retainedLandauRoughGradientConstant, retainedLandauRoughCutoffConstants,
    retainedFluctuationC5Coefficient]
  gcongr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
-- The resolvent splits the input into its rough part and its controlled difference.
/-- Both corrected differences gain one signed gradient in the weighted
determining-cutoff Hölder norm at a bounded enlarged-block tensor source. -/
theorem retained_landau_rough_gradient_on_enlarged_block {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε ε' B₀ Bβ B'₀ B'β Dβ D'₀ D'β c C M α γ C₂ rPair θ Bfine Clayer BH CQ : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hAux : PhysicalPropagatorBounds hG ΩD U V r β₀ ε' B₀ Dβ D'₀ D'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8)
    (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hTrans : ∀ p : Bp S, VectorBlockTransports S V p C)
    (hC : 1 ≤ C) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β)
    (hDβ : 0 ≤ Dβ) (hD'₀ : 0 ≤ D'₀)
    (hβ : 0 ≤ β) (hβε : β + ε ≤ ε') (hε : 0 ≤ ε) (hε' : ε' ≤ β₀) (hβ₀ : β₀ ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hV : ∀ i x, V i x ∈ G.complexified) (base : Bp S)
    (J : Forms) (hγ : 0 ≤ γ) (hJ : ∀ i x, J i x ∈ G.lieC)
    (hJw : ∀ (p : Bp S) i x, x ∈ block[p] → spacing[p]^3 * ‖J i x‖ ≤ γ)
    (k : Tensor) (hM : 0 ≤ M) (hk : ∀ ν i x, ‖k ν i x‖ ≤ M)
    (hSupp : ∀ ν i z, aB S base ≤ (Blocks.dinf z base.1 : ℝ) → k ν i z = 0)
    (dsgn : Bool) (hρPair : ρ ≤ rPair)
    (hPair : RetainedLandauWeightedPairData hG ΩD V J rPair θ Bfine Clayer BH CQ)
    (hC₂ : 0 ≤ C₂) (hCQ : 0 ≤ CQ)
    (hQuad : ∀ (W : Forms) (K : ℝ), 0 ≤ K →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖W i x‖ ≤ K) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J W i x‖ ≤ C₂ * K) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let f := physicalVectorDivergence dsgn (aC S) V k
    let K := retainedLandauRoughGradientConstant S.L N r ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂ CQ
    ∀ (y : Bp S) (b : Bool) (i κ : Fin 4),
      let cut (W : Forms) := wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
        (vectorSignedDiff b (aC S) V κ W i)
      cut (dirichletGpi S hG d f - F f) ≤ spacing[y]^(-2 : ℝ) * (K * spacing[base]^2 * M) ∧
        cut (dirichletG1 hG ΩD V J f - F f) ≤ spacing[y]^(-2 : ℝ) * (K * spacing[base]^2 * M) := by
  intro F d f K y b i κ cut
  let k' := fun ν => piF1 hG Set.univ (k ν)
  let Cπ := dirichletDeltaPi S hG d
  let Cquad := dirichletDelta2pi hG ΩD V J
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let Q := retainedLandauRoughCutoffConstants S.L N ρ B₀ Bβ B'β Dβ D'₀ c C α γ C₂
  let A := retainedLandauRoughSourceConstant S.L N ρ B₀ Dβ D'₀ c C C₂ α γ
  let B := retainedFluctuationC5Coefficient S.L N ρ (r / 64) α C B₀ Bβ B'β c γ 1 CQ
  let W := (S.L : ℝ)^2 * Real.exp (ρ * (4 * S.L + 2)) * spacing[base]^2 * (Real.sqrt N * M)
  let s := spacing[y]^(-2 : ℝ)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hs : 0 ≤ s := Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hC' : 0 ≤ C := zero_le_one.trans hC
  have hQ : 0 ≤ Q.2 := by dsimp only [Q, retainedLandauRoughCutoffConstants]; positivity
  have hB : 0 ≤ B := by dsimp only [B, retainedFluctuationC5Coefficient]; positivity
  have hRM' : (S.L : ℝ) ≤ RM := by
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hL, hRM]
  obtain ⟨hLie, hSize, hSupport⟩ := retained_landau_project_tensor_bounds hG base k hk hSupp
  have hWeight := retained_landau_rough_tensor_source_weight base k' hρ (mul_nonneg (Real.sqrt_nonneg _) hM)
    hRM' hSize hSupport
  have hBase : F (physicalVectorDivergence dsgn (aC S) V k') = F f :=
    retained_landau_cinv_divergence_compress hG _ V hV (DeltaAD S hG (fun _ => True) logM V 1
      (S.ef ⁻¹' ΩD) (aC_ne S)) dsgn k
  have hβaux := hβε.trans hε'
  obtain ⟨hCutπ, hCut₂⟩ := retained_landau_rough_cutoffs_on_weighted_source hG hProp hAux
    hPair.units hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'β hDβ hD'₀
    hβ hβε hε hε' hβ₀ hWide hU X hα hαs hReg hMove hV base J hγ hJ hJw k' hW hLie hWeight
    dsgn hC₂ hQuad y b i κ
  have hRoughπ : cut (F (Cπ (F f))) ≤ s * (Q.1 * W) := by rw [hBase] at hCutπ; exact hCutπ
  have hRough₂ : cut (F (Cquad (F f))) ≤ s * (Q.2 * W) := by rw [hBase] at hCut₂; exact hCut₂
  have hAdd (E₁ E₂ : Forms) : cut (E₁ + E₂) ≤ cut E₁ + cut E₂ := by
    dsimp only [cut]
    rw [map_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_add_le V y β _ _ _) (Real.exp_pos _).le
  have hε'₀ : 0 ≤ ε' := (add_nonneg hβ hε).trans hβε
  obtain ⟨hNormπ, hNorm₁⟩ := retained_landau_rough_differences_on_enlarged_block hG hAux hPair.units
    hr hρ hρr hScale hSum hRM hTrans hC hB₀ hDβ hD'₀ hε'₀ hε' (hε'.trans hβ₀)
    hWide hU X hα hαs hReg hMove hV base J hγ hJ hJw k hM hk hSupp dsgn hρPair hPair hC₂ hQuad
  have hRegular (E : Forms) (hE : P E = E) :
      cut (F (Cπ E)) + cut (F (Cquad E)) ≤ s * B * dirichletWeightedFieldNorm V ρ base E := by
    let t := Real.log S.L / RM
    let B' := retainedFluctuationC5Coefficient S.L N ρ t α C B₀ Bβ B'β c γ 1 CQ
    have ht : 0 ≤ t := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
    have ht' : t ≤ r / 64 := by
      apply (div_le_iff₀ S.RMS_pos).2
      linarith only [hScale]
    have hB' := retainedFluctuation_C5_coefficient_mono S.L N hρ ht ht' hα le_rfl hC'
      hB₀ hBβ hB'β hc hγ le_rfl (by norm_num : (0 : ℝ) ≤ 1) hCQ
    obtain ⟨hEπ, hE₂⟩ := retainedFluctuation_regular_corrections_cutoff_signed hG hProp hPair.units
      hr hρ hρr hScale hSum hRM hTrans hC hB₀ hBβ hB'β hε hβ hβaux (hβaux.trans hβ₀)
      hWide hU X hα hαs hReg hMove J hγ hCQ hV hJ hJw base
      (hPair.quadraticInput ρ hρ hρPair base) E hE y b i κ
    let H := ((S.L : ℝ) ^ (4 : ℝ) * c) * (Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) * Real.sqrt N
    let normE := dirichletWeightedFieldNorm V ρ base E
    have hH : 0 ≤ H := by dsimp only [H]; positivity
    have hn : 0 ≤ normE := dirichletWeightedFieldNorm_nonneg V ρ base E
    calc
      _ ≤ _ := add_le_add hEπ hE₂
      _ = s * (B' - H) * normE := by dsimp only [s, B', H, retainedFluctuationC5Coefficient]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sub_le_self _ hH).trans hB') hs) hn
  have hCommon : s * ((Q.1 + Q.2) * W) + s * B * (A * spacing[base]^2 * M) =
      s * (K * spacing[base]^2 * M) := by dsimp only [K, retainedLandauRoughGradientConstant, Q, A, B, W]; ring
  have hRoughBoundπ : cut (F (Cπ (F f))) ≤ s * ((Q.1 + Q.2) * W) :=
    hRoughπ.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hQ) hW) hs)
  have hRoughBound₁ : cut (F ((Cπ + Cquad) (F f))) ≤ s * ((Q.1 + Q.2) * W) := by
    rw [LinearMap.add_apply, map_add F]
    exact (hAdd _ _).trans ((add_le_add hRoughπ hRough₂).trans_eq (by ring))
  have hCut_nonneg (E : Forms) : 0 ≤ cut E := by
    dsimp only [cut, scalarCutoffNorm]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg Transports.holderNorm_nonneg (norm_nonneg _))
  have hπ := retained_landau_rough_difference_cutoff hG ΩD V Cπ f y base ρ β
    (s * ((Q.1 + Q.2) * W)) (s * B) b i κ hPair.units hPair.firstUnit hRoughBoundπ fun E hE =>
      (le_add_of_nonneg_right (hCut_nonneg _)).trans (hRegular E hE)
  have h₁ := retained_landau_rough_difference_cutoff hG ΩD V (Cπ + Cquad) f y base ρ β
    (s * ((Q.1 + Q.2) * W)) (s * B) b i κ hPair.units hPair.fullUnit hRoughBound₁ fun E hE => by
      rw [LinearMap.add_apply, map_add F]
      exact (hAdd _ _).trans (hRegular E hE)
  have hScaleB : 0 ≤ s * B := mul_nonneg hs hB
  exact ⟨hπ.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hNormπ hScaleB)).trans_eq hCommon),
    h₁.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hNorm₁ hScaleB)).trans_eq hCommon)⟩

end

end CoreLean.WalkLocal
