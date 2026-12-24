module

public import CoreLean.RetainedCriticalReferenceCorrection
public import CoreLean.RetainedCriticalSliceConvexity
public import CoreLean.RetainedCriticalRadii

@[expose] public section

/-! Assemble the critical configurations from the common physical
divergence-form pair and the two quantitative radii. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet CompressedInverse SFBounds Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "P[" hG "]" => piF1 hG (S.ef ⁻¹' Ω)
local notation "𝑣[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A
local notation "𝑛₃[" A "]" => landauValueNorm (fun _ => 1) (-3) A
set_option quotPrecheck false in
local notation "Δₐ[" hG ", " U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)

private theorem critical_remainder_continuous (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ δ r₃ C₂ C₃ C_Q C_K : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hB : 1 ≤ d.B)
    (hR : RetainedConstraintRemainderAt Ω U δ d.c₄ r₃ C₂ C₃ C_Q C_K) (A : Forms)
    (hA : 𝑣[A] < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B / 4) :
    ContinuousAt (retainedConstraintRemainder Ω U) A := by
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hr : retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B ≤ d.c₄ / (2 * S.L * (1 + d.B)) :=
    min_le_left _ _
  have hV : 0 ≤ 𝑣[A] := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  have hA' : 𝑣[A] < d.c₄ / (2 * S.L * (1 + d.B)) := by
    linarith only [hA,hr,hV]
  have hsp := (lt_div_iff₀ (by positivity : 0 < 2 * (S.L : ℝ) * (1 + d.B))).1 hA'
  have hOne : (S.L : ℝ) ≤ 2 * S.L * (1 + d.B) := by
    nlinarith only [hB,hL, mul_nonneg hL.le (show 0 ≤ d.B by linarith only [hB])]
  exact (hR.analytic A ((mul_le_mul_of_nonneg_right hOne hV).trans_lt (by rwa [mul_comm]))).continuousAt

/-- The three critical-configuration conclusions at the selected
physical pair, under the common two-radius estimates. -/
theorem retained_critical_configurations_of_pair (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B C K q ρ t β η a a₅ a₅₀ c_ap C_ap δ r₃ C₂ C₃ C_Q C_K Bd₀ B₁ δ₁ cb CJ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B C)
    (hDb : d.B = B) (hOneB : 1 ≤ B) (hC : 1 ≤ C) (hK : 1 ≤ K) (hq : 0 ≤ q)
    (ha₄ : 0 < a₄) (hα : 0 ≤ α₀) (hα₅ : α₀ ≤ a₅) (ha₅ : a₅ ≤ a₅₀) (hαη : α₀ ≤ η)
    (hEst : RetainedCriticalSolutionEstimates d (K * α₀))
    (hc₄ : 0 < d.c₄)
    (hR : RetainedConstraintRemainderAt Ω U δ d.c₄ r₃ C₂ C₃ C_Q C_K)
    (hCharts : RetainedCriticalChartsAt S G U t) (hNear : RetainedCriticalNearbyChartAt S G U t)
    (hInv : RetainedPropagatorInvertible hG Ω U) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQ : ∀ A : Forms, P[hG] A = A → ∀ c : retainedLayerBonds S Ω, Q[U] A c.val ∈ G.lieC)
    (hQbound : ∀ A : Forms, retainedLinearisingLayerNorm Ω (fun _ => 1) (retainedLinearisingAverage Ω U A) ≤ q * 𝑣[A])
    (hβ : 0 ≤ β) (hβc : β ≤ c_ap) (hβs : (S.L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14)
    (hCJ : 0 ≤ CJ) (hBd₀ : 0 ≤ Bd₀) :
    let J := current (aC S) hG U
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let C₅ := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
    let F := cinv P[hG] Δₐ[hG, U]
    let F₁ := dirichletG1 hG Ω U J
    let T := dirichletGcOperator hG Ω U J
    let A₁ := C * K
    let B₅ := A₁ + 2 * aprioriRegionalCoefficient S.L N Bd₀ 1 * ((1 + CJ) * (1 + 10 * A₁) + A₁)
    let H := retainedLinearisingHpi hG Ω U J
    CriticalRadii B C K q C₅ r t a₄ β η a ρ a₅₀ →
    0 ≤ C₅ →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F (ΩD := Ω))) →
    IsUnit (ckern P[hG] T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P[hG] T) (ΩD := Ω))) →
    IsUnit (ckern P[hG] (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F₁ (ΩD := Ω))) →
    RetainedLandauCurrentClauses hG Ω U J →
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotential hG Ω U J d.D A.val) →
    RetainedFluctuationClaims hG Ω U 0 J B₁ δ₁ →
    (∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie) →
    (∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, retainedCriticalLiftOne hG U ν i x ∈ G.lie) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑣[A] < r →
      ∀ i x, retainedCriticalTransform d A i x ∈ G.lie) →
    (0 < S.k → RetainedLandauCorrectionWithResidualAt S hG Ω U S.k c_ap C_ap
      (admissibilityRemainder (S.truncate S.k) U) (RetainedGauge.Admissible (S.truncate S.k) .mean U)) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → 𝑛[U, A] ≤ η → 𝑣[A] < t →
      let V := AverageHolo.moveC U (aC S • A)
      let W := constraintChartMove S U A
      (CriticalField S hG V → StationaryInDataFibre S G W) ∧
      (IsLocalMinOn (fun W' : Cfg => (action W').re) (DataFibre S G (layerData S W)) W → CriticalField S hG V)) →
    (∀ (A : Forms) (σ : ℝ), 0 ≤ σ → σ ≤ η → 𝑛[U, A] ≤ σ → (∀ i x, A i x ∈ G.lie) →
      retainedFunctionalGauge hG Ω U A = 0 → CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      𝑛[U, A] + 𝑛₃[Ds2 (aC S) U (D1 (aC S) U A)] + 𝑛₃[fun i => Lap (aC S) U (A i)] ≤
        σ + 2 * aprioriRegionalCoefficient S.L N Bd₀ 1 * ((1 + CJ) * (α₀ + 10 * σ) + σ)) →
    RetainedCriticalSliceMinimumAt d →
    RetainedCriticalConfigurationsConclusion d a₅ B₅ := by
  intro J r C₅ F F₁ T A₁ B₅ H hRad hC₅ hLF hUT hLT hF₁ hL₁ hCurrent hPot hFluct hH hH₁ hTR hCorr
    hMoved hThree hMin
  have hKH : retainedFunctionalGauge hG Ω U ∘ₗ H = 0 :=
    LinearMap.ext fun ν => retainedFunctional_Hpi_gauge hG Ω U J hCurrent rfl ν
  have hConverse := retained_critical_converse_at hG U d hCharts (zero_le_one.trans hOneB) hq hRad.a_pos.le
    hRad.converse_ray hRad.chart hRad.converse_ball hRad.linearising_ball hRad.converse_lift
    hH hKH hQreal hQ hQbound
    (fun A hA hAv => hTR A hA (hAv.trans_le hRad.linearising_ball))
    hC₅ hInv hCurrent hPot hInv.2.2 hLF hUT hLT
    (fun A hA hAn hAv hCrit => (hMoved A hA (hAn.trans hRad.converse_move) hAv).1 hCrit)
  have hMove := retained_critical_moved_zero U
  have hFlAlg := hFluct.2.1
  dsimp only at hFlAlg
  rw [hMove] at hFlAlg
  have hAlg := hFlAlg rfl
  have hQcov : retainedFluctuationQ hG Ω U ∘ₗ retainedFluctuationCovariance hG Ω U J = 0 := by
    rw [hAlg.2.2.2.2.2.2.2.1, ← LinearMap.comp_assoc, hAlg.2.2.2.1, LinearMap.zero_comp]
  have hZero (hCrit : CriticalField S hG U) :
      retainedFluctuationCovariance hG Ω U J J = 0 ∧ retainedSecondProjectedGreen hG Ω U J J = 0 ∧
        retainedCriticalSolution d 0 = 0 := by
    have hZeroSource := retained_critical_projected_sources_zero hG U hCrit hRM hInv hQreal hQ hUT hLT hF₁ hL₁ hQcov
    exact ⟨hZeroSource.1, hZeroSource.2, retained_critical_solution_zero d ha₄.le hZeroSource.2 hPot.2.2.2.1⟩
  refine retained_critical_configurations_at hG U d (ha₅.trans hRad.a5_le) ?_ hConverse hZero
  intro b hb hb₅ A
  let nb := retainedLinearisingLayerNorm Ω (fun _ => 1) b
  let s := α₀ + nb
  let σ := A₁ * s
  have hnb : 0 ≤ nb := retainedLinearisingLayerNorm_nonneg Ω _ (fun _ => zero_le_one) b
  obtain ⟨hLift, hFix, hCentre, hSol, hBound⟩ := hRad.estimates α₀ nb hα (hα₅.trans ha₅) hnb (hb₅.trans ha₅)
  have hσ : 0 ≤ σ := by unfold σ A₁ s; positivity
  have hAn : 𝑛[U, A] ≤ σ := by
    have hbC : ∀ c, b c ∈ G.lieC := fun c => G.lie_subset_lieC (hb c)
    have h := (hEst.reconstruction b hbC (hDb.symm ▸ hLift)).2
    refine h.trans ?_
    unfold σ A₁ s
    rw [mul_assoc C K, mul_add K α₀ nb]
    exact mul_le_mul_of_nonneg_left (add_le_add_right (le_mul_of_one_le_left hnb hK) _) (by positivity)
  have hAv : 𝑣[A] < min t (r / 4) := (le_max_left _ _).trans_lt
    ((hEst.reconstruction b (fun c => G.lie_subset_lieC (hb c)) (hDb.symm ▸ hLift)).2.trans_lt
      (hSol.trans_le (min_le_right _ _)))
  have hCont : ContinuousAt (retainedConstraintRemainder Ω U) A :=
    critical_remainder_continuous hG U d (hDb.symm ▸ hOneB) hR A (hAv.trans_le (min_le_right _ _))
  obtain ⟨hReal, hGauge, hX, hCrit⟩ := retained_critical_first_solution_at hG U d hEst hCharts hNear hH hH₁ hKH
    hCorr hβ hβc hβs (zero_le_one.trans hC)
    (fun B hB hBv => hTR B hB (hBv.trans_le hRad.linearising_ball)) hMin b hb hLift (hDb.symm ▸ hLift)
    hFix hCentre hSol hCont (fun hReal =>
      (hMoved A hReal (hAn.trans (hBound.trans (min_le_right _ _))) (hAv.trans_le (min_le_left _ _))).2)
  refine ⟨hReal, hGauge, hX, hCrit, hAn.trans (hBound.trans (min_le_left _ _)), ?_⟩
  have hNorm := hThree A σ hσ (hBound.trans (min_le_right _ _)) hAn hReal hGauge hCrit
  apply hNorm.trans
  have hCreg : 0 ≤ aprioriRegionalCoefficient S.L N Bd₀ 1 := (by
    unfold aprioriRegionalCoefficient
    exact zero_le_one.trans (le_max_left _ _))
  have hSα : α₀ ≤ s := le_add_of_nonneg_right hnb
  have hArg : α₀ + 10 * σ ≤ (1 + 10 * A₁) * s := by
    unfold σ
    linarith only [hSα]
  calc
    _ ≤ σ + 2 * aprioriRegionalCoefficient S.L N Bd₀ 1 * ((1 + CJ) * ((1 + 10 * A₁) * s) + σ) := by
      gcongr
    _ = _ := by unfold σ B₅ s; ring

end

end CoreLean.WalkLocal
