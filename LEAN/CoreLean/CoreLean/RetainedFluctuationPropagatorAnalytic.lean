import CoreLean.RetainedFluctuationPropagator

/-! Holomorphy of the concrete retained fluctuation projection and covariance. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  BlockFormDirichlet SFBounds PairConcrete WalkBridge BlockFormDirichlet.LayerBump
  MultiscaleAverages CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "D[" S "," Ω "]" => (SeqDom.ef S ⁻¹' Ω)

private theorem fixedLinear_analyticAt {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (T : V →ₗ[ℂ] W) {f : E → V} {p₀ : E} (hf : AnalyticAt ℂ f p₀) :
    AnalyticAt ℂ (fun p => T (f p)) p₀ :=
  (T.toContinuousLinearMap.analyticAt _).comp_of_eq hf rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Compose the fine and layer operators at finite-dimensional analytic inputs.
/-- The supported fluctuation projection and covariance are analytic
along any family on which their constituent operators are analytic. -/
theorem retainedFluctuation_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {V : E → Config N (SequenceAverages.N0 S)}
    {J : E → Forms} {p₀ : E}
    (hV : ∀ i x, AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀)
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀)
    (hR : ∀ f : Scalars, AnalyticAt ℂ (fun p => RsD S hG (fun _ => True) logM (V p) 1 D[S,ΩD] f) p₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => dirichletG1 hG ΩD (V p) (J p) A) p₀)
    (hH : ∀ ν : LayerFields, AnalyticAt ℂ (fun p => dirichletH1 hG ΩD (V p) (J p) ν) p₀) :
    (∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationProjection hG ΩD (V p) (J p) A) p₀) ∧
    (∀ A : Forms, AnalyticAt ℂ (fun p => retainedFluctuationCovariance hG ΩD (V p) (J p) A) p₀) := by
  let P₀ := piF0 hG D[S,ΩD]
  let P₁ := piF1 hG D[S,ΩD]
  let Pq := retainedLayerExtendL ΩD ∘ₗ piFun hG (retainedLayerBonds S ΩD) ∘ₗ retainedLayerRestrictL ΩD
  let Q p := retainedFluctuationQ hG ΩD (V p)
  let D p := retainedFluctuationD hG ΩD (V p)
  let Ds p := retainedFluctuationDs hG ΩD (V p)
  let R p := RsD S hG (fun _ => True) logM (V p) 1 D[S,ΩD]
  let F p := dirichletG1 hG ΩD (V p) (J p)
  let H p := dirichletH1 hG ΩD (V p) (J p)
  have hQ' {A : E → Forms} (hA : AnalyticAt ℂ A p₀) :
      AnalyticAt ℂ (fun p => Q p (A p)) p₀ := by
    have h := analyticAt_linearMap_apply hQ (fixedLinear_analyticAt P₁ hA)
    have hOut := fixedLinear_analyticAt Pq h
    simpa only [Q, Pq, retainedFluctuationQ, LinearMap.comp_apply] using hOut
  have hD' {f : E → Scalars} (hf : AnalyticAt ℂ f p₀) :
      AnalyticAt ℂ (fun p => D p (f p)) p₀ := by
    have h := D0L_background_analyticAt (S := S) hV (fixedLinear_analyticAt P₀ hf)
    have hOut := fixedLinear_analyticAt P₁ h
    simpa only [D, P₀, P₁, retainedFluctuationD, LinearMap.comp_apply] using hOut
  have hDs' {A : E → Forms} (hA : AnalyticAt ℂ A p₀) :
      AnalyticAt ℂ (fun p => Ds p (A p)) p₀ := by
    have h := Ds1L_background_analyticAt (S := S) hV (fixedLinear_analyticAt P₁ hA)
    have hOut := fixedLinear_analyticAt P₀ h
    simpa only [Ds, P₀, P₁, retainedFluctuationDs, LinearMap.comp_apply] using hOut
  have hHQ {A : E → Forms} (hA : AnalyticAt ℂ A p₀) :
      AnalyticAt ℂ (fun p => H p (Q p (A p))) p₀ :=
    analyticAt_linearMap_apply hH (hQ' hA)
  have hFDRDs {A : E → Forms} (hA : AnalyticAt ℂ A p₀) :
      AnalyticAt ℂ (fun p => F p (D p (R p (Ds p (A p))))) p₀ :=
    analyticAt_linearMap_apply hF (hD' (analyticAt_linearMap_apply hR (hDs' hA)))
  constructor
  · intro A
    have hA : AnalyticAt ℂ (fun _ : E => A) p₀ := analyticAt_const
    have h := ((fixedLinear_analyticAt P₁ hA).sub (hHQ hA)).sub (hFDRDs hA)
    exact h.congr (Filter.Eventually.of_forall fun p => rfl)
  · intro A
    have h := ((hF A).sub (hFDRDs (hF A))).sub (hHQ (hF A))
    exact h.congr (Filter.Eventually.of_forall fun p => rfl)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
-- Align the background cutoffs of the scalar, average and pair analytic theorems.
/-- The holomorphy assertion of clause (i) under the wide-chart
smallness and invertibility hypotheses of the corrected operators. -/
theorem retainedFluctuation_analyticAt_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ m : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ a_sf ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
          WideDom S D[S,ΩD] →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U →
            S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
          ∀ (X : Form1 N (SequenceAverages.N0 S)),
            (∀ i x, x ∈ nearD S D[S,ΩD] → X i x ∈ G.lieC) →
          ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S D[S,ΩD]) U X α₁ →
            (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
          ∀ J : Form1 N (SequenceAverages.N0 S),
          let FineForms := Form1 N (SequenceAverages.N0 S)
          let V (p : FineForms × FineForms) := AverageHolo.moveC U (truncD S D[S,ΩD] p.1)
          let p₀ := (X, J)
          let d : Data S N := ⟨fun _ => True, logM, V p₀, J, 1, D[S,ΩD]⟩
          let P := piF1 hG D[S,ΩD]
          let Y (F : Module.End ℂ FineForms) := kerLin (ι := retainedLayerBonds S ΩD)
            (V := lieCE hG) (retainedLayerGreenKernel hG (V p₀) F (ΩD := ΩD))
          IsUnit (ckern P (DeltaAD S hG d.inN logM (V p₀) 1 d.ΩD (aC_ne S) -
            dirichletDeltaPi S hG d)) →
          IsUnit (Y (dirichletGpi S hG d)) →
          IsUnit (ckern P (dirichletG1Operator hG ΩD (V p₀) J)) →
          IsUnit (Y (dirichletG1 hG ΩD (V p₀) J)) →
          (∀ A : FineForms, AnalyticAt ℂ
            (fun p => retainedFluctuationProjection hG ΩD (V p) p.2 A) p₀) ∧
          (∀ A : FineForms, AnalyticAt ℂ
            (fun p => retainedFluctuationCovariance hG ΩD (V p) p.2 A) p₀) := by
  obtain ⟨mS, aS, haS, haSsf, hScalar⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨mF, aF, haF, _, hFine⟩ :=
    dirichlet_corrected_background_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨aQ, haQ, hAverage⟩ := Qseq_analyticAt_of_wide_regular G hGc L hL
  refine ⟨max mS mF, min aS (min aF aQ), lt_min haS (lt_min haF haQ),
    (min_le_left _ _).trans haSsf, ?_⟩
  intro S hSL hm hR hSize hn ΩD hGrid hWide U α₀ hα₀ hU hReg X hXlie α₁ hα₁ hX hSmall J
    FineForms V p₀ d P Y hπ hYπ h₁ hY₁
  have hSmallS := hSmall.trans (min_le_left _ _)
  have hSmallF := (hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hSmallQ := (hSmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hs := hScalar S hSL ((le_max_left _ _).trans hm) hR hSize ΩD hGrid hWide U α₀ hα₀ hU hReg
    X hXlie α₁ hα₁ hX hSmallS
  have hf := hFine S hSL ((le_max_right _ _).trans hm) hR hSize hn ΩD hGrid hWide U α₀ hα₀ hU hReg
    X hXlie α₁ hα₁ hX hSmallF J hπ hYπ h₁ hY₁
  have hq := hAverage S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmallQ
  have hFst : AnalyticAt ℂ (Prod.fst : FineForms × FineForms → FineForms) (X, J) := analyticAt_fst
  have hV (i x) : AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ := by
    have h := (truncated_moveC_analyticAt S D[S,ΩD] U X i x).comp hFst
    exact h
  have hQ (A : FineForms) : AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀ := by
    have h := (hq A).comp hFst
    exact h
  have hR' (f : Form0 N (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun p => RsD S hG (fun _ => True) logM (V p) 1 D[S,ΩD] f) p₀ := by
    have h := (hs.2.2.2.1 f).comp hFst
    exact h
  exact retainedFluctuation_analyticAt hG ΩD (V := V) (J := Prod.snd)
    hV hQ hR' hf.2.2.1 hf.2.2.2

end

end CoreLean.WalkLocal
