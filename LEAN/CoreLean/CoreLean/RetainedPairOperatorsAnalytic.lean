import CoreLean.PairDirichletSecondOperators
import CoreLean.PropagatorsCorTheorem

/-! Joint analyticity of the physical operators at a retained pair. -/
namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFAnalytic CompressedInverse BlockFormDirichlet BlockFormDirichlet.LayerBump
  WalkBridge MultiscaleAverages
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "layerUnit[" hG "," ΩD "," V "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG V F (ΩD := ΩD)))

/-- Analyticity of the two averaging coefficients in the physical
background variable on the retained Dirichlet chart. -/
structure RetainedPairAverageAnalytic (ΩD : Set Torus) (U : Cfg) (X : Forms) : Prop where
  average : ∀ A : Forms, AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM
    (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) A) X
  quadratic : ∀ A B : Forms, AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM
    (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) A B) X

/-- The seven analytic assertions in part (i) at the exact pair chart. -/
def RetainedPairOperatorsAnalytic {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X J : Forms) : Prop :=
  let D := S.ef ⁻¹' ΩD
  let V (A : Forms) := AverageHolo.moveC U (truncD S D A)
  let d (q : Forms × Forms) : Data S N := ⟨fun _ => True, logM, V q.1, q.2, 1, D⟩
  let q₀ := (X, J)
  (∀ A : Forms,
    AnalyticAt ℂ (fun q => dirichletGpi S hG (d q) A) q₀ ∧
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletDelta2 hG ΩD (V q.1) q.2 A) q₀ ∧
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletG1 hG ΩD (V q.1) q.2 A) q₀ ∧
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletGc hG ΩD (V q.1) q.2 A) q₀) ∧
  (∀ ν : retainedLayerBonds S ΩD → Mat,
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletHpi hG ΩD (V q.1) q.2 (extendLayerData S ν)) q₀ ∧
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletH1 hG ΩD (V q.1) q.2 (extendLayerData S ν)) q₀ ∧
    AnalyticAt ℂ (fun q : Forms × Forms => dirichletH0 hG ΩD (V q.1) (extendLayerData S ν)) q₀)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
/-- The seven physical pair operators are jointly analytic wherever the
specified fine and layer inverses exist. The uncorrected propagator and
the averaging coefficients are taken on the same retained chart. -/
theorem retained_pair_operators_analytic {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (hProp : RetainedPropagatorAnalyticity hG ΩD U X) (hAverage : RetainedPairAverageAnalytic ΩD U X) :
    let D := S.ef ⁻¹' ΩD
    let V := AverageHolo.moveC U (truncD S D X)
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, D⟩
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let Δπ := dirichletDeltaPi S hG d
    let Δ₂ := dirichletDelta2 hG ΩD V J
    let Δ₂π := dirichletDelta2pi hG ΩD V J
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let Fπ := dirichletGpi S hG d
    let F₁ := dirichletG1 hG ΩD V J
    IsUnit (ckern P (T - Δπ)) →
    IsUnit (ckern P (T - (Δπ + Δ₂π))) →
    IsUnit (ckern P (T - Δ₂)) →
    layerUnit[hG,ΩD,V,F] → layerUnit[hG,ΩD,V,Fπ] → layerUnit[hG,ΩD,V,F₁] →
    RetainedPairOperatorsAnalytic hG ΩD U X J := by
  intro D V₀ d P T Δπ Δ₂ Δ₂π F Fπ F₁ hπ h₁ hc hLayer hLayerπ hLayer₁
  let V (p : Forms × Forms) := AverageHolo.moveC U (truncD S D p.1)
  let p₀ := (X, J)
  have hFst : AnalyticAt ℂ (Prod.fst : Forms × Forms → Forms) p₀ := analyticAt_fst
  have hJ : AnalyticAt ℂ (Prod.snd : Forms × Forms → Forms) p₀ := analyticAt_snd
  have hV (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : AnalyticAt ℂ (fun p => (V p i x : Mat)) p₀ := by
    have H := (truncated_moveC_analyticAt S D U X i x).comp hFst
    exact H
  have hQ (A : Forms) : AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀ := by
    have H := (hAverage.average A).comp hFst
    exact H
  have hGp (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => Gp S hG (fun _ => True) logM (V p) 1 D f) p₀ := by
    have H := (hProp.1 f).comp hFst
    exact H
  have hR (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => RsD S hG (fun _ => True) logM (V p) 1 D f) p₀ := by
    have H := (hProp.2.2.2.1 f).comp hFst
    exact H
  have hGs (A : Forms) : AnalyticAt ℂ (fun p => GsD S hG (fun _ => True) logM (V p) 1 D (aC_ne S) A) p₀ := by
    have H := (hProp.2.2.2.2 A).comp hFst
    exact H
  have hC₂ (A B : Forms) : AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (V p) A B) p₀ := by
    have H := (hAverage.quadratic A B).comp hFst
    exact H
  obtain ⟨hGπ, hHπ, hG₁, hH₁⟩ := dirichlet_corrected_background_analyticAt (U := V) hG ΩD hV hJ
    hQ hGp hR hC₂ hπ hLayerπ h₁ hLayer₁
  have hCurrent : AnalyticAt ℂ (fun p : Forms × Forms => dirichletHpiTransposeCurrent hG ΩD (V p) p.2) p₀ :=
    layer_transpose_analyticAt hHπ hJ
  have hQuadratic := dirichletDelta2_background_analyticAt hG ΩD hC₂ hCurrent
  have hDelta := DeltaAD_analyticAt_of_constituents S hG D hV hR (constraintOp_analyticAt_of_average S hQ 1)
  have hGc := dirichletGc_analyticAt hG ΩD hDelta hQuadratic hc
  have hH₀ := dirichletH0_analyticAt hG ΩD hQ hGs hLayer
  exact ⟨fun A => ⟨hGπ A, hQuadratic A, hG₁ A, hGc A⟩,
    fun ν => ⟨hHπ _, hH₁ _, hH₀ _⟩⟩

set_option maxHeartbeats 2400000 in
/-- The layer averaging coefficients use the same uniform threshold in
both propagator regimes. Only the wide-domain containment and regularity
of the background are used for these coefficients. -/
theorem retained_pair_average_analytic_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R → 2 ≤ S.mM →
    ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
      LatticeKappa.IsGField G U → S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
    ∀ (X : Form1 N (SequenceAverages.N0 S)) (α₁ : ℝ), 0 ≤ α₁ →
      RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
      (S.L : ℝ)^S.mM * α₀ + α₁ ≤ a →
      RetainedPairAverageAnalytic ΩD U X := by
  obtain ⟨a, ha, h⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  refine ⟨a, ha, ?_⟩
  intro S hSL hR hm ΩD hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall
  have hn := hn_of_mM S hm
  obtain ⟨hGood, hQ⟩ := h S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hSmall
  let V (p : Form1 N (SequenceAverages.N0 S)) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)
  have hV := truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U X
  refine ⟨hQ, ?_⟩
  intro A B
  exact analyticAt_pi_iff.2 fun c => C2_background_analyticAt V hV hn c (hGood c) A B

end

end CoreLean.WalkLocal
