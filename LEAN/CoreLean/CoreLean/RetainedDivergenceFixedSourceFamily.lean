module

public import CoreLean.RetainedDivergenceFixedVertexAnalytic

@[expose] public section

/-! The analytic divergence triples with the physical quadratic norm bounds. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Source" => Tensors × Scalars × Forms
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- Complete the weak divergence representation of each moving physical
gradient. The tensor and scalar parts are the ones in the trace formula,
and the value component is its restriction to supported testing fields. -/
theorem retainedDivergence_fixed_source_family (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X J v p N₀ N₁ : E → Forms) (K : E → Tensors) (ψ : E → Scalars)
    (s₀ s₁ : E → Source) (q : E) {β M : ℝ}
    (hX : AnalyticAt ℂ X q) (hv : AnalyticAt ℂ v q)
    (hK : AnalyticAt ℂ K q) (hψ : AnalyticAt ℂ ψ q) (hp : AnalyticAt ℂ p q)
    (hN₀ : AnalyticAt ℂ N₀ q) (hN₁ : AnalyticAt ℂ N₁ q) :
    let W := S.ef ⁻¹' ΩD
    let V (z : E) := AverageHolo.moveC U (truncD S W (X z))
    let d (z : E) := retainedFunctionalData ΩD (V z) (J z)
    let P := piF1 hG W
    (∀ f : Scalars, AnalyticAt ℂ (fun z => Gp S hG (fun _ => True) LogU (V z) 1 W f) q) →
    (∀ f : Scalars, AnalyticAt ℂ (fun z => PsD S hG (fun _ => True) LogU (V z) 1 W f) q) →
    (∀ f : Scalars, AnalyticAt ℂ (fun z => RsD S hG (fun _ => True) LogU (V z) 1 W f) q) →
    (s₀ q).1 = -retainedDivergenceVertexTensorL hG (d q) (K q) (v q) →
    (s₀ q).2.1 = retainedFunctionalGauge hG ΩD (V q) (v q) -
      retainedDivergenceVertexScalarL hG (d q) (K q) (ψ q) (p q) (v q) →
    (s₁ q).1 = 0 →
    (s₁ q).2.1 = retainedFunctionalGauge hG ΩD (V q) (v q) →
    P (landauDivergenceCurrent (V q) (s₀ q).1 (s₀ q).2.1 (s₀ q).2.2) = P (N₀ q) →
    P (landauDivergenceCurrent (V q) (s₁ q).1 (s₁ q).2.1 (s₁ q).2.2) = P (N₁ q) →
    retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β (s₀ q).1 (s₀ q).2.1 (s₀ q).2.2 ≤ M →
    retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β (s₁ q).1 (s₁ q).2.1 (s₁ q).2.2 ≤ M →
    let k₀ (z : E) := -retainedDivergenceVertexTensorL hG (d z) (K z) (v z)
    let ψ₁ (z : E) := retainedFunctionalGauge hG ΩD (V z) (v z)
    let ψ₀ (z : E) := ψ₁ z - retainedDivergenceVertexScalarL hG (d z) (K z) (ψ z) (p z) (v z)
    let t₀ (z : E) : Source := (k₀ z,ψ₀ z,retainedDivergenceCompleteValue hG ΩD (V z) (N₀ z) (k₀ z) (ψ₀ z))
    let t₁ (z : E) : Source := (0,ψ₁ z,retainedDivergenceCompleteValue hG ΩD (V z) (N₁ z) 0 (ψ₁ z))
    AnalyticAt ℂ t₀ q ∧ AnalyticAt ℂ t₁ q ∧
    (∀ z, P (landauDivergenceCurrent (V z) (t₀ z).1 (t₀ z).2.1 (t₀ z).2.2) = P (N₀ z)) ∧
    (∀ z, P (landauDivergenceCurrent (V z) (t₁ z).1 (t₁ z).2.1 (t₁ z).2.2) = P (N₁ z)) ∧
    retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β (t₀ q).1 (t₀ q).2.1 (t₀ q).2.2 ≤ Real.sqrt N * M ∧
    retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β (t₁ q).1 (t₁ q).2.1 (t₁ q).2.2 ≤ Real.sqrt N * M := by
  intro W V d P hG' hP hR hk₀ hψ₀ hk₁ hψ₁ hs₀ hs₁ hb₀ hb₁ k₀ ψ₁ ψ₀ t₀ t₁
  have hV (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun z => (V z i x : Mat)) q :=
    (BlockFormDirichlet.LayerBump.truncated_moveC_analyticAt S W U (X q) i x).fun_comp hX
  obtain ⟨hs,hk,hb⟩ := retainedDivergence_fixed_vertex_sources_analytic hG ΩD V J v p K ψ q hV hv hK hψ hp hG' hP hR
  have hk' : AnalyticAt ℂ k₀ q := hk.neg
  let b (z : E) := retainedDivergenceVertexScalarL hG (d z) (K z) (ψ z) (p z) (v z)
  have hψ₁' : AnalyticAt ℂ ψ₁ q := hs
  have hb' : AnalyticAt ℂ b q := by
    with_reducible exact hb
  have hψ := hψ₁'.sub hb'
  have hψ₀' : AnalyticAt ℂ ψ₀ q := hψ
  have ht₀ := hk'.prod (hψ₀'.prod
    (retainedDivergenceCompleteValue_analytic hG ΩD U q X N₀ k₀ ψ₀ hX hN₀ hk' hψ₀'))
  have ht₁ := (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Tensors)) q).prod (hψ₁'.prod
    (retainedDivergenceCompleteValue_analytic hG ΩD U q X N₁ (fun _ => 0) ψ₁ hX hN₁ analyticAt_const hψ₁'))
  change (s₀ q).1 = k₀ q at hk₀
  change (s₀ q).2.1 = ψ₀ q at hψ₀
  change (s₁ q).2.1 = ψ₁ q at hψ₁
  have he₀ : retainedDivergenceCompleteValue hG ΩD (V q) (N₀ q) (k₀ q) (ψ₀ q) = P (s₀ q).2.2 := by
    exact retainedDivergenceCompleteValue_agrees hG ΩD (V q) (N₀ q) (k₀ q) (ψ₀ q) _ (by rw [← hk₀,← hψ₀]; exact hs₀)
  have he₁ : retainedDivergenceCompleteValue hG ΩD (V q) (N₁ q) 0 (ψ₁ q) = P (s₁ q).2.2 := by
    exact retainedDivergenceCompleteValue_agrees hG ΩD (V q) (N₁ q) 0 (ψ₁ q) _ (by rw [← hk₁,← hψ₁]; exact hs₁)
  refine ⟨ht₀,ht₁,?_,?_,?_,?_⟩
  · exact fun z => retainedDivergenceCompleteValue_equation hG ΩD (V z) (N₀ z) (k₀ z) (ψ₀ z)
  · exact fun z => retainedDivergenceCompleteValue_equation hG ΩD (V z) (N₁ z) 0 (ψ₁ z)
  · change retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β (k₀ q) (ψ₀ q)
      (retainedDivergenceCompleteValue hG ΩD (V q) (N₀ q) (k₀ q) (ψ₀ q)) ≤ _
    rw [he₀,← hk₀,← hψ₀]
    exact (retainedDivergence_compress_source_bound hG W (V q) (s₀ q).1 (s₀ q).2.1 (s₀ q).2.2 β).trans
      (mul_le_mul_of_nonneg_left hb₀ (Real.sqrt_nonneg _))
  · change retainedDivergenceOperatorSourceNorm (V q) (fun _ => 1) β 0 (ψ₁ q)
      (retainedDivergenceCompleteValue hG ΩD (V q) (N₁ q) 0 (ψ₁ q)) ≤ _
    rw [he₁,← hk₁,← hψ₁]
    exact (retainedDivergence_compress_source_bound hG W (V q) (s₁ q).1 (s₁ q).2.1 (s₁ q).2.2 β).trans
      (mul_le_mul_of_nonneg_left hb₁ (Real.sqrt_nonneg _))

end

end CoreLean.WalkLocal
