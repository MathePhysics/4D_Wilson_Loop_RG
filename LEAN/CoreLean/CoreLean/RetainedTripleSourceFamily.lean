module

public import CoreLean.RetainedTripleLinearisingChart

@[expose] public section

/-! The actual analytic gradient source on the supported triple chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet LayerBump Filter Topology
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The canonical representative of the gradient source family uses
the uncompressed ambient linearising differentiation and the physical
support of the three divergence terms. -/
def retainedTripleSourceFamily (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (J : E → Forms) (op : E → RetainedTripleOperators hG ΩD)
    (D : E × Forms → Rows[ΩD]) (z : E × Space[hG,ΩD]) : Source :=
  let F := retainedTripleHessianSources hG ΩD (V z.1) ∘ₗ retainedTripleLift hG ΩD (op z.1)
  retainedTripleGradientSource hG ΩD (V z.1) (J z.1) (op z.1) (fun X => D (z.1,X)) F z.2.val

/-- The analytic canonical sources represent the exact physical
gradient in a neighbourhood inside the linearising radius. -/
theorem retainedTriple_canonical_gradient_family (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg)
    (X : E → Forms) (s : E → Source) (op : E → RetainedTripleOperators hG ΩD)
    (D : E × Forms → Rows[ΩD]) (q₀ : E) (A : Space[hG,ΩD])
    (hParam : RetainedTripleParametersAnalytic hG ΩD q₀ X s op)
    {B θ δ ε r η C₂ C₃ C_Q C_K e κ κ' : ℝ} :
    let V (q : E) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))
    let J (q : E) := retainedTripleSource (V q) (s q)
    let R := retainedLinearisingRadius S.L r κ κ' B
    (∀ᶠ q in 𝓝 q₀, RetainedTripleRegionalChart hG ΩD U (X q) δ ε r η C₂ C₃ C_Q C_K e) →
    (∀ᶠ q in 𝓝 q₀, RetainedLinearisingPairAt ΩD (V q) (retainedTripleLift hG ΩD (op q)) B θ r κ κ'
      (fun W => D (q,W)) ∧ ∀ W : Forms, W ∈ lieForms hG → u[W] ≤ R → ∀ c, D (q,W) c ∈ G.lieC) →
    u[A.val] < R → AnalyticAt ℂ D (q₀,A.val) →
    let Dext (q : E) (W : Forms) := D (q,(retainedTripleCompress hG ΩD W).val)
    let g := retainedTripleSourceFamily hG ΩD V J op D
    AnalyticAt ℂ g (q₀,A) ∧
      (∀ᶠ z in 𝓝 (q₀,A), retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (g z)) =
        retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (Dext z.1) z.2) ∧
      ∀ᶠ z in 𝓝 (q₀,A), RetainedTripleLieSource G (g z) := by
  intro V J R hChart hLinear hA hD Dext g
  let Y := Space[hG,ΩD]
  let p := (q₀,A)
  have hV (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀ :=
    (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U (X q₀) i x).comp (f := X) hParam.1
  have hJ : AnalyticAt ℂ J q₀ := retainedTripleSource_analyticAt hV hParam.2.1
  have hQ (W Z : Forms) : AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) W Z) q₀ :=
    (hChart.self_of_nhds.quadraticJoint W Z).comp (f := X) hParam.1
  have hH (ν : Rows[ΩD]) := (hParam.2.2.1 ν).1
  have hVlie := hChart.mono fun _ h => h.complexified
  have hg : AnalyticAt ℂ g p := retainedTriple_gradient_source_joint hG ΩD D A hV hJ hD hH hQ hVlie
  have hNorm : Continuous (fun W : Forms => u[W]) := by
    have he : (fun W : Forms => u[W]) = (fun W : Forms => ‖W‖) ∘ retainedLinearisingFineScale S :=
      funext fun W => (retainedLinearisingFineScale_norm W).symm
    rw [he]
    exact continuous_norm.comp (retainedLinearisingFineScale S).continuous
  have hNear : ∀ᶠ z : E × Y in 𝓝 p, u[z.2.val] < R :=
    (hNorm.comp (Y.subtypeL.continuous.comp continuous_snd)).continuousAt.eventually_lt continuousAt_const hA
  have ht : Tendsto (fun z : E × Y => z.1) (𝓝 p) (𝓝 q₀) := continuous_fst.continuousAt
  have hGerm : ∀ᶠ z in 𝓝 p, RetainedTripleLieSource G (g z) ∧
      retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (g z)) =
        retainedTripleGradient hG ΩD (V z.1) (J z.1) (op z.1) (Dext z.1) z.2 := by
    filter_upwards [ht.eventually hLinear, ht.eventually hVlie, hNear] with z hz hVc hAz
    let W := z.2
    let H := retainedTripleLift hG ΩD (op z.1)
    let F := retainedTripleHessianSources hG ΩD (V z.1) ∘ₗ H
    let D₁ := fun B : Forms => D (z.1,B)
    let D₂ := Dext z.1
    let P := (retainedTripleCompress hG ΩD).toContinuousLinearMap
    have hW : u[W.val] ≤ R := hAz.le
    have hD₁ : AnalyticAt ℂ D₁ W.val := hz.1.analytic W.val hW
    have hP : AnalyticAt ℂ (fun B : Forms => (P B).val) W.val :=
      (Y.subtypeL.analyticAt (P W.val)).comp (f := P) (P.analyticAt W.val)
    have hD₂ : AnalyticAt ℂ D₂ W.val :=
      hD₁.comp_of_eq (f := fun B : Forms => (P B).val) hP
        (congrArg Subtype.val (retainedTripleCompress_self hG ΩD W))
    have hDE (B : Y) : D₁ B.val = D₂ B.val := by
      change D (z.1,B.val) = D (z.1,(retainedTripleCompress hG ΩD B.val).val)
      rw [retainedTripleCompress_self]
    have hDlie := hz.2 W.val (retainedTripleFineSpace_mem_lie hG ΩD W) hW
    have hF := retainedTripleHessianSources_spec hG ΩD (V z.1) hVc (H (D₁ W.val))
      (retainedTripleLift_mem hG ΩD (op z.1) (D₁ W.val))
    have hFE : retainedTripleCompress hG ΩD (hessLin (aC S) hG (aC_ne S) (V z.1)
        ((op z.1).H (D₁ W.val)).val) =
        retainedTripleCompress hG ΩD (retainedTripleSource (V z.1) (F (D₁ W.val))) := by
      rw [← retainedTripleLift_eq hG ΩD (op z.1) (D₁ W.val) hDlie]
      exact hF.2.symm
    have h := retainedTripleGradientSource_spec hG ΩD (V z.1) hVc (J z.1) (op z.1)
      D₁ F W hD₁ hDlie ⟨hF.1,hFE⟩
    have hE := retainedTriple_gradient_supported_congr hG ΩD (V z.1) hVc (J z.1) (op z.1)
      D₁ D₂ W hD₁ hD₂ hDE
    exact ⟨h.1,h.2.trans hE⟩
  exact ⟨hg,hGerm.mono fun _ h => h.2,hGerm.mono fun _ h => h.1⟩

end

end CoreLean.WalkLocal
