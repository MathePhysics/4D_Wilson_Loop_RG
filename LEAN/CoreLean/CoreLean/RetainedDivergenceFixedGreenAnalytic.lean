module

public import CoreLean.RetainedDivergenceFixedGreen
public import CoreLean.RetainedFluctuationPropagatorAnalytic

@[expose] public section

/-! Joint holomorphy of the two physical Green responses used in the fixed maps. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "LayerFields" => (LBond S → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- The second Green response and the fluctuation covariance are analytic
on the common pair chart, with the exact compressed layer inverses. -/
theorem retainedDivergence_fixed_greens_analytic (hG : G.LieInput) (ΩD : Set Torus)
    {V : E → Cfg} {J : E → Forms} {q : E} {θ Bd : ℝ}
    (hV : ∀ i x, AnalyticAt ℂ (fun z => (V z i x : Mat)) q)
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun z => Qseq S (fun _ => True) LogU (V z) A) q)
    (hR : ∀ f : Scalars, AnalyticAt ℂ (fun z => RsD S hG (fun _ => True) LogU (V z) 1 (S.ef ⁻¹' ΩD) f) q)
    (hG₁ : ∀ A : Forms, AnalyticAt ℂ (fun z => dirichletG1 hG ΩD (V z) (J z) A) q)
    (hGc : ∀ A : Forms, AnalyticAt ℂ (fun z => dirichletGc hG ΩD (V z) (J z) A) q)
    (hH₁ : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun z => dirichletH1 hG ΩD (V z) (J z) (extendLayerData S ν)) q)
    (hB : RetainedPairBlockInverse hG ΩD (V q) (dirichletGc hG ΩD (V q) (J q)) θ Bd) :
    (∀ f : Forms, AnalyticAt ℂ (fun z => retainedSecondProjectedGreen hG ΩD (V z) (J z) f) q) ∧
    (∀ f : Forms, AnalyticAt ℂ (fun z => retainedFluctuationCovariance hG ΩD (V z) (J z) f) q) := by
  let Fc (z : E) := dirichletGc hG ΩD (V z) (J z)
  let Hc (z : E) : LayerFields →ₗ[ℂ] Forms :=
    Fc z ∘ₗ QseqStar S (fun _ => True) LogU (V z) ∘ₗ retainedLayerInverseL hG ΩD (V z) (Fc z)
  have hHc (ν : LayerFields) : AnalyticAt ℂ (fun z => Hc z ν) q :=
    retainedLayerLift_background_analyticAt hG ΩD hQ hGc hB.unit ν
  constructor
  · intro f
    have ha := analyticAt_linearMap_apply hQ (hGc f)
    have hb := analyticAt_linearMap_apply hHc ha
    exact (hGc f).sub hb
  have hH₁' (ν : LayerFields) : AnalyticAt ℂ (fun z => dirichletH1 hG ΩD (V z) (J z) ν) q := by
    let μ : Rows[ΩD] := fun c => ν c.val
    have he (z : E) : dirichletH1 hG ΩD (V z) (J z) ν =
        dirichletH1 hG ΩD (V z) (J z) (extendLayerData S μ) := by
      have hI : retainedLayerInverseL hG ΩD (V z) (dirichletG1 hG ΩD (V z) (J z)) ν =
          retainedLayerInverseL hG ΩD (V z) (dirichletG1 hG ΩD (V z) (J z)) (extendLayerData S μ) := by
        funext c
        simp only [retainedLayerInverseL_apply]
        congr 2
        funext b
        simp only [extendLayerData,dite_eq_left b.property,μ]
      unfold dirichletH1
      simp only [LinearMap.comp_apply, hI]
    exact (hH₁ μ).congr (Filter.Eventually.of_forall fun z => (he z).symm)
  exact (retainedFluctuation_analyticAt hG ΩD hV hQ hR hG₁ hH₁').2

end

end CoreLean.WalkLocal
