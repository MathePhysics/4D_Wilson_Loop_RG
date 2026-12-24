module

public import CoreLean.RetainedDivergenceFixedChart
public import CoreLean.RetainedDivergenceFixedGreenAnalytic
public import CoreLean.RetainedPotentialJoint

@[expose] public section

/-! Analyticity of the expressions in the two physical fixed-point maps. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages PairConcrete
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Apply an analytic Green family to the three moving terms in either
fixed-point map. The second-order linear correction is zero for Φ₁. -/
theorem retainedDivergence_fixed_map_analytic (hG : G.LieInput) (q₀ : E) (A B : Lie[hG])
    (F Δ : E → Module.End ℂ Forms) (J : E → Forms) (Nf : E × Lie[hG] → Forms)
    (hF : ∀ W : Forms, AnalyticAt ℂ (fun q => F q W) q₀)
    (hΔ : ∀ W : Forms, AnalyticAt ℂ (fun q => Δ q W) q₀)
    (hJ : AnalyticAt ℂ J q₀) (hN : AnalyticAt ℂ Nf (q₀,A + B)) :
    AnalyticAt ℂ (fun z : (E × Lie[hG]) × Lie[hG] =>
      retainedLieProjection hG (-F z.1.1 (J z.1.1) + F z.1.1 (Δ z.1.1 z.1.2.val) -
        F z.1.1 (Nf (z.1.1,z.2 + z.1.2)))) ((q₀,B),A) := by
  let Z := (E × Lie[hG]) × Lie[hG]
  let r (z : Z) := z.1.1
  let b (z : Z) := z.1.2
  let a (z : Z) := z.2
  have hr : AnalyticAt ℂ r ((q₀,B),A) := analyticAt_fst.comp analyticAt_fst
  have hb : AnalyticAt ℂ b ((q₀,B),A) := analyticAt_snd.comp analyticAt_fst
  have ha : AnalyticAt ℂ a ((q₀,B),A) := analyticAt_snd
  have hB : AnalyticAt ℂ (fun z : Z => (b z).val) ((q₀,B),A) :=
    ((lieForms hG).subtypeL.analyticAt B).fun_comp hb
  have hFr (W : Forms) : AnalyticAt ℂ (fun z : Z => F (r z) W) ((q₀,B),A) :=
    (hF W).fun_comp hr
  have hΔr (W : Forms) : AnalyticAt ℂ (fun z : Z => Δ (r z) W) ((q₀,B),A) :=
    (hΔ W).fun_comp hr
  have hJr : AnalyticAt ℂ (fun z : Z => J (r z)) ((q₀,B),A) := hJ.fun_comp hr
  have hΔB := analyticAt_linearMap_apply hΔr hB
  have hAB : AnalyticAt ℂ (fun z : Z => (r z,a z + b z)) ((q₀,B),A) := hr.prod (ha.add hb)
  have hNr : AnalyticAt ℂ (fun z : Z => Nf (r z,a z + b z)) ((q₀,B),A) := hN.fun_comp (f := fun z : Z => (r z,a z + b z)) hAB
  have hFJ := analyticAt_linearMap_apply hFr hJr
  have hFB := analyticAt_linearMap_apply hFr hΔB
  have hFN := analyticAt_linearMap_apply hFr hNr
  exact ((retainedLieProjection hG).analyticAt _).fun_comp ((hFJ.neg.add hFB).sub hFN)

end

end CoreLean.WalkLocal
