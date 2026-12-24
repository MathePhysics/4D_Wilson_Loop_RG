module

public import CoreLean.RetainedDivergenceFixedReconstruction
public import CoreLean.PairDirichletBackgroundOperatorAnalytic

@[expose] public section

/-! Joint analyticity of the physical nonlinear reconstruction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- Joint holomorphy of A + Hν - HπD(A + Hν), using the actual
fixed-point germ at the lifted boundary datum. -/
theorem retainedDivergence_reconstruction_analytic (hG : G.LieInput) (ΩD : Set Torus)
    (V : E → Cfg) (J : E → Forms) (D : E × Forms → Rows[ΩD]) (F : E × Lie[hG] → Forms)
    (H : E → Rows[ΩD] →ₗ[ℂ] Forms) (q₀ : E) (ν : Rows[ΩD])
    (hH : ∀ μ, AnalyticAt ℂ (fun q => H q μ) q₀)
    (hHπ : ∀ μ, AnalyticAt ℂ (fun q => retainedLinearisingHpi hG ΩD (V q) (J q) μ) q₀)
    (hF : AnalyticAt ℂ F (q₀,retainedLieProjection hG (H q₀ ν)))
    (hD : AnalyticAt ℂ D (q₀,F (q₀,retainedLieProjection hG (H q₀ ν)) + H q₀ ν)) :
    AnalyticAt ℂ (fun q : E × Rows[ΩD] =>
      retainedDivergenceFixedSolution hG ΩD (V q.1) (J q.1) (fun A => D (q.1,A))
        (fun B => F (q.1,B)) (H q.1) q.2) (q₀,ν) := by
  let Z := E × Rows[ΩD]
  let p := (q₀,ν)
  let B (q : Z) := H q.1 q.2
  let A (q : Z) := F (q.1,retainedLieProjection hG (B q))
  have hP (μ : Rows[ΩD]) : AnalyticAt ℂ (fun q : Z => H q.1 μ) p :=
    (hH μ).fun_comp (analyticAt_fst : AnalyticAt ℂ Prod.fst p)
  have hB : AnalyticAt ℂ B p := analyticAt_linearMap_apply hP (analyticAt_snd : AnalyticAt ℂ Prod.snd p)
  have hBL : AnalyticAt ℂ (fun q : Z => retainedLieProjection hG (B q)) p :=
    ((retainedLieProjection hG).analyticAt _).fun_comp hB
  have hEnter : AnalyticAt ℂ (fun q : Z => (q.1,retainedLieProjection hG (B q))) p :=
    analyticAt_fst.prod hBL
  have hA : AnalyticAt ℂ A p := hF.fun_comp (f := fun q : Z => (q.1,retainedLieProjection hG (B q))) hEnter
  have hAB : AnalyticAt ℂ (fun q : Z => A q + B q) p := hA.add hB
  have hInput : AnalyticAt ℂ (fun q : Z => (q.1,A q + B q)) p := analyticAt_fst.prod hAB
  have hDr : AnalyticAt ℂ (fun q : Z => D (q.1,A q + B q)) p :=
    hD.fun_comp (f := fun q : Z => (q.1,A q + B q)) hInput
  have hLift (μ : Rows[ΩD]) :
      AnalyticAt ℂ (fun q : Z => retainedLinearisingHpi hG ΩD (V q.1) (J q.1) μ) p :=
    (hHπ μ).fun_comp (analyticAt_fst : AnalyticAt ℂ Prod.fst p)
  exact hAB.sub (analyticAt_linearMap_apply hLift hDr)

end

end CoreLean.WalkLocal
