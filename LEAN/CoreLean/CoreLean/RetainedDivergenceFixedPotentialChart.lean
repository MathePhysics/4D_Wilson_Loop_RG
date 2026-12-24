module

public import CoreLean.RetainedDivergenceFixedLinearisingAt
public import CoreLean.RetainedPotentialJoint

@[expose] public section

/-! The two actual potential gradients on the common divergence chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Chart" => Forms × Tensors × Scalars × Forms
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- Differentiate the physical scalar potentials on the actual moving
chart, keeping the same Hπ, Hessian corrections, and linearising map. -/
theorem retainedDivergence_fixed_potential_chart (hG : G.LieInput) (ΩD : Set Torus)
    (U : Cfg) (X : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (D : Chart × Forms → Rows[ΩD]) {δ Bg θ Bd κRef γb CT α₁ β γ CQ : ℝ}
    (hOps : RetainedDivergenceOperatorsAt hG ΩD U X K ψ p δ Bg θ Bd κRef γb CT α₁ β γ CQ)
    (hAvg : RetainedPairAverageAnalytic ΩD U X) (A : Lie[hG]) :
    let q₀ : Chart := (X,K,ψ,p)
    let W := S.ef ⁻¹' ΩD
    let V (q : Chart) := AverageHolo.moveC U (truncD S W q.1)
    let J (q : Chart) := landauDivergenceCurrent (V q) q.2.1 q.2.2.1 q.2.2.2
    (∀ f : Scalars, AnalyticAt ℂ (fun q => Gp S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    (∀ f : Scalars, AnalyticAt ℂ (fun q => RsD S hG (fun _ => True) LogU (V q) 1 W f) q₀) →
    AnalyticAt ℂ D (q₀,A.val) →
    let N₀ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotential hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    let N₁ (z : Chart × Lie[hG]) :=
      retainedPotentialGradient hG
        (fun A => retainedPotentialPi hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) A.val) z.2
    AnalyticAt ℂ N₀ (q₀,A) ∧ AnalyticAt ℂ N₁ (q₀,A) := by
  intro q₀ W V J hGp hR hD N₀ N₁
  let Z := Chart × Lie[hG]
  let z₀ : Z := (q₀,A)
  let T (z : Z) := (z.1,z.2.val)
  let D' (z : Z) := fun A => D (z.1,A)
  have hT : AnalyticAt ℂ T z₀ := analyticAt_fst.prod
    (((lieForms hG).subtypeL.analyticAt A).fun_comp (analyticAt_snd : AnalyticAt ℂ Prod.snd z₀))
  have hDA : AnalyticAt ℂ (fun z => D (T z)) z₀ := hD.fun_comp (f := T) hT
  have hA : AnalyticAt ℂ (fun z : Z => z.2.val) z₀ :=
    ((lieForms hG).subtypeL.analyticAt A).fun_comp (analyticAt_snd : AnalyticAt ℂ Prod.snd z₀)
  have hV (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀ := by
    have h := BlockFormDirichlet.LayerBump.truncated_moveC_analyticAt S W U X i x
    exact h.fun_comp_of_eq (analyticAt_fst : AnalyticAt ℂ (Prod.fst : Chart → Forms) q₀) rfl
  have hJ : AnalyticAt ℂ J q₀ := retained_divergence_operator_current_analytic U W X K ψ p
  have hΔ (A : Forms) :
      AnalyticAt ℂ (fun q => dirichletDeltaPi S hG (retainedFunctionalData ΩD (V q) (J q)) A) q₀ :=
    dirichletDeltaPi_background_analyticAt hG ΩD hV hJ hGp hR A
  have hC (B C : Forms) :
      AnalyticAt ℂ (fun q : Chart => retainedConstraintQuadratic ΩD (V q) B C) q₀ := by
    let L := (retainedLayerRestrictL (N := N) ΩD).toContinuousLinearMap
    have h := (L.analyticAt _).comp (hAvg.quadratic B C)
    exact h.fun_comp_of_eq (analyticAt_fst : AnalyticAt ℂ (Prod.fst : Chart → Forms) q₀) rfl
  have hH (ν : Rows[ΩD]) :
      AnalyticAt ℂ (fun q => retainedLinearisingHpi hG ΩD (V q) (J q) ν) q₀ := by
    change AnalyticAt ℂ (fun q => dirichletHpi hG ΩD (V q) (J q) (retainedLayerExtendL ΩD ν)) q₀
    rw [retainedLayerExtendL_eq ΩD ν]
    exact (hOps.1.2.2 ν).1
  have hfst : AnalyticAt ℂ (Prod.fst : Z → Chart) z₀ := analyticAt_fst
  have hPot := retainedPotential_scalars_of_family hG ΩD D' (U := fun z : Z => V z.1)
    (J := fun z : Z => J z.1) (A := fun z : Z => z.2.val) (p₀ := z₀)
    (fun i x => (hV i x).fun_comp (f := Prod.fst) hfst) (hJ.fun_comp (f := Prod.fst) hfst)
    hA hDA (fun B C => (hC B C).fun_comp (f := Prod.fst) hfst)
    (fun ν => (hH ν).fun_comp (f := Prod.fst) hfst) (fun A => (hΔ A).fun_comp (f := Prod.fst) hfst)
  let f₀ (z : Z) := retainedPotential hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) z.2.val
  let f₁ (z : Z) := retainedPotentialPi hG ΩD (V z.1) (J z.1) (fun W => D (z.1,W)) z.2.val
  have h₀ : AnalyticAt ℂ f₀ z₀ := by with_reducible exact hPot.1
  have h₁ : AnalyticAt ℂ f₁ z₀ := by with_reducible exact hPot.2
  exact ⟨retainedPotentialGradient_joint_analytic hG (f := f₀) h₀,
    retainedPotentialGradient_joint_analytic hG (f := f₁) h₁⟩

end

end CoreLean.WalkLocal
