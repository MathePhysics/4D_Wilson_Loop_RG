module

public import CoreLean.RetainedCriticalSliceStationary
public import CoreLean.RetainedPotentialGradient
public import CoreLean.SliceConvexity
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! The real Hessian on the actual retained fluctuation space. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages BlockFormDirichlet PairConcrete ConcretePairing SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Z[" hG "," ΩD "," U "]" => (retainedRealFluctuations hG ΩD U)
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- The real tangent-to-ambient complex Lie inclusion. -/
def retainedCriticalSliceTangentLieOn (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) :
    Z[hG,ΩD,U] →L[ℝ] Lie[hG] :=
  (retainedLieProjection hG).restrictScalars ℝ ∘L (retainedRealFluctuations hG ΩD U).subtypeL

theorem retainedCriticalSliceTangentLieOn_value (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Cfg) (Z : Z[hG,ΩD,U]) :
    (retainedCriticalSliceTangentLieOn hG ΩD U Z).val = Z.val :=
  congrArg Subtype.val (retainedLieProjection_self hG
    ⟨Z.val,fun i x => GaugeGroup.lie_subset_lieC (Z.property.1.1.2 i x)⟩)

def criticalSlice_real_trace : Forms →L[ℝ] Forms →L[ℝ] ℝ :=
  let B : Forms →L[ℂ] Forms →L[ℂ] ℂ := (pairForm1 (aC S)).toContinuousBilinearMap
  (ContinuousLinearMap.compL ℝ Forms ℂ ℝ Complex.reCLM).comp (B.bilinearRestrictScalars ℝ)

private theorem criticalSlice_gradientDerivative (hG : G.LieInput)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (hf : AnalyticAt ℂ f A) :
    fderiv ℂ (retainedPotentialGradient hG f) A =
      (retainedPotentialGradientL hG).comp (fderiv ℂ (fderiv ℂ f) A) := by
  have he : retainedPotentialGradient hG f = fun B => retainedPotentialGradientL hG (fderiv ℂ f B) :=
    funext fun B => (retainedPotentialGradientL_apply hG f B).symm
  rw [he]
  -- the instance search through the submodule `lieForms` times out; give it directly
  let _ : NormedSpace ℂ (Lie[hG] →L[ℂ] ℂ) := ContinuousLinearMap.toNormedSpace
  exact ((retainedPotentialGradientL hG).hasFDerivAt.comp A
    hf.fderiv.differentiableAt.hasFDerivAt).fderiv

/-- The derivative of the trace gradient represents the second derivative
of the scalar potential in the two physical directions. -/
theorem retainedCritical_slice_gradient_derivative_pair (hG : G.LieInput)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (hf : AnalyticAt ℂ f A) (h Z : Lie[hG]) :
    ⟪Z.val,fderiv ℂ (retainedPotentialGradient hG f) A h⟫ =
      fderiv ℂ (fderiv ℂ f) A h Z := by
  rw [criticalSlice_gradientDerivative hG hf,ContinuousLinearMap.comp_apply]
  let Λ := fderiv ℂ (fderiv ℂ f) A h
  have hp := retainedPotential_gradRep_pair hG (Λ.comp (retainedLieProjection hG)) Z
  change ⟪Z.val,retainedPotentialGradientL hG Λ⟫ = Λ (retainedLieProjection hG Z.val) at hp
  rw [retainedLieProjection_self] at hp
  exact hp

/-- The Hessian on the real fluctuation space, with the exact corrected
fine precision and the derivative of the physical potential gradient. -/
def retainedCriticalSliceHessianOn (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG]) : Z[hG,ΩD,U] →L[ℝ] Z[hG,ΩD,U] →L[ℝ] ℝ :=
  let Z := retainedRealFluctuations hG ΩD U
  let J := current (aC S) hG U
  let T := LinearMap.toContinuousLinearMap (retainedFluctuationFinePrecision hG ΩD U J : Forms →ₗ[ℂ] Forms)
  let N' := fderiv ℂ (retainedPotentialGradient hG f) A
  let L := (T.restrictScalars ℝ).comp Z.subtypeL +
    (N'.restrictScalars ℝ).comp (retainedCriticalSliceTangentLieOn hG ΩD U)
  (criticalSlice_real_trace (S := S) (N := N)).bilinearComp Z.subtypeL L

theorem retainedCriticalSliceHessianOn_apply (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG]) (Z h : Z[hG,ΩD,U]) :
    retainedCriticalSliceHessianOn hG ΩD U f A Z h =
      (⟪Z.val,retainedFluctuationFinePrecision hG ΩD U (current (aC S) hG U) h.val +
        fderiv ℂ (retainedPotentialGradient hG f) A (retainedCriticalSliceTangentLieOn hG ΩD U h)⟫).re := by
  unfold retainedCriticalSliceHessianOn criticalSlice_real_trace
  simp only [ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.bilinearRestrictScalars_apply_apply,Submodule.subtypeL_apply,Complex.reCLM_apply,
    LinearMap.toContinuousBilinearMap_apply,LinearMap.coe_toContinuousLinearMap']

/-- Schwarz symmetry of the analytic potential gives symmetry of the
real restricted Hessian once the physical precision is symmetric. -/
theorem retainedCriticalSliceHessianOn_symmetric (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (hf : AnalyticAt ℂ f A)
    (hT : ∀ B C : Forms,
      ⟪B,retainedFluctuationFinePrecision hG ΩD U (current (aC S) hG U) C⟫ =
        ⟪C,retainedFluctuationFinePrecision hG ΩD U (current (aC S) hG U) B⟫)
    (Z h : Z[hG,ΩD,U]) :
    retainedCriticalSliceHessianOn hG ΩD U f A Z h = retainedCriticalSliceHessianOn hG ΩD U f A h Z := by
  let z := retainedCriticalSliceTangentLieOn hG ΩD U Z
  let w := retainedCriticalSliceTangentLieOn hG ΩD U h
  have hz : z.val = Z.val := retainedCriticalSliceTangentLieOn_value hG ΩD U Z
  have hw : w.val = h.val := retainedCriticalSliceTangentLieOn_value hG ΩD U h
  have hz₁ := retainedCritical_slice_gradient_derivative_pair hG hf w z
  have hw₁ := retainedCritical_slice_gradient_derivative_pair hG hf z w
  have h₂ : ContDiffAt ℂ 2 f A := hf.contDiffAt
  have hs := (h₂.isSymmSndFDerivAt (by norm_num)).eq w z
  change ⟪z.val,fderiv ℂ (retainedPotentialGradient hG f) A w⟫ = _ at hz₁
  change ⟪w.val,fderiv ℂ (retainedPotentialGradient hG f) A z⟫ = _ at hw₁
  rw [hz] at hz₁
  rw [hw] at hw₁
  simp only [retainedCriticalSliceHessianOn_apply,map_add,
    ← show z = retainedCriticalSliceTangentLieOn hG ΩD U Z from rfl,
    ← show w = retainedCriticalSliceTangentLieOn hG ΩD U h from rfl,hT Z.val h.val,hz₁,hw₁,hs]

local instance (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) :
    TopologicalSpace (Z[hG,ΩD,U] →L[ℝ] Z[hG,ΩD,U] →L[ℝ] ℝ) := by
  let E := Z[hG,ΩD,U]
  letI : NormedAddCommGroup (↥E) := inferInstance
  letI : NormedSpace ℝ (↥E) := inferInstance
  exact ContinuousLinearMap.topologicalSpace (E := ↥E) (F := (↥E) →L[ℝ] ℝ) (σ := RingHom.id ℝ)
/-- The operator-valued Hessian is continuous along any continuous path
on which the physical gradient is holomorphic. -/
theorem retainedCriticalSliceHessianOn_continuousOn (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {Y : Type*} [TopologicalSpace Y] {s : Set Y} (p : Y → Lie[hG]) {f : Lie[hG] → ℂ}
    (hp : ContinuousOn p s) (hf : ∀ y ∈ s, AnalyticAt ℂ f (p y)) :
    ContinuousOn (fun y => retainedCriticalSliceHessianOn hG ΩD U f (p y)) s := by
  let Z := retainedRealFluctuations hG ΩD U
  letI : NormedAddCommGroup (↥Z) := inferInstance
  letI : NormedSpace ℝ (↥Z) := inferInstance
  letI : IsTopologicalAddGroup ((↥Z) →L[ℝ] Forms) := ContinuousLinearMap.isTopologicalAddGroup
  let J := current (aC S) hG U
  let T := LinearMap.toContinuousLinearMap (retainedFluctuationFinePrecision hG ΩD U J : Forms →ₗ[ℂ] Forms)
  let Nπ := retainedPotentialGradient hG f
  let incl := Z.subtypeL
  let i := retainedCriticalSliceTangentLieOn hG ΩD U
  let lift (D : Lie[hG] →L[ℂ] Forms) : Z →L[ℝ] Forms :=
    (T.restrictScalars ℝ).comp incl + (D.restrictScalars ℝ).comp i
  let P := (criticalSlice_real_trace (S := S) (N := N)).comp incl
  let R := ContinuousLinearMap.restrictScalarsL ℂ Lie[hG] Forms ℝ ℝ
  have hLift : Continuous lift := by
    change Continuous (fun D => (T.restrictScalars ℝ).comp incl + (R D).comp i)
    exact continuous_const.add (R.continuous.clm_comp_const i)
  let flipZ := ContinuousLinearMap.flipₗᵢ ℝ Z Z ℝ
  have hMap : Continuous (fun D => P.flip.comp (lift D)) := hLift.const_clm_comp P.flip
  have hRep : Continuous (fun D => (P.flip.comp (lift D)).flip) := flipZ.continuous.comp hMap
  have hND : ContinuousOn (fun y => fderiv ℂ Nπ (p y)) s := by
    intro y hy
    have hN : AnalyticAt ℂ Nπ (p y) := by
      have he : Nπ = fun B => retainedPotentialGradientL hG (fderiv ℂ f B) :=
        funext fun B => (retainedPotentialGradientL_apply hG f B).symm
      rw [he]
      exact ((retainedPotentialGradientL hG).analyticAt _).fun_comp (hf y hy).fderiv
    exact hN.fderiv.continuousAt.comp_continuousWithinAt (hp y hy)
  unfold retainedCriticalSliceHessianOn
  simp only [ContinuousLinearMap.bilinearComp]
  simpa only [Function.comp_def,P,lift,Nπ,incl,i,T,J,Z] using hRep.comp_continuousOn hND

/-- The torus slice tangent inclusion. -/
abbrev retainedCriticalSliceTangentLie (hG : G.LieInput) (U : Cfg) :
    Z[hG,Ω,U] →L[ℝ] Lie[hG] :=
  retainedCriticalSliceTangentLieOn hG Ω U

theorem retainedCriticalSliceTangentLie_value (hG : G.LieInput) (U : Cfg) (Z : Z[hG,Ω,U]) :
    (retainedCriticalSliceTangentLie hG U Z).val = Z.val :=
  retainedCriticalSliceTangentLieOn_value hG Ω U Z

/-- The Hessian on the torus slice. -/
abbrev retainedCriticalSliceHessian (hG : G.LieInput) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG]) : Z[hG,Ω,U] →L[ℝ] Z[hG,Ω,U] →L[ℝ] ℝ :=
  retainedCriticalSliceHessianOn hG Ω U f A

theorem retainedCriticalSliceHessian_apply (hG : G.LieInput) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG]) (Z h : Z[hG,Ω,U]) :
    retainedCriticalSliceHessian hG U f A Z h =
      (⟪Z.val,retainedFluctuationFinePrecision hG Ω U (current (aC S) hG U) h.val +
        fderiv ℂ (retainedPotentialGradient hG f) A (retainedCriticalSliceTangentLie hG U h)⟫).re :=
  retainedCriticalSliceHessianOn_apply hG Ω U f A Z h

theorem retainedCriticalSliceHessian_symmetric (hG : G.LieInput) (U : Cfg)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (hf : AnalyticAt ℂ f A)
    (hT : ∀ B C : Forms,
      ⟪B,retainedFluctuationFinePrecision hG Ω U (current (aC S) hG U) C⟫ =
        ⟪C,retainedFluctuationFinePrecision hG Ω U (current (aC S) hG U) B⟫)
    (Z h : Z[hG,Ω,U]) : retainedCriticalSliceHessian hG U f A Z h = retainedCriticalSliceHessian hG U f A h Z :=
  retainedCriticalSliceHessianOn_symmetric hG Ω U hf hT Z h

theorem retainedCriticalSliceHessian_continuousOn (hG : G.LieInput) (U : Cfg)
    {Y : Type*} [TopologicalSpace Y] {s : Set Y} (p : Y → Lie[hG]) {f : Lie[hG] → ℂ}
    (hp : ContinuousOn p s) (hf : ∀ y ∈ s, AnalyticAt ℂ f (p y)) :
    ContinuousOn (fun y => retainedCriticalSliceHessian hG U f (p y)) s :=
  retainedCriticalSliceHessianOn_continuousOn hG Ω U p hp hf

end

end CoreLean.WalkLocal
