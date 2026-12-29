module

public import CoreLean.WilsonLoop.Core.StepDataMeasurability
public import CoreLean.WilsonLoop.Core.StepInnerOuterIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MeasurableParam
public import Mathlib.MeasureTheory.Order.Group.Lattice

/-!
# The change of variables of a step is Borel in its data

The objects of a step of `prop:boundary-change` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`;
`HistoryTests.BoundaryChangeStep`) are read off the data `V` of the label and the field `V_n`:
the minimal configuration `U_{n+1}`, the boundary field `𝐇^{(n)}`, the change of variables
`Ψ_{n+1}`, the set `𝒜'`, the field `V^{(n)}_𝖸` and the reference fields of the cubes.  The step of
a term of a density (the proof of `lem:step-term`) forms one step at each point `(φ, V^{out}_n, W)`
of the fields of the new term, with the data of the fibre of `φ` and the reference field of
`(W, V^{out}_n)`; the integrand of the new term `T^{(n+1)}` must be Borel in all of them.  This file
proves that the objects of the term of a region (the outer factor, with `|det DΨ_{n+1}|`, the set
`𝒜'_out`, the outer field and the integral over the inner variable) are Borel along Borel maps
of a parameter into the data and the field `V_n`, in the setting of `thm:minimiser`.

## Main definitions

* `HistoryTests.BoundaryChangeStep.withData`: the step with other data and another field `V_n`
  (`regionChangeWeight_withData`, `regionOuterFactor_withData` unfold its weights),
  its other parameters kept.

## Main statements

* `HistoryTests.BoundaryChangeStep.measurable_stepChange_comp`: `Ψ_{n+1}` is Borel in the data,
  the field `V_n` and the variable.
* `HistoryTests.BoundaryChangeStep.measurableSet_preDomain_comp`,
  `measurableSet_outerPreDomain_comp`: `𝒜'` and `𝒜'_out` are Borel.
* `HistoryTests.BoundaryChangeStep.measurable_det_fderiv_stepChange_comp`: `det DΨ_{n+1}` is Borel
  where `Ψ_{n+1}` is differentiable (`measurable_det_fderiv_comp`).
* `HistoryTests.BoundaryChangeStep.measurable_regionOuterFactor_comp`,
  `measurable_regionInnerIntegral_comp`: the outer factor and the integral over the inner variable
  of the term of a region are Borel.

## Implementation notes

* **Differentiability.**  `Ψ_{n+1}` is differentiable on `𝒜'` under the hypotheses of
  `prop:boundary-change` (`BoundaryChangeConstants.Holds.isDiffeomorphOn`); off them nothing is
  known, and the derivative of a family which is only Borel in the parameter is Borel where it
  exists.  So the statements about `det DΨ_{n+1}` take the differentiability at every parameter.
* **The minimiser.**  `U_{n+1}` is the axial minimiser of the new sequence, a Borel function of the
  data in the setting of `thm:minimiser` (`MinimiserSetting.measurable_axialMinimiser`); so the
  statements take the numbers of the supports of the step to be those of the setting.

## References

* Core, `prop:boundary-change`, `def:boundary-field`, `def:step-operation`, `lem:step-term`,
  `thm:minimiser`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- The variable `A' = A^in + A'^out` of a step is continuous in its inner and outer parts. -/
theorem Label.StepChoice.continuous_innerOuterFluct {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    (σ : ℓ.StepChoice hk) (hG : G.LieInput) (Λ : Finset (C.r (n + 1) hk).Idx) :
    Continuous fun p : (σ.innerBonds Λ → LieSpace hG) × (σ.outerBonds Λ → LieSpace hG) ↦
      σ.innerOuterFluct hG Λ p.1 p.2 :=
  ((σ.innerOuterEquiv hG Λ).continuous.comp continuous_swap).congr fun p ↦
    Label.StepChoice.innerOuterEquiv_apply σ p.swap

variable [CompactSpace G.carrier]

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk}

/-- **The step with the data `V` and the field `V_n`**, its numbers, label, choice, support and
parameters kept. -/
def withData (S : H.BoundaryChangeStep eM₁ R₂ σ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : H.BoundaryChangeStep eM₁ R₂ σ :=
  { S with V := V, Vn := Vn }

omit [CompactSpace G.carrier] in
@[simp] theorem withData_V (S : H.BoundaryChangeStep eM₁ R₂ σ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : (S.withData V Vn).V = V := rfl

omit [CompactSpace G.carrier] in
@[simp] theorem withData_Vn (S : H.BoundaryChangeStep eM₁ R₂ σ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) : (S.withData V Vn).Vn = Vn := rfl

omit [CompactSpace G.carrier] in
/-- The step with its own data and field is the step. -/
@[simp] theorem withData_self (S : H.BoundaryChangeStep eM₁ R₂ σ) : S.withData S.V S.Vn = S := rfl

/-- **The weight of a region of the step with the data `V` and the field `V_n`**: it reads the
localised field and the reference fields of `V` and `V_n` (`regionChangeWeight`). -/
theorem regionChangeWeight_withData (S : H.BoundaryChangeStep eM₁ R₂ σ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) (A : Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG) :
    (S.withData V Vn).regionChangeWeight t t' X R Λ A =
      C.regionIndicator hk σ.region R t' Λ (fluctMagnitude S.g A) *
        (fluctPassProduct hk t (fluctMagnitude S.g A) X *
          fluctFailProduct hk t (fluctMagnitude S.g A) R *
          localDeviationProduct hk H.κs (H.ϑ n) S.g A
            (H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites V Vn)
            (fun c ↦ H.stepReferenceField n hk c Vn) S.testCubes) :=
  rfl

/-- **The outer factor of a region of the step with the data `V` and the field `V_n`**:
`|det DΨ_{n+1}|` of the change of variables of `V` and `V_n`, the weight of the region, and the
indicator of the domain at the outer field (`regionOuterFactor`). -/
theorem regionOuterFactor_withData (S : H.BoundaryChangeStep eM₁ R₂ σ) (V : Data G C.toScales)
    (Vn : GField G (C.cellNum n)) {Λ : Finset (C.r (n + 1) hk).Idx} (t t' : ℝ≥0∞)
    (X R : Finset (C.s (n + 1) hk).Idx) (ρ : ℝ) (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    (S.withData V Vn).regionOuterFactor Λ t t' X R ρ Aout =
      |(fderiv ℝ (H.stepChange S.P ℓ σ S.hLR S.W.sites V Vn S.g)
        (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)).det| *
      (S.withData V Vn).regionChangeWeight t t'
        (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ
        (C.fluctOnBonds n hk (σ.outerBonds Λ) Aout) *
      (fluctDomain S.P.hG S.g ρ).indicator 1 fun u ↦ H.stepChange S.P ℓ σ S.hLR S.W.sites
        V Vn S.g (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) Aout)
        (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u) :=
  rfl

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
  (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {α : Type*} [MeasurableSpace α]
  {V : α → Data G C.toScales} {Vn : α → GField G (C.cellNum n)}
  (hV : Measurable V) (hVn : Measurable Vn)
include hS hV hVn

/-- **The minimal configuration `U_{n+1}` of the step is Borel in the data and the field `V_n`**:
the data after the step are (`Measurable.data_withStep`), and the minimiser is a Borel function of
them (`MinimiserSetting.measurable_axialMinimiser`). -/
theorem measurable_stepMinimiser_comp :
    Measurable fun a ↦ H.stepMinimiser ℓ σ S.hLR S.W.sites (V a) (Vn a) := by
  have hd : Measurable fun a ↦ Data.afterStep H.cubeTest.hr n hk (V a) (Vn a) :=
    Measurable.data_withStep hV hVn ((measurable_stepAverage _ _ _ _).comp hVn)
  exact ((Data.continuous_background.measurable.comp hd).supportFieldExtend
    ((hS.measurable_axialMinimiser _ S.W).comp hd) :)

/-- **The boundary field `𝐇^{(n)}` of the step is Borel in the data and the field `V_n`**
(`Label.measurable_stepBoundaryFieldLie`). -/
theorem measurable_boundaryField_comp :
    Measurable fun a ↦ H.stepBoundaryChangeField S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) :=
  (Label.measurable_stepBoundaryFieldLie _ _ _ _).comp (S.measurable_stepMinimiser_comp hS hV hVn)

/-- **The change of variables `Ψ_{n+1}` is Borel in the data, the field `V_n` and the variable**
(`Scales.measurable_stepBoundaryChange`). -/
theorem measurable_stepChange_comp {A : α → S.unitBonds → LieSpace S.P.hG} (hA : Measurable A) :
    Measurable fun a ↦ H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) S.g (A a) := by
  exact ((Scales.measurable_stepBoundaryChange _ _ _ _).comp
    ((S.measurable_boundaryField_comp hS hV hVn).prodMk hA) :)

/-- **The set of the parameters at which the variable lies in `𝒜'` is Borel**
(`stepPreDomain_eq`, `measurable_change_comp`). -/
theorem measurableSet_preDomain_comp {A : α → S.unitBonds → LieSpace S.P.hG}
    (hA : Measurable A) : MeasurableSet {a | A a ∈ (S.withData (V a) (Vn a)).preDomain} := by
  have h₁ : MeasurableSet {a | ∀ u, S.g * ‖val (A a u)‖ < 1 / 64} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun u ↦ measurableSet_lt
      (measurable_const.mul ((continuous_norm.comp continuous_val).measurable.comp
        ((measurable_pi_apply u).comp hA))) measurable_const
  exact h₁.inter
    ((S.measurable_stepChange_comp hS hV hVn hA) (isOpen_boundaryDomain S.g).measurableSet)

/-- **The outer field `A^out = Ψ_{n+1}(A'^out)` is Borel in the data, the field `V_n` and the outer
variable.** -/
theorem measurable_outerField_comp {Λ : Finset (C.r (n + 1) hk).Idx}
    {Aout : α → σ.outerBonds Λ → LieSpace S.P.hG} (hAout : Measurable Aout) :
    Measurable fun a (u : σ.outerBonds Λ) ↦ H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a)
      S.g (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (Aout a))
      (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u) :=
  measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp (S.measurable_stepChange_comp hS hV hVn
    ((LinearMap.continuous_of_finiteDimensional
      (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ))).measurable.comp hAout))

/-- **The set of the parameters at which the outer variable lies in `𝒜'_out` is Borel.** -/
theorem measurableSet_outerPreDomain_comp {Λ : Finset (C.r (n + 1) hk).Idx}
    {Aout : α → σ.outerBonds Λ → LieSpace S.P.hG} (hAout : Measurable Aout) :
    MeasurableSet {a | Aout a ∈ (S.withData (V a) (Vn a)).outerPreDomain Λ} :=
  S.measurableSet_preDomain_comp hS hV hVn
    ((LinearMap.continuous_of_finiteDimensional
      (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ))).measurable.comp hAout)

/-- **The weight of a region is Borel in the data, the field `V_n` and the field it reads**:
`χ'^{loc}_n(S_{n+1})` reads the field `V^{(n)}_𝖸` (`DomainSeq.measurable_localisedField`) and the
reference fields of the cubes (`measurable_evaluationField`), Borel functions of `U_{n+1}` and of
`V_n`. -/
theorem measurable_regionChangeWeight_comp (t t' : ℝ≥0∞) (X R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx)
    {B : α → Fin 4 × Site (C.cellNum n) → LieSpace S.P.hG} (hB : Measurable B) :
    Measurable fun a ↦ (S.withData (V a) (Vn a)).regionChangeWeight t t' X R Λ (B a) := by
  have ha (b : Fin 4 × Site (C.cellNum n)) :
      Measurable fun a ↦ fluctMagnitude S.g (B a) b :=
    (continuous_fluctMagnitude_apply S.g b).measurable.comp hB
  have hU := S.measurable_stepMinimiser_comp hS hV hVn
  have hY : Measurable fun a ↦ H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) := by
    exact ((DomainSeq.measurable_localisedField (ℓ.step σ S.hLR).toDomainSeq
      S.P.toBoundaryNumbers ((ℓ.step σ S.hLR).boundaryRegion n) n hk).comp
      (((measurable_fieldAverage C.toScales S.P.hr (n + 1) hk).comp hU).prodMk
        ((measurable_fieldAverage C.toScales S.P.hr n hk.le).comp hU)) :)
  have hR : Measurable fun a (c : (C.s (n + 1) hk).Idx) ↦
      H.stepReferenceField n hk c (Vn a) :=
    measurable_pi_iff.2 fun c ↦ (measurable_evaluationField n hk
      (hS.measurable_cubeMinimiser hk c)).comp ((Measurable.of_eval
        (measurable_cubeData C H.cubeTest.hr (n + 1) hk)).comp
          ((measurable_stepAverage _ _ _ _).comp hVn))
  have hD : Measurable fun a ↦ localDeviationProduct hk H.κs (H.ϑ n) S.g (B a)
      (H.stepLocalisedField S.P ℓ σ S.hLR S.W.sites (V a) (Vn a))
      (fun c ↦ H.stepReferenceField n hk c (Vn a)) S.testCubes :=
    measurable_localDeviationProduct (H.ϑ n) S.g (fun b ↦ (measurable_pi_apply b).comp hB)
      hY hR _
  rw [funext fun a ↦ S.regionChangeWeight_withData (V a) (Vn a) t t' X R Λ (B a)]
  exact (CubeSystem.measurable_regionIndicator _ R ha t' Λ).mul
    (((measurable_fluctPassProduct ha t X).mul (measurable_fluctFailProduct ha t R)).mul hD)

/-- **`det DΨ_{n+1}` is Borel in the data, the field `V_n` and the variable where `Ψ_{n+1}` is
differentiable** (`measurable_det_fderiv_comp`, the family `Ψ_{n+1}` being Borel jointly,
`measurable_stepChange_comp`). -/
theorem measurable_det_fderiv_stepChange_comp {A : α → S.unitBonds → LieSpace S.P.hG}
    (hA : Measurable A)
    (hd : ∀ a, DifferentiableAt ℝ (H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) S.g)
      (A a)) :
    Measurable fun a ↦
      (fderiv ℝ (H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) S.g) (A a)).det := by
  have hf : Measurable (Function.uncurry
      fun a ↦ H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) S.g) :=
    S.measurable_stepChange_comp hS (hV.comp measurable_fst) (hVn.comp measurable_fst)
      measurable_snd
  exact measurable_det_fderiv_comp (𝕜 := ℝ) hf hA hd

/-- **The outer factor of the term of a region is Borel in the data, the field `V_n` and the outer
variable where `Ψ_{n+1}` is differentiable at the outer variable**: `|det DΨ_{n+1}|`
(`measurable_det_fderiv_stepChange_comp`), the weight of the region
(`measurable_regionChangeWeight_comp`) and the indicator of the domain at the outer field
(`measurable_outerField_comp`). -/
theorem measurable_regionOuterFactor_comp {Λ : Finset (C.r (n + 1) hk).Idx} (t t' : ℝ≥0∞)
    (X R : Finset (C.s (n + 1) hk).Idx) (ρ : ℝ)
    {Aout : α → σ.outerBonds Λ → LieSpace S.P.hG} (hAout : Measurable Aout)
    (hd : ∀ a, DifferentiableAt ℝ (H.stepChange S.P ℓ σ S.hLR S.W.sites (V a) (Vn a) S.g)
      (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (Aout a))) :
    Measurable fun a ↦ (S.withData (V a) (Vn a)).regionOuterFactor Λ t t' X R ρ (Aout a) := by
  have hext : Measurable fun a ↦
      extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (Aout a) :=
    (LinearMap.continuous_of_finiteDimensional
      (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ))).measurable.comp hAout
  have hfl : Measurable fun a ↦ C.fluctOnBonds n hk (σ.outerBonds Λ) (Aout a) :=
    measurable_pi_iff.2 fun b ↦ (Scales.continuous_fluctOnBonds_apply b).measurable.comp hAout
  rw [funext fun a ↦ S.regionOuterFactor_withData (V a) (Vn a) t t' X R ρ (Aout a)]
  have h₁ := (S.measurable_det_fderiv_stepChange_comp hS hV hVn hext hd).abs
  have h₂ := S.measurable_regionChangeWeight_comp hS hV hVn t t'
    (X \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ hfl
  have h₃ : Measurable fun a ↦ (fluctDomain S.P.hG S.g ρ).indicator
      (1 : (σ.outerBonds Λ → LieSpace S.P.hG) → ℝ) fun u ↦ H.stepChange S.P ℓ σ S.hLR
        S.W.sites (V a) (Vn a) S.g
        (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (Aout a))
        (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u) :=
    (Measurable.indicator measurable_const (measurableSet_fluctDomain _ _)).comp
      (S.measurable_outerField_comp hS hV hVn hAout)
  exact (h₁.mul h₂).mul h₃

/-- **The integral over the inner variable of the term of a region is Borel in the data, the field
`V_n` and the outer variable**, for a family of functions of the fluctuation which is Borel
jointly in the parameter and the fluctuation: the integrand is Borel in the parameter and the
inner variable (`measurable_outerField_comp`, `measurable_fluctPassProduct`), and so is its
integral (`StronglyMeasurable.integral_prod_right'`). -/
theorem measurable_regionInnerIntegral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Λ : Finset (C.r (n + 1) hk).Idx} (t : ℝ≥0∞) {f : α → (S.unitBonds → LieSpace S.P.hG) → E}
    (hf : Measurable (Function.uncurry f)) {Aout : α → σ.outerBonds Λ → LieSpace S.P.hG}
    (hAout : Measurable Aout) :
    Measurable fun a ↦ (S.withData (V a) (Vn a)).regionInnerIntegral Λ t (f a) (Aout a) := by
  have hio := (σ.continuous_innerOuterFluct S.P.hG Λ).measurable
  have hχ : Measurable fun p : α × (σ.innerBonds Λ → LieSpace S.P.hG) ↦
      fluctPassProduct hk t (fluctMagnitude S.g (S.fluct
        (σ.innerOuterFluct S.P.hG Λ p.2 (Aout p.1))))
        (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) :=
    measurable_fluctPassProduct (fun b ↦ (continuous_fluctMagnitude_apply S.g b).measurable.comp
      ((measurable_pi_iff.2 fun b' ↦ (Scales.continuous_fluctOnBonds_apply b').measurable).comp
        (hio.comp (measurable_snd.prodMk (hAout.comp measurable_fst))))) t _
  have hF : Measurable fun p : α × (σ.innerBonds Λ → LieSpace S.P.hG) ↦
      f p.1 (σ.innerOuterFluct S.P.hG Λ p.2 fun u ↦ H.stepChange S.P ℓ σ S.hLR S.W.sites
        (V p.1) (Vn p.1) S.g (extendFluct S.P.hG (σ.outerBonds_subset_stepUnitBonds Λ) (Aout p.1))
        (bondInclusion (σ.outerBonds_subset_stepUnitBonds Λ) u)) :=
    hf.comp (measurable_fst.prodMk (hio.comp (measurable_snd.prodMk
      ((S.measurable_outerField_comp hS hV hVn hAout).comp measurable_fst))))
  exact ((hχ.smul hF).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
