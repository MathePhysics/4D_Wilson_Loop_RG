module

public import CoreLean.WilsonLoop.Proof.FreshKernel
public import CoreLean.WilsonLoop.Proof.RetainedOperationState
public import CoreLean.WilsonLoop.Proof.RetainedState
public import CoreLean.WilsonLoop.Proof.StepSettingIndependence
public import CoreLean.WilsonLoop.Proof.StepStateLocality

/-!
# The step as a kernel on the retained states — Core `lem:step-term`, `thm:step-density`

The retained state of a term (`CoreTerm.retainedState`) consists of its block field, its live data
and its outer variables on the outer bonds. One new term of a step, tested against its retained
state, integrates to a kernel on the old term. The kernel is a function of the label and of the
retained state of the old term, so the law of the retained states of the new terms depends on the
old terms only through the law of theirs.

## Main definitions

* `HistoryTests.stepState`: the retained state of a new term from the old data and record and the
  fields `V^{out}_n`, `W` and `A'^{out}`.
* `HistoryTests.StepIdentitySetting.stepOuterReading`: the outer variable, read off the block field
  and the live data.
* `HistoryTests.StepIdentitySetting.stepRetainedKernel`: the kernel of one new term.
* `CoreTerm.recordedStepTerm`: the new term with its outer variable recorded.

## Main statements

* `CoreTerm.StepFactorHyp.integral_recordedStepTerm_retained`: the kernel identity of one new term,
  and `CoreTerm.StepFactorHyp.integral_recordedStepTerm_mulFactor_retained` with the factor of a
  history.
* `CoreTerm.StepFactorHyp.integral_recordedStepTerm_retained_eq`: the component form does not
  matter.

## Implementation notes

* The step overwrites the layer `n` of the data by the block field and reads the other layers on
  `Label.oldDataBonds` (`Proof/StepStateLocality.lean`), so live data suffice.
* The outer variable is a Borel function of the data and the block field by Lusin–Souslin
  (`HistoryTests.StepIdentitySetting.exists_measurable_stepOuterAt_withData`).
  `stepRetainedKernel_eq_of_readsStepOuter` shows that the kernel does not depend on this choice.
* The old term enters through `StateLocal`, `StepFactorHyp`, `HasHistorySupport` and the
  integrability of its integrand. Positivity and `ComponentLocal` are not used.

## References

* Core `lem:step-term`, `thm:step-density`, `thm:step-identity`, `def:density`,
  `prop:boundary-change`(ii). [WL] `eq:history-factor`, `prop:step-identity`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

variable [CompactSpace G.carrier]

/-! ### The retained state of a new term -/

namespace HistoryTests

variable (H : HistoryTests C G) {ℓ : Label C n} {hk : n < C.k}
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (q : ℓ.StepTermIndex hk)

/-- The retained state of the new term of `q = (Ω_{n+1}, 𝖱, Λ_{n+1})` (Core `lem:step-term`): the
block field `(W, M(V^{out}_n))`, the live data of the new sequence, and the old record with the
outer variable at the index `n + 1`, cut to the outer bonds of the new label. -/
def stepState (V : Data G C.toScales) (A : ScaleForms N C.size)
    (w : (ℓ.stepCoordinateSets hLR q.region).coarse → G.carrier) (Vo : GField G (C.cellNum n))
    (Aout : q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG) : RetainedSpace N C G (n + 1) :=
  (H.stepNewField ℓ hLR q.region w Vo,
    (ℓ.step q.choice hLR).liveData (H.stepNewData ℓ hLR q.region V w Vo),
    (ℓ.step q.choice hLR).outerFluct
      (Function.update A (n + 1) (CoreTerm.fluctForm hk (q.choice.outerBonds q.newΛ) Aout)))

variable {H hLR q}

/-- The retained state of a new term reads the old data on the old layers, the old record on the
outer bonds of the old label, and `V^{out}_n` off `𝖻(Ω_{n+1})` (Core `lem:step-term`). -/
theorem stepState_congr {V V' : Data G C.toScales} {A A' : ScaleForms N C.size}
    {Vo Vo' : GField G (C.cellNum n)}
    (hV : Set.EqOn V.toBond V'.toBond ℓ.oldDataBonds) (hA : ℓ.outerFluct A = ℓ.outerFluct A')
    (h : Vo' ∈ GField.extensions (C.stepBonds hk q.region) Vo)
    (w : (ℓ.stepCoordinateSets hLR q.region).coarse → G.carrier)
    (Aout : q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG) :
    H.stepState hLR q V A w Vo Aout = H.stepState hLR q V' A' w Vo' Aout := by
  refine Prod.ext (H.stepNewField_congr h).symm (Prod.ext ?_ ?_)
  · exact Label.liveData_eq_iff.2 fun b hb ↦ eqOn_stepNewData hV h
      ((congrArg (b ∈ DomainSeq.dataBonds · (n + 1)) (ℓ.toDomainSeq_step q.choice)).mp hb)
  · dsimp only [stepState]
    rw [← Label.outerFluct_step_outerFluct q.choice hLR A, hA, Label.outerFluct_step_outerFluct]

/-- At the averages of `V_n` the block field is `M(V_n)` and the data are those of Core
`lem:old-tests`(ii) at `V_n`. -/
theorem stepState_restrict_stepAverage (V : Data G C.toScales) (A : ScaleForms N C.size)
    (Vn : GField G (C.cellNum n)) (Aout : q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG) :
    H.stepState hLR q V A (GField.restrict _ (stepAverage C.toScales H.cubeTest.hr n hk Vn)) Vn
        Aout =
      (stepAverage C.toScales H.cubeTest.hr n hk Vn,
        (ℓ.step q.choice hLR).liveData (Data.afterStep H.cubeTest.hr n hk V Vn),
        (ℓ.step q.choice hLR).outerFluct (Function.update A (n + 1)
          (CoreTerm.fluctForm hk (q.choice.outerBonds q.newΛ) Aout))) := by
  rw [stepState, stepNewData_restrict_stepAverage, stepNewField, GField.glue_restrict]

/-- The retained state of a new term is a Borel function of its arguments (Core, implicit in
`lem:step-term`). -/
theorem measurable_stepState_comp {α : Type*} [MeasurableSpace α] {V : α → Data G C.toScales}
    {A : α → ScaleForms N C.size} {w : α → (ℓ.stepCoordinateSets hLR q.region).coarse → G.carrier}
    {Vo : α → GField G (C.cellNum n)}
    {Aout : α → q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG}
    (hV : Measurable V) (hA : Measurable A) (hw : Measurable w) (hVo : Measurable Vo)
    (hAout : Measurable Aout) :
    Measurable fun x ↦ H.stepState hLR q (V x) (A x) (w x) (Vo x) (Aout x) :=
  ((H.measurable_stepNewField ℓ hLR q.region).comp (hw.prodMk hVo)).prodMk
    (((Label.measurable_liveData _).comp (H.measurable_stepNewData_comp hV hw hVo)).prodMk
      ((Label.measurable_outerFluct _).comp
        ((measurable_update' (a := n + 1) (X := fun _ ↦ Form1 N C.size)).comp
          (hA.prodMk ((CoreTerm.measurable_fluctForm hk _).comp hAout)))))

end HistoryTests

/-! ### The kernel -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  (hT : T.HasReferenceFamilies) (q : ℓ.StepTermIndex hk)

/-- A Borel map of the data, the fixed field and the block field that returns the outer variable of
the new term of `q` at all data and fixed fields (Core `prop:boundary-change`(ii)). -/
def IsStepOuterReading (a : (Data G C.toScales × GField G (C.cellNum n)) × GField G (C.cellNum n) →
    q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG) : Prop :=
  Measurable a ∧ ∀ V F, (T.withData V F (hT _ _)).ReadsStepOuter q.region q.R q.newΛ
    fun Vn ↦ a ((V, F), Vn)

open scoped Classical in
/-- The outer variable `A'^{out}` of the new term of `q`, read off the data and the block field,
which also serves as the fixed field (Core `prop:boundary-change`(ii), `lem:step-term`). It is `0`
if no Borel map returns the outer variable; under the hypotheses of `prop:boundary-change` there is
one (`readsStepOuter_stepOuterReading`). -/
def stepOuterReading (V : Data G C.toScales) (Vn : GField G (C.cellNum n)) :
    q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG :=
  if h : ∃ a, T.IsStepOuterReading hT q a then h.choose ((V, Vn), Vn) else 0

/-- The reading of the outer variable is Borel (Core, implicit in `lem:step-term`). -/
theorem measurable_stepOuterReading :
    Measurable fun p : Data G C.toScales × GField G (C.cellNum n) ↦
      T.stepOuterReading hT q p.1 p.2 := by
  unfold stepOuterReading
  split_ifs with h
  · exact h.choose_spec.1.comp (measurable_id.prodMk measurable_snd)
  · exact measurable_const

variable {T q}

/-- The reading of the outer variable from any data that agree on the old layers, at the setting of
given data and a given fixed field (Core `prop:boundary-change`(ii), `lem:step-term`). -/
theorem readsStepOuter_stepOuterReading {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull q.region) {V : Data G C.toScales}
    {V₀ : GField G (C.cellNum n) → Data G C.toScales}
    (hV₀ : ∀ Vn, Set.EqOn V.toBond (V₀ Vn).toBond ℓ.oldDataBonds) (F : GField G (C.cellNum n)) :
    (T.withData V F (hT _ _)).ReadsStepOuter q.region q.R q.newΛ
      fun Vn ↦ T.stepOuterReading hT q (V₀ Vn) Vn := by
  have h : ∃ a, T.IsStepOuterReading hT q a := by
    obtain ⟨a, ha, hr⟩ := T.exists_measurable_stepOuterAt_withData q.region
      (fun p : Data G C.toScales × GField G (C.cellNum n) ↦ hT p.1 p.2) measurable_fst
      measurable_snd hB hN hΛn q.R_subset q.newΛ
    exact ⟨a, ha, fun V F ↦ hr (by_contra fun h ↦
      CubeSystem.notMem_cascadeRegions_of_not_subset h q.newΛ_mem_cascadeRegions) (V, F)⟩
  have he (V Vn) : T.stepOuterReading hT q V Vn = h.choose ((V, Vn), Vn) := by
    rw [stepOuterReading, dite_eq_left h]
  simp only [he]
  exact readsStepOuter_withData hT h.choose_spec.2 hV₀ F

variable (T q)

/-- The retained state of the new term of `q` as a function of the retained state of the old term
(Core `lem:step-term`), where the outer variable is read off the old state. -/
def stepRetainedState (ω : RetainedSpace N C G n) : RetainedSpace N C G (n + 1) :=
  H.stepState T.hLR q ω.2.1 ω.2.2 (T.stepCoarseAt q.region ω.1) ω.1
    (T.stepOuterReading hT q ω.2.1 ω.1)

/-- The kernel of the new term of `q` on the retained states (Core `lem:step-term`, "The change of
variables"): the weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at the block field, times the test at the
retained state of the new term. It reads the label, the setting and the retained state only. -/
def stepRetainedKernel (t' : ℝ≥0∞) (g : RetainedSpace N C G (n + 1) → ℂ)
    (ω : RetainedSpace N C G n) : ℂ :=
  ((T.withData ω.2.1 ω.1 (hT _ _)).stepPreimageWeight q.region q.R t' q.newΛ ω.1 : ℂ) *
    g (T.stepRetainedState hT q ω)

/-- The new retained state is a Borel function of the old one (Core, implicit in
`lem:step-term`). -/
theorem measurable_stepRetainedState : Measurable (T.stepRetainedState hT q) :=
  have h₁ : Measurable fun ω : RetainedSpace N C G n ↦ ω.1 := measurable_fst
  have h₂ : Measurable fun ω : RetainedSpace N C G n ↦ ω.2.1 := measurable_fst.comp measurable_snd
  measurable_stepState_comp h₂ (measurable_snd.comp measurable_snd)
    (T.measurable_stepCoarseAt q.region h₁) h₁
    ((T.measurable_stepOuterReading hT q).comp (h₂.prodMk h₁))

/-- The kernel of a Borel test is Borel (Core, implicit in `lem:step-term`). -/
theorem measurable_stepRetainedKernel (t' : ℝ≥0∞) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) : Measurable (T.stepRetainedKernel hT q t' g) :=
  have h₁ : Measurable fun ω : RetainedSpace N C G n ↦ ω.1 := measurable_fst
  (Complex.measurable_ofReal.comp (T.measurable_stepPreimageWeight_withData q.region
    (fun ω : RetainedSpace N C G n ↦ hT ω.2.1 ω.1) (measurable_fst.comp measurable_snd) h₁ h₁
      q.R t' q.newΛ)).mul (hg.comp (T.measurable_stepRetainedState hT q))

/-- One number bounds the kernels of all tests by the bounds of the tests (Core
`lem:step-term`). -/
theorem exists_norm_stepRetainedKernel_le :
    ∃ b : ℝ, ∀ (t' : ℝ≥0∞) (g : RetainedSpace N C G (n + 1) → ℂ) (M : ℝ), (∀ ω, ‖g ω‖ ≤ M) →
      ∀ ω, ‖T.stepRetainedKernel hT q t' g ω‖ ≤ b * M := by
  obtain ⟨b, hb⟩ := H.exists_forall_abs_stepRegionWeight_le ℓ q.region.1 T.g
  refine ⟨b, fun t' g M hg ω ↦ ?_⟩
  have hw : ‖((T.withData ω.2.1 ω.1 (hT _ _)).stepPreimageWeight q.region q.R t' q.newΛ ω.1 : ℂ)‖
      ≤ b := by
    rw [Complex.norm_real, Real.norm_of_nonneg (stepPreimageWeight_nonneg ..)]
    exact ((T.withData ω.2.1 ω.1 (hT _ _)).stepPreimageWeight_le q.region q.R_subset t' q.newΛ
      ω.1).trans ((le_abs_self _).trans (hb ω.1))
  rw [stepRetainedKernel, norm_mul]
  exact mul_le_mul hw (hg _) (norm_nonneg _) ((norm_nonneg _).trans hw)

variable {T q}

/-- The kernel is the weight of the region times the test at the retained state formed with any map
`a` that returns the outer variable at the data and the block field of the state (Core
`prop:boundary-change`(ii)): the choice of the reading does not matter. -/
theorem stepRetainedKernel_eq_of_readsStepOuter {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull q.region) (t' : ℝ≥0∞) (g : RetainedSpace N C G (n + 1) → ℂ)
    (ω : RetainedSpace N C G n)
    {a : GField G (C.cellNum n) → q.choice.outerBonds q.newΛ → LieSpace H.cubeTest.hG}
    (ha : (T.withData ω.2.1 ω.1 (hT _ _)).ReadsStepOuter q.region q.R q.newΛ a) :
    T.stepRetainedKernel hT q t' g ω =
      ((T.withData ω.2.1 ω.1 (hT _ _)).stepPreimageWeight q.region q.R t' q.newΛ ω.1 : ℂ) *
        g (H.stepState T.hLR q ω.2.1 ω.2.2 (T.stepCoarseAt q.region ω.1) ω.1 (a ω.1)) := by
  by_cases h : (T.withData ω.2.1 ω.1 (hT _ _)).stepPreimageWeight q.region q.R t' q.newΛ ω.1 = 0
  · rw [stepRetainedKernel, h, Complex.ofReal_zero, zero_mul, zero_mul]
  obtain ⟨hI, hP⟩ := plaquetteTestProduct_fibreField_ne_zero h
  have hΛ : q.newΛ ⊆ C.cascadeStart hk q.region q.R := by_contra fun h ↦
    CubeSystem.notMem_cascadeRegions_of_not_subset h q.newΛ_mem_cascadeRegions
  have he := (T.withData ω.2.1 ω.1 (hT _ _)).reads_unique hB hN hΛn q.R_subset hΛ
    (readsStepOuter_stepOuterReading hT hB hN hΛn (fun _ _ _ ↦ rfl) ω.1) ha hI hP
  rw [stepRetainedKernel, stepRetainedState, ← he]

end HistoryTests.StepIdentitySetting

/-! ### The factor of a history -/

namespace Label

variable (ℓ : Label C n) (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales) (a : ℝ)

/-- The factor `exp(a A(φ_n, U_n))` of a history (Core `thm:step-density`, [WL]
`eq:history-factor`) as a function of the retained state, with the cut-off function of the label
and the background of the label at the data of the state. -/
def retainedHistoryFactor (ω : RetainedSpace N C G n) : ℂ :=
  Complex.exp (a * weightedAction (ℓ.cutoff n) (ℓ.backgroundField P 𝔱 ω.2.1).toConfig)

/-- The factor of a history is a Borel function of the retained state (Core
`thm:step-density`). -/
theorem measurable_retainedHistoryFactor : Measurable (ℓ.retainedHistoryFactor P 𝔱 a) :=
  Complex.measurable_exp.comp (measurable_const.mul
    (((continuous_weightedAction _).comp GField.continuous_toConfig).measurable.comp
      ((ℓ.measurable_backgroundField P 𝔱).comp (measurable_fst.comp measurable_snd))))

/-- The factor of a history is bounded on the retained states (Core `thm:step-density`), by the
bound of the weighted action. -/
theorem exists_norm_retainedHistoryFactor_le :
    ∃ b : ℝ, ∀ ω, ‖ℓ.retainedHistoryFactor P 𝔱 a ω‖ ≤ b := by
  refine ⟨Real.exp (|a| * (12 * ∑ x, |ℓ.cutoff n x|)), fun ω ↦ ?_⟩
  rw [retainedHistoryFactor, Complex.norm_exp]
  refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_weightedAction_le _ (ℓ.backgroundField P 𝔱 ω.2.1).isGaugeField_toConfig) (abs_nonneg _)

end Label

/-! ### The new term with its outer variable recorded -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests HistoryTests.StepIdentitySetting

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ}
  {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies}

section Region

variable {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
  (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))

/-- The term of Core `thm:step-density` and the term of the raw step with its outer variable
recorded have the same retained state (Core `lem:step-term`, `def:density`). -/
theorem retainedState_stepNewTerm_eq
    {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
    {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
    {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
    {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} :
    (stepNewTerm hΛ w F hF 𝒜 S hS).retainedState =
      ((t.stepTerm c f T hT Ω R t' Λ hm).withFluct (t.stepFluct c f T Ω R Λ)
        measurable_stepFluct).retainedState := rfl

/-- Recording the outer variable does not change the weighted measure of a term with the factor of
a history ([WL] `eq:history-factor`, Core `thm:step-density`). -/
theorem weighted_mulFactor_withFluct (a : ℝ) :
    (((t.stepTerm c f T hT Ω R t' Λ hm).withFluct (t.stepFluct c f T Ω R Λ)
        measurable_stepFluct).mulFactor a).weighted =
      ((t.stepTerm c f T hT Ω R t' Λ hm).mulFactor a).weighted := rfl

end Region

variable (t c f T hT)

/-- The new term of `q = (Ω_{n+1}, 𝖱, Λ_{n+1})` with its outer variable recorded at the index
`n + 1` (Core `lem:step-term`, `def:step-operation`). The fresh density of a run has these terms
(`Density.term_stepOptWithFluct`). -/
abbrev recordedStepTerm (q : t.label.StepTermIndex hk) (t' : ℝ≥0∞) : CoreTerm C G (n + 1) :=
  (t.newStepTerm c f T hT q.region q.R t' q.newΛ).withFluct
    (t.stepFluct c f T q.region q.R q.newΛ) measurable_stepFluct

variable {t c f T hT} {q : t.label.StepTermIndex hk} {t' : ℝ≥0∞}

/-- The retained state of a new term at a field `(φ, V^{out}_n, W, A'^{out})` (Core
`lem:step-term`). -/
theorem retainedState_recordedStepTerm (y : t.stepTermField c f T q.region q.R q.newΛ) :
    (t.recordedStepTerm c f T hT q t').retainedState y =
      c.historyTests.stepState T.hLR q (f.fibreData (stepTermFibre y))
        (t.fluct (t.stepTermBase c f T q.region q.R q.newΛ y)) (stepTermW y) (stepTermOutField y)
        (stepTermAout y) := rfl

/-- The factor of a history at a new term is a function of the label and the retained state (Core
`thm:step-density`, [WL] `eq:history-factor`): it reads the background, which the live data
determine. -/
theorem historyFactor_recordedStepTerm (a : ℝ)
    (y : (t.recordedStepTerm c f T hT q t').Field) :
    (t.recordedStepTerm c f T hT q t').historyFactor a y =
      (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a
        ((t.recordedStepTerm c f T hT q t').retainedState y) := by
  refine (historyFactor_newStepTerm t c f T hT q.region q.R t' q.newΛ a y).trans ?_
  exact congrArg (fun U : GField G C.size ↦ Complex.exp (a * weightedAction
    ((t.label.step q.choice T.hLR).cutoff (n + 1)) U.toConfig))
      (Label.backgroundField_liveData _ _ _).symm

omit [NeZero N] in
/-- The old data on a fibre and the live data at a field of the old term agree on the old layers
(Core `def:density`(i), (iv)), for a state that reads the fields of the components. -/
theorem eqOn_fibreData_liveData (hs : f.StateLocal) (x : t.Field) :
    Set.EqOn (f.fibreData (f.split x).2).toBond (t.label.liveData (t.data x)).toBond
      t.label.oldDataBonds := by
  rw [hs.data_eq x (f.fibrePoint (f.split x).2 1) (by simp)]
  exact t.label.eqOn_liveData_update _ _

omit [NeZero N] in
/-- The block field of a field of the old term is the fixed field of its fibre off the Haar bonds
(Core `def:density`(iv)). -/
theorem toBlock_mem_extensions (x : t.Field) :
    t.toBlock x ∈ GField.extensions t.haarBonds (f.rest (f.split x).2) := by
  rw [f.toBlock_eq]
  exact GField.glue_mem_extensions _ _ _

variable (hT)

/-- The weight of `(Ω_{n+1}, 𝖱, Λ_{n+1})` at a field of the old term reads the old data through the
live data, and no other field of the components (Core `def:step-weights`, `lem:step-term`). -/
theorem stepPreimageWeight_componentFibre (hs : f.StateLocal) (x : t.Field)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    (T.componentFibre hT f (f.split x).2).stepPreimageWeight Ω R t' Λ (t.toBlock x) =
      (T.withData (t.label.liveData (t.data x)) (t.toBlock x) (hT _ _)).stepPreimageWeight Ω R t' Λ
        (t.toBlock x) :=
  stepPreimageWeight_withData_congr hT (eqOn_fibreData_liveData hs x) (toBlock_mem_extensions x)
    R t' Λ

/-- The test of the retained state of a new term moves into the integrand of the old term (Core
`lem:step-term`, "The change of variables"; [WL] `prop:step-identity`): at every field, the test
times the integrand of the new term is the integrand of the new term of the old term with the
factor `g (stepRetainedState)`. -/
theorem StepFactorHyp.mul_stepTermIntegrand_retained (h : t.StepFactorHyp c T) (hs : f.StateLocal)
    {g : RetainedSpace N C G (n + 1) → ℂ}
    (hW : Measurable fun x ↦ g (T.stepRetainedState hT q (t.retainedState x)))
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    g ((t.recordedStepTerm c f T hT q t').retainedState y) *
        t.stepTermIntegrand c f T hT q.region q.R t' q.newΛ y =
      (t.mulIntegrand _ hW).stepTermIntegrand c (f.mulIntegrand _ hW) T hT q.region q.R t' q.newΛ
        y := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  obtain ⟨φ, Vout, w, Aout⟩ := y
  let V₀ (Vn : GField G (C.cellNum n)) : Data G C.toScales :=
    t.label.liveData (Function.update (f.fibreData φ) n Vn)
  have hread := readsStepOuter_stepOuterReading (q := q) hT hB hN (h.boundaryHull_subset q.region)
    (V₀ := V₀) (fun Vn ↦ t.label.eqOn_liveData_update (f.fibreData φ) Vn) (f.rest φ)
  refine ((T.componentFibre hT f φ).mul_stepTermIntegrand_eq_of_readsStepOuter
    (f.fibreReducedIntegrand c φ) (fun _ ↦ hread)
    (fun p ↦ g (c.historyTests.stepState T.hLR q (f.fibreData φ) (t.fluct (f.fibrePoint φ 1))
      p.1.2 (GField.glue _ p.1.1 (f.rest φ)) p.2)) Vout w Aout).trans ?_
  refine stepTermIntegrand_congr_of_extensions (T := T.componentFibre hT f φ) (fun Vn hVn ↦ ?_)
    q.region q.R t' q.newΛ w Vout Aout
  rw [fibreReducedIntegrand_mulIntegrand, mul_comm]
  refine congrArg (fun ω ↦ f.fibreReducedIntegrand c φ Vn * g ω) ?_
  have hx : t.toBlock (f.fibrePoint φ (GField.restrict t.haarBonds Vn)) = Vn :=
    toBlock_fibrePoint_restrict_of_mem_extensions φ hVn
  rw [stepRetainedState, retainedState_snd_fst, retainedState_snd_snd, retainedState_fst, hx,
    hs.data_fibrePoint_restrict φ hVn]
  refine stepState_congr (t.label.eqOn_liveData_update _ Vn) ?_
    ((T.componentFibre hT f φ).mem_extensions_outField_restrict q.region hVn) _ _
  rw [hs.fluct_fibrePoint φ (GField.restrict t.haarBonds Vn) 1]
  exact Label.outerFluct_congr fun i μ x hb ↦ (hb.outerFluct_apply _).symm

/-- **The kernel identity of one new term on the retained states** (Core `lem:step-term`, "The
change of variables"; `thm:step-density`): the integral of a bounded Borel test `g` of the retained
state of the new term of `q` against its integrand is the integral, against the integrand of the
old term, of the kernel of `g` at the retained state of the old term.  The kernel reads the label
and the setting, and neither the component form nor any other datum of the old term.

The hypotheses on the old term are met on both sides of the comparison of a history with a run of
the construction. For the terms of a history they are `stepData_factorHyp_historyDensity`,
`hasHistorySupport_historyDensity`, `integrable_historyDensity` and `stateLocal_historyForm`. For
the terms of a run of Core `thm:inductive` they are clauses of its densities:
`IsConstructed.stateLocal`, and `HasHistorySupport`, integrability and the bound of `StepFactorHyp`
for the term of a density. -/
theorem StepFactorHyp.integral_recordedStepTerm_retained (h : t.StepFactorHyp c T)
    (hs : f.StateLocal) (hh : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (ht' : t' ≤ c.historyTests.ϑ n) {g : RetainedSpace N C G (n + 1) → ℂ} (hg : Measurable g)
    (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, (t.recordedStepTerm c f T hT q t').integrand y *
        g ((t.recordedStepTerm c f T hT q t').retainedState y)
        ∂(t.recordedStepTerm c f T hT q t').measure =
      ∫ x, t.integrand x * T.stepRetainedKernel hT q t' g (t.retainedState x) ∂t.measure := by
  have hW : Measurable fun x ↦ g (T.stepRetainedState hT q (t.retainedState x)) :=
    hg.comp ((T.measurable_stepRetainedState hT q).comp t.measurable_retainedState)
  obtain ⟨b, hb⟩ := hgb
  have hWb : ∃ b, ∀ x, ‖g (T.stepRetainedState hT q (t.retainedState x))‖ ≤ b := ⟨b, fun _ ↦ hb _⟩
  have hintW : Integrable (t.mulIntegrand _ hW).integrand t.measure :=
    hint.mul_bdd hW.aestronglyMeasurable (ae_of_all _ fun _ ↦ hb _)
  have key := (h.mulIntegrand hW hWb).integral_mul_stepTermIntegrand (f := f.mulIntegrand _ hW) hT
    (hh.mulIntegrand _ hW) hintW ht' q.region q.R_subset q.newΛ (g := fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ norm_one.le⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) (key.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  · refine (mul_comm _ _).trans (Eq.trans ?_ (one_mul _).symm)
    refine Eq.trans (congrArg (_ * ·) ?_) (h.mul_stepTermIntegrand_retained hT hs hW y)
    exact integrand_newStepTerm_of_measurable (h.measurable hT q.region q.R q.newΛ) y
  · have hw := stepPreimageWeight_componentFibre (f := f) hT hs x q.region q.R t' q.newΛ
    refine Eq.trans (b := ((_ : ℝ) : ℂ) * 1 * (t.integrand x * _))
      (congrArg (fun u : ℝ ↦ (u : ℂ) * 1 * (t.integrand x * g (T.stepRetainedState hT q
        (t.retainedState x)))) hw) ?_
    rw [mul_one, mul_left_comm]
    rfl

/-- The kernel identity of one new term with the factor of a history (Core `thm:step-density`, [WL]
`eq:history-factor`): the factor goes into the test, as a function of the new label and the new
retained state. -/
theorem StepFactorHyp.integral_recordedStepTerm_mulFactor_retained (h : t.StepFactorHyp c T)
    (hs : f.StateLocal) (hh : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (ht' : t' ≤ c.historyTests.ϑ n) (a : ℝ) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, ((t.recordedStepTerm c f T hT q t').mulFactor a).integrand y *
        g ((t.recordedStepTerm c f T hT q t').retainedState y)
        ∂(t.recordedStepTerm c f T hT q t').measure =
      ∫ x, t.integrand x * T.stepRetainedKernel hT q t' (fun ω ↦
        (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a ω * g ω)
          (t.retainedState x) ∂t.measure := by
  obtain ⟨b, hb⟩ := hgb
  obtain ⟨b', hb'⟩ := (t.label.step q.choice T.hLR).exists_norm_retainedHistoryFactor_le
    c.cubeTest c.historyTests.𝔱 a
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_))
    (h.integral_recordedStepTerm_retained hT hs hh hint ht'
      ((Label.measurable_retainedHistoryFactor _ _ _ a).mul hg) ⟨b' * b, fun ω ↦ ?_⟩)
  · dsimp only
    rw [integrand_mulFactor, historyFactor_recordedStepTerm, mul_assoc]
  · rw [norm_mul]
    exact mul_le_mul (hb' ω) (hb ω) (norm_nonneg _) ((norm_nonneg _).trans (hb' ω))

/-- The law of the retained state of a new term does not depend on the component form of the old
term (Core `lem:step-term`, `def:density`(iv)), among the forms whose state reads the fields of the
components. -/
theorem StepFactorHyp.integral_recordedStepTerm_retained_eq (h : t.StepFactorHyp c T)
    {f' : t.ComponentForm} (hs : f.StateLocal) (hs' : f'.StateLocal) (hh : t.HasHistorySupport c)
    (hint : Integrable t.integrand t.measure) (ht' : t' ≤ c.historyTests.ϑ n)
    {g : RetainedSpace N C G (n + 1) → ℂ} (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, (t.recordedStepTerm c f T hT q t').integrand y *
        g ((t.recordedStepTerm c f T hT q t').retainedState y)
        ∂(t.recordedStepTerm c f T hT q t').measure =
      ∫ y, (t.recordedStepTerm c f' T hT q t').integrand y *
        g ((t.recordedStepTerm c f' T hT q t').retainedState y)
        ∂(t.recordedStepTerm c f' T hT q t').measure :=
  (h.integral_recordedStepTerm_retained hT hs hh hint ht' hg hgb).trans
    (h.integral_recordedStepTerm_retained hT hs' hh hint ht' hg hgb).symm

/-- At a label with no components the retained states of the new terms for two component forms agree
at each field (Core `lem:step-term`), with no locality of the forms. -/
theorem retainedState_recordedStepTerm_eq_of_Z_eq_empty (hz : t.label.Z n = ∅)
    {f' : t.ComponentForm} (y : t.stepTermField c f T q.region q.R q.newΛ) (φ' : f'.Fields) :
    (t.recordedStepTerm c f T hT q t').retainedState y =
      (t.recordedStepTerm c f' T hT q t').retainedState
        (show t.stepTermField c f' T q.region q.R q.newΛ from (φ', y.2)) := by
  have hp := fibrePoint_eq_of_Z_eq_empty hz y.1 φ'
  exact stepState_congr (fun b _ ↦ congrArg (fun x ↦ (t.data x).toBond b) hp)
    (congrArg (fun x ↦ t.label.outerFluct (t.fluct x)) hp)
    (fibreData_eq_and_mem_extensions hz φ' y.1 y.2.1).2 _ _

end CoreTerm

end CoreLean.WilsonLoop
