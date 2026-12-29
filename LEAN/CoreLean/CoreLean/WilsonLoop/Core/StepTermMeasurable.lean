module

public import CoreLean.WilsonLoop.Core.StepTermDensity

/-!
# The integrand of the new term of a region of the step is Borel — `lem:step-term`

The integrand `CoreTerm.stepTermIntegrand` of the new term `T^{(n+1)}` of a region
`(Ω_{n+1}, 𝖱, Λ_{n+1})` of the step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-term`, `def:step-operation`; `Core/StepTermDensity.lean`) is Borel in the fields
`(φ, V^{out}_n, W, A'^{out})` of the new term, under the hypotheses of `prop:boundary-change`, which
make `Ψ_{n+1}` differentiable on `𝒜'`.  The term `CoreTerm.stepTerm` takes this as an argument.

## Main definitions

* `CoreTerm.stepTermSupport`: the fields at which the integrand can be nonzero.

## Main statements

* `CoreTerm.measurableSet_stepTermSupport`: the support is a Borel set.
* `CoreTerm.measurable_stepTermIntegrand`: the integrand is Borel.

## References

* Core, `lem:step-term`, `def:step-operation`, `prop:boundary-change`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The fields of the new term at which its integrand can be nonzero**: those with `W ∈ 𝒲`
(`stepTermRegular`) at which the plaquette tests of `Ω^{∼2}_{n+1}` do not vanish at the reference
field of the fibre (so that the hypotheses of `prop:boundary-change` hold at the step of the fibre)
and `A'^{out} ∈ 𝒜'_out`. -/
def stepTermSupport : Set (t.stepTermField c f T Ω R Λ) :=
  t.stepTermRegular c f T Ω R Λ ∩
    {y | c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
        (t.stepTermFibreField c f T Ω R Λ y) ≠ 0 ∧
      stepTermAout y ∈ ((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ)
        (stepTermW y) (stepTermVout y)).outerPreDomain Λ}

variable {t c f T hT Ω R t' Λ} in
/-- **Off `stepTermSupport` the integrand of the new term vanishes**
(`stepTermIntegrand_of_notMem_regularSet`,
`stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero`,
`stepTermIntegrand_of_notMem_outerPreDomain`). -/
theorem stepTermIntegrand_eq_zero_of_notMem {y : t.stepTermField c f T Ω R Λ}
    (hy : y ∉ t.stepTermSupport c f T hT Ω R Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = 0 := by
  by_cases hw : y ∈ t.stepTermRegular c f T Ω R Λ
  swap
  · exact StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet hw
  by_cases hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
      (t.stepTermFibreField c f T Ω R Λ y) = 0
  · exact StepIdentitySetting.stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP
  exact StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain fun hA ↦ hy ⟨hw, hP, hA⟩

/-- **The support of the new term is a Borel set**: the set `W ∈ 𝒲` is
(`measurableSet_stepTermRegular`), and on it the reference field of the fibre is Borel
(`measurable_stepField_comp`), hence so are the plaquette tests and `𝒜'_out`
(`measurableSet_outerPreDomain_comp`). -/
theorem measurableSet_stepTermSupport : MeasurableSet (t.stepTermSupport c f T hT Ω R Λ) := by
  set Q := t.stepTermRegular c f T Ω R Λ
  have hwt : ∀ y : Q, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) := fun y ↦ y.2
  have hfam : ∀ y : Q, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) :=
    fun y ↦ hT _ _ Ω (stepTermVout y.1)
  have hV : Measurable fun y : Q ↦ f.fibreData (stepTermFibre y.1) :=
    f.measurable_fibreData.comp (measurable_stepTermFibre.comp measurable_subtype_coe)
  have hVn : Measurable fun y : Q ↦ t.stepTermFibreField c f T Ω R Λ y.1 :=
    c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV
      (measurable_stepTermW.comp measurable_subtype_coe)
      (measurable_stepTermOutField.comp measurable_subtype_coe) measurable_const
      T.hyp.mul_stepRadius_le T.hyp.g_pos.le (c.historyTests.stepRadius_nonneg O n) le_rfl
      fun _ ↦ zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n)
  have hP : MeasurableSet {y : Q | c.historyTests.plaquetteTestProduct n hk
      (t.label.stepTestRegion Ω) (t.stepTermFibreField c f T Ω R Λ y.1) ≠ 0} :=
    ((c.historyTests.cubeTest.measurable_testProduct (n + 1) hk _ _).comp
      ((measurable_stepAverage _ _ _ _).comp hVn)) (measurableSet_singleton 0).compl
  have hA : MeasurableSet {y : Q | stepTermAout y.1 ∈
      ((T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).outerPreDomain Λ} :=
    (T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).measurableSet_outerPreDomain_comp
      T.minimiserSetting hV hVn (measurable_stepTermAout.comp measurable_subtype_coe)
  exact (measurableSet_stepTermRegular t c f T Ω R Λ).setOf_mem_and (hP.inter hA)

variable {t c f T hT Ω R t' Λ} in
/-- **The factors of the integrand over `A` of the old term, on the domain and extended by `0`, are
Borel jointly in the fields of the new term and the fluctuation**, on the fields at which the case
of a step holds and `W ∈ 𝒲` (`measurable_stepFluctFactor_comp`, with `Φ` of the fibre Borel,
`measurable_fibreReducedIntegrand`). -/
private theorem measurable_fluctFactor_indicator {P : Set (t.stepTermField c f T Ω R Λ)}
    (hfam : ∀ y : P, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1))
    (hwt : ∀ y : P, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1)) :
    Measurable (Function.uncurry fun (y : P) (A : t.label.regionUnitBonds Ω →
        LieSpace c.historyTests.cubeTest.hG) ↦
      (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
        (fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre y.1)) T.g (f.fibreReducedIntegrand c (stepTermFibre y.1)) A
          (stepTermW y.1) (stepTermOutField y.1))
        A) := by
  set F := fun (y : P) (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG) ↦
    (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
      (fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
        (f.fibreData (stepTermFibre y.1)) T.g (f.fibreReducedIntegrand c (stepTermFibre y.1)) A
        (stepTermW y.1) (stepTermOutField y.1))
      A with hF
  set s : Set (P × (t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG)) :=
    {p | p.2 ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)}
  have hs : MeasurableSet s := measurable_snd (measurableSet_fluctDomain _ _)
  have hval : Measurable fun p : s ↦ p.1.1.1 :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
  have hΦ : Measurable (Function.uncurry fun p : s ↦
      f.fibreReducedIntegrand c (stepTermFibre p.1.1.1)) := by
    have h := (measurable_fibreReducedIntegrand f c).comp
      (((measurable_stepTermFibre.comp hval).comp measurable_fst).prodMk measurable_snd)
    exact h
  have hfam' : ∀ p : s, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre p.1.1.1)) T.ε (stepTermOutField p.1.1.1) :=
    fun p ↦ hfam p.1.1
  have hwt' : ∀ p : s, stepTermW p.1.1.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω
      (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1.1)) T.ε (stepTermOutField p.1.1.1) :=
    fun p ↦ hwt p.1.1
  have hAt : ∀ p : s, p.1.2 ∈
      fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) := fun p ↦ p.2
  have h₁ : Measurable fun p : s ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre p.1.1.1)) T.g (f.fibreReducedIntegrand c (stepTermFibre p.1.1.1))
      p.1.2 (stepTermW p.1.1.1) (stepTermOutField p.1.1.1) :=
    c.historyTests.measurable_stepFluctFactor_comp T.minimiserSetting (T.W Ω) hfam' hwt'
      (f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval))
      (measurable_stepTermW.comp hval) (measurable_stepTermOutField.comp hval)
      (measurable_snd.comp measurable_subtype_coe) T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl hAt hΦ
  refine measurable_of_restrict_of_restrict_compl hs ?_ ?_
  · have e : s.domRestrict (Function.uncurry F) = fun p : s ↦ c.historyTests.stepFluctFactor
        t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1.1)) T.g
        (f.fibreReducedIntegrand c (stepTermFibre p.1.1.1)) p.1.2 (stepTermW p.1.1.1)
        (stepTermOutField p.1.1.1) := by
      funext p
      simp only [Set.domRestrict_apply, Function.uncurry, hF]
      exact Set.indicator_of_mem (s := fluctDomain c.historyTests.cubeTest.hG T.g
        (c.historyTests.stepRadius O n)) p.2 _
    rw [e]
    exact h₁
  · have e : sᶜ.domRestrict (Function.uncurry F) = fun _ ↦ (0 : ℂ) := by
      funext p
      simp only [Set.domRestrict_apply, Function.uncurry, hF]
      exact Set.indicator_of_notMem (s := fluctDomain c.historyTests.cubeTest.hG T.g
        (c.historyTests.stepRadius O n)) p.2 _
    rw [e]
    exact measurable_const

variable {t c f T hT Ω R t' Λ} in
/-- **The integrand of the new term is Borel on its support** (`stepTermSupport`): there the
hypotheses of `prop:boundary-change` hold at the step of the fibre (`hyp_toBoundaryChangeStep`),
so that `Ψ_{n+1}` is differentiable on `𝒜'` (`BoundaryChangeConstants.Holds.isDiffeomorphOn`), and
the factors are Borel in the data of the fibre and its reference field
(the step of the fibre is `BoundaryChangeStep.withData` at them, by definition;
`measurable_stepOuterWeight_comp`, `measurable_regionOuterFactor_comp`,
`measurable_regionInnerIntegral_comp`). -/
theorem measurable_domRestrict_stepTermIntegrand {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) :
    Measurable ((t.stepTermSupport c f T hT Ω R Λ).domRestrict
      (t.stepTermIntegrand c f T hT Ω R t' Λ)) := by
  set P := t.stepTermSupport c f T hT Ω R Λ
  have hval : Measurable fun y : P ↦ y.1 := measurable_subtype_coe
  have hV : Measurable fun y : P ↦ f.fibreData (stepTermFibre y.1) :=
    f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval)
  have hw : Measurable fun y : P ↦ stepTermW y.1 := measurable_stepTermW.comp hval
  have hVo : Measurable fun y : P ↦ stepTermOutField y.1 := measurable_stepTermOutField.comp hval
  have hAout : Measurable fun y : P ↦ stepTermAout y.1 := measurable_stepTermAout.comp hval
  have hwt : ∀ y : P, stepTermW y.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) := fun y ↦ y.2.1
  have hfam : ∀ y : P, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.ε (stepTermOutField y.1) :=
    fun y ↦ hT _ _ Ω (stepTermVout y.1)
  have hVn : Measurable fun y : P ↦ t.stepTermFibreField c f T Ω R Λ y.1 :=
    c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo
      measurable_const T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl
      fun _ ↦ zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n)
  have hOW : Measurable fun y : P ↦ c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
      (f.fibreData (stepTermFibre y.1)) T.g (stepTermW y.1) (stepTermOutField y.1) :=
    c.historyTests.measurable_stepOuterWeight_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo
      T.g
  set S₀ := T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1
  have hd : ∀ y : P, DifferentiableAt ℝ (c.historyTests.stepChange S₀.P t.label (.ofCascade Ω R Λ)
      S₀.hLR S₀.W.sites (f.fibreData (stepTermFibre y.1)) (t.stepTermFibreField c f T Ω R Λ y.1)
      S₀.g)
      (extendFluct S₀.P.hG ((Label.StepChoice.ofCascade Ω R Λ).outerBonds_subset_stepUnitBonds Λ)
        (stepTermAout y.1)) :=
    fun y ↦ by
      have hS := (T.componentFibre hT f (stepTermFibre y.1)).hyp_toBoundaryChangeStep
        (.ofCascade Ω R Λ) ((T.componentFibre hT f (stepTermFibre y.1)).boundaryChangeParams hN _
          hΛn) y.2.1 y.2.2.1
      have h := (T.boundaryChangeHolds hB).isDiffeomorphOn _ hS
      exact (h.contDiffOn.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds y.2.2.2)
  have hOF : Measurable fun y : P ↦ (S₀.withData (f.fibreData (stepTermFibre y.1))
      (t.stepTermFibreField c f T Ω R Λ y.1)).regionOuterFactor Λ (c.historyTests.ϑ n) t'
        (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y.1) :=
    S₀.measurable_regionOuterFactor_comp T.minimiserSetting hV hVn (Λ := Λ) (c.historyTests.ϑ n) t'
      (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) hAout hd
  have hII : Measurable fun y : P ↦ (S₀.withData (f.fibreData (stepTermFibre y.1))
      (t.stepTermFibreField c f T Ω R Λ y.1)).regionInnerIntegral Λ (c.historyTests.ϑ n)
        ((fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
          fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
            (f.fibreData (stepTermFibre y.1)) T.g (f.fibreReducedIntegrand c (stepTermFibre y.1)) A
            (stepTermW y.1) (stepTermOutField y.1))
        (stepTermAout y.1) :=
    S₀.measurable_regionInnerIntegral_comp T.minimiserSetting hV hVn (Λ := Λ) (c.historyTests.ϑ n)
      (measurable_fluctFactor_indicator hfam hwt) hAout
  have e : P.domRestrict (t.stepTermIntegrand c f T hT Ω R t' Λ) = fun y : P ↦
      (c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
          (f.fibreData (stepTermFibre y.1)) T.g (stepTermW y.1) (stepTermOutField y.1) *
        (S₀.withData (f.fibreData (stepTermFibre y.1))
          (t.stepTermFibreField c f T Ω R Λ y.1)).regionOuterFactor Λ (c.historyTests.ϑ n) t'
          (t.label.regionInnerCubes Ω \ R) R (c.historyTests.stepRadius O n) (stepTermAout y.1)) •
      (S₀.withData (f.fibreData (stepTermFibre y.1))
        (t.stepTermFibreField c f T Ω R Λ y.1)).regionInnerIntegral Λ (c.historyTests.ϑ n)
        ((fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)).indicator
          fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites
            (f.fibreData (stepTermFibre y.1)) T.g (f.fibreReducedIntegrand c (stepTermFibre y.1)) A
            (stepTermW y.1) (stepTermOutField y.1))
        (stepTermAout y.1) :=
    funext fun y ↦ StepIdentitySetting.stepTermIntegrand_of_mem
      (T := T.componentFibre hT f (stepTermFibre y.1)) y.2.1 y.2.2.2
  rw [e]
  exact (hOW.mul hOF).smul hII

/-- **The integrand of the new term is Borel** (Core, implicit in `lem:step-term`: the new term is a
term of a density), for every term, under the hypotheses of `prop:boundary-change`
(`IsBoundaryChangeConstants`, `BoundaryChangeNumbers`, `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`): it vanishes off
its support (`stepTermIntegrand_eq_zero_of_notMem`), a Borel set (`measurableSet_stepTermSupport`),
on which it is Borel (`measurable_domRestrict_stepTermIntegrand`). -/
theorem measurable_stepTermIntegrand {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω) :
    Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) :=
  measurable_of_restrict_of_restrict_compl (t.measurableSet_stepTermSupport c f T hT Ω R Λ)
    (measurable_domRestrict_stepTermIntegrand hB hN hΛn)
    (by
      convert (measurable_const : Measurable fun _ : ((t.stepTermSupport c f T hT Ω R Λ)ᶜ :
        Set _) ↦ (0 : ℂ)) using 2 with y
      exact stepTermIntegrand_eq_zero_of_notMem y.2)

end CoreTerm

end WilsonLoop

end CoreLean
