module

public import CoreLean.WilsonLoop.Core.StepChangeMeasurability
public import CoreLean.WilsonLoop.Core.StepTermDensity
public import CoreLean.WilsonLoop.Core.StepTermIntegrand
public import CoreLean.WilsonLoop.Core.StepTermMeasurable
public import CoreLean.WilsonLoop.Core.StepTermPointwise
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

/-!
# The history of the old data at almost every inner variable

Core, the proof of `thm:step-density`, "The history": "so by the last statement of Definition `def:density`(iv) for the old term and Fubini's theorem, for
almost every value of the fields of the new label the old data with `V_n` has a history for almost every such inner field". The statement here is for almost
every field of the new term with respect to the product measure; the exceptional set is Borel.

* `CoreTerm.stepInnerFluct`, `CoreTerm.stepOldPoint`: the fluctuation `A^in + A^out` and the field of the old term at it.
* `CoreTerm.measurableSet_badInner`: the set of the fields and the inner variables at which the old data have no history is Borel.
* `CoreTerm.IsDensityTerm.ae_mem_history`: for almost every field of the new term this set has measure zero in the inner variable.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} (hT : T.HasReferenceFamilies) {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- The fluctuation `A^in + A^out`, `A^out = Ψ_{n+1}(A'^out)`, at a field of the new term and an inner variable. -/
def stepInnerFluct (y : t.stepTermField c f T Ω R Λ) (Ain : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG) :
    t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG :=
  (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ Ain
    (((T.componentFibre hT f (stepTermFibre y)).fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).outerField Λ (stepTermAout y))

/-- The field `V_n(A)` at a field of the new term and a fluctuation `A`. -/
def stepOldField (y : t.stepTermField c f T Ω R Λ) (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG) : GField G (C.cellNum n) :=
  c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y)) T.g A (stepTermW y) (stepTermOutField y)

/-- The field of the old term over the same fields of the components with the block field `V_n(A)`. -/
def stepOldPoint (y : t.stepTermField c f T Ω R Λ) (A : t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG) : t.Field :=
  f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds (stepOldField y A))

variable (f Ω R Λ) in
/-- The fields of the new term and the inner variables at which the old term has a density and `χ_n(Ω_n) ≠ 0` but the field of the old term is not in its
history set. -/
def badInner : Set (t.stepTermField c f T Ω R Λ × ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG)) :=
  {p | p.1 ∈ t.stepTermSupport c f T hT Ω R Λ ∧ stepInnerFluct hT p.1 p.2 ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) ∧
    f.totalWeight (stepTermFibre p.1) (stepTermOutField p.1) ≠ 0 ∧ t.testFunction c (stepOldPoint p.1 (stepInnerFluct hT p.1 p.2)) ≠ 0 ∧
      stepOldPoint p.1 (stepInnerFluct hT p.1 p.2) ∉ t.history}

/-- The fluctuation `A^in + A^out` is Borel in the field of the new term, on its support, and the inner variable. -/
theorem measurable_stepInnerFluct :
    Measurable fun p : (Prod.fst ⁻¹' t.stepTermSupport c f T hT Ω R Λ : Set (t.stepTermField c f T Ω R Λ ×
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG))) ↦ stepInnerFluct hT p.1.1 p.1.2 := by
  set P : Set (t.stepTermField c f T Ω R Λ × ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG)) :=
    Prod.fst ⁻¹' t.stepTermSupport c f T hT Ω R Λ with hP
  have hval : Measurable fun p : P ↦ p.1.1 := measurable_fst.comp measurable_subtype_coe
  have hV : Measurable fun p : P ↦ f.fibreData (stepTermFibre p.1.1) := f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval)
  have hw : Measurable fun p : P ↦ stepTermW p.1.1 := measurable_stepTermW.comp hval
  have hVo : Measurable fun p : P ↦ stepTermOutField p.1.1 := measurable_stepTermOutField.comp hval
  have hwt : ∀ p : P, stepTermW p.1.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1)) T.ε
      (stepTermOutField p.1.1) := fun p ↦ p.2.1
  have hfam : ∀ p : P, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre p.1.1)) T.ε
      (stepTermOutField p.1.1) := fun p ↦ hT _ _ Ω (stepTermVout p.1.1)
  have hVn : Measurable fun p : P ↦ t.stepTermFibreField c f T Ω R Λ p.1.1 :=
    c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo measurable_const T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl fun _ ↦ zero_mem_fluctDomain (c.historyTests.stepRadius_nonneg O n)
  have hO := (T.toBoundaryChangeStep (.ofCascade Ω R Λ) 1).measurable_outerField_comp T.minimiserSetting hV hVn (measurable_stepTermAout.comp hval)
  have hio : Continuous fun q : ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG) ×
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) ↦
        (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct c.historyTests.cubeTest.hG Λ q.1 q.2 :=
    ((LinearMap.continuous_of_finiteDimensional (extendFluct c.historyTests.cubeTest.hG
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds_subset_stepUnitBonds Λ))).comp continuous_fst).add
      ((LinearMap.continuous_of_finiteDimensional (extendFluct c.historyTests.cubeTest.hG
        ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds_subset_stepUnitBonds Λ))).comp continuous_snd)
  exact hio.measurable.comp ((measurable_snd.comp measurable_subtype_coe).prodMk hO)

variable (f Ω R Λ) in
/-- The fields of the new term on its support and the inner variables at which `A^in + A^out` lies in the domain. -/
def innerDomain : Set (t.stepTermField c f T Ω R Λ × ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG)) :=
  {p | p.1 ∈ t.stepTermSupport c f T hT Ω R Λ ∧ stepInnerFluct hT p.1 p.2 ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)}

theorem measurableSet_innerDomain : MeasurableSet (innerDomain f hT Ω R Λ) := by
  have h1 : MeasurableSet (Prod.fst ⁻¹' t.stepTermSupport c f T hT Ω R Λ : Set (t.stepTermField c f T Ω R Λ ×
      ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG))) :=
    measurable_fst (t.measurableSet_stepTermSupport c f T hT Ω R Λ)
  have h2 := h1.subtype_image (measurable_stepInnerFluct (f := f) hT (Ω := Ω) (R := R) (Λ := Λ) (measurableSet_fluctDomain T.g (c.historyTests.stepRadius O n)))
  refine (congrArg MeasurableSet (Set.ext fun p => ?_)).mp h2
  exact ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨q.2, hq⟩, fun ⟨h3, h4⟩ => ⟨⟨p, h3⟩, h4, rfl⟩⟩

/-- The field of the old term is Borel in the field of the new term and the inner variable. -/
theorem measurable_stepOldPoint : Measurable fun q : innerDomain f hT Ω R Λ ↦ stepOldPoint q.1.1 (stepInnerFluct hT q.1.1 q.1.2) := by
  have hval : Measurable fun q : innerDomain f hT Ω R Λ ↦ q.1.1 := measurable_fst.comp measurable_subtype_coe
  have hA : Measurable fun q : innerDomain f hT Ω R Λ ↦ stepInnerFluct hT q.1.1 q.1.2 :=
    (measurable_stepInnerFluct hT).comp (measurable_subtype_coe.subtype_mk (h := fun q : innerDomain f hT Ω R Λ ↦ q.2.1))
  have hwt : ∀ q : innerDomain f hT Ω R Λ, stepTermW q.1.1 ∈ c.historyTests.stepRegularSet t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre q.1.1)) T.ε
      (stepTermOutField q.1.1) := fun q ↦ q.2.1.1
  have hfam : ∀ q : innerDomain f hT Ω R Λ, c.historyTests.IsStepReferenceFamily t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre q.1.1)) T.ε
      (stepTermOutField q.1.1) := fun q ↦ hT _ _ Ω (stepTermVout q.1.1)
  have hAt : ∀ q : innerDomain f hT Ω R Λ, stepInnerFluct hT q.1.1 q.1.2 ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n) :=
    fun q ↦ q.2.2
  have hV : Measurable fun q : innerDomain f hT Ω R Λ ↦ f.fibreData (stepTermFibre q.1.1) := f.measurable_fibreData.comp (measurable_stepTermFibre.comp hval)
  have hw : Measurable fun q : innerDomain f hT Ω R Λ ↦ stepTermW q.1.1 := measurable_stepTermW.comp hval
  have hVo : Measurable fun q : innerDomain f hT Ω R Λ ↦ stepTermOutField q.1.1 := measurable_stepTermOutField.comp hval
  have hF : Measurable fun q : innerDomain f hT Ω R Λ ↦ stepOldField q.1.1 (stepInnerFluct hT q.1.1 q.1.2) :=
    c.historyTests.measurable_stepField_comp T.minimiserSetting (T.W Ω) hfam hwt hV hw hVo hA T.hyp.mul_stepRadius_le T.hyp.g_pos.le
      (c.historyTests.stepRadius_nonneg O n) le_rfl hAt
  exact f.measurable_fibrePoint.comp ((measurable_stepTermFibre.comp hval).prodMk ((GField.measurable_restrict _).comp hF))

variable (f) in
/-- **The set is Borel.** -/
theorem measurableSet_badInner : MeasurableSet (badInner f hT Ω R Λ) := by
  have hval : Measurable fun q : innerDomain f hT Ω R Λ ↦ q.1.1 := measurable_fst.comp measurable_subtype_coe
  have hx := measurable_stepOldPoint (f := f) hT (Ω := Ω) (R := R) (Λ := Λ)
  have hW : Measurable fun q : innerDomain f hT Ω R Λ ↦ f.totalWeight (stepTermFibre q.1.1) (stepTermOutField q.1.1) :=
    f.measurable_totalWeight.comp (f := fun q : innerDomain f hT Ω R Λ ↦ (stepTermFibre q.1.1, stepTermOutField q.1.1))
      ((measurable_stepTermFibre.comp hval).prodMk (measurable_stepTermOutField.comp hval))
  have e1 : MeasurableSet {q : innerDomain f hT Ω R Λ | f.totalWeight (stepTermFibre q.1.1) (stepTermOutField q.1.1) ≠ 0} :=
    hW (measurableSet_singleton 0).compl
  have e2 : MeasurableSet {q : innerDomain f hT Ω R Λ | t.testFunction c (stepOldPoint q.1.1 (stepInnerFluct hT q.1.1 q.1.2)) ≠ 0} :=
    ((t.measurable_testFunction c).comp hx) (measurableSet_singleton 0).compl
  have e3 : MeasurableSet {q : innerDomain f hT Ω R Λ | stepOldPoint q.1.1 (stepInnerFluct hT q.1.1 q.1.2) ∉ t.history} := hx t.measurableSet_history.compl
  have h1 := (measurableSet_innerDomain hT).subtype_image (e1.inter (e2.inter e3))
  have e : badInner f hT Ω R Λ = Subtype.val '' ({q : innerDomain f hT Ω R Λ | f.totalWeight (stepTermFibre q.1.1) (stepTermOutField q.1.1) ≠ 0} ∩
      ({q : innerDomain f hT Ω R Λ | t.testFunction c (stepOldPoint q.1.1 (stepInnerFluct hT q.1.1 q.1.2)) ≠ 0} ∩
        {q : innerDomain f hT Ω R Λ | stepOldPoint q.1.1 (stepInnerFluct hT q.1.1 q.1.2) ∉ t.history})) := by
    refine Set.Subset.antisymm (fun p hp => ⟨⟨p, hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.2.1, q.2.2, hq.1, hq.2.1, hq.2.2⟩
  rw [e]
  exact h1

/-- The statement at fixed fields `φ`, `V^{out}_n`, and `W`: if for `W ∈ 𝒲` the old data have a history at almost every fluctuation of the domain at which the old
term has a density and `χ_n(Ω_n) ≠ 0`, then so they have at almost every outer and almost every inner variable. -/
theorem ae_ae_notMem_badInner {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hΛ : Λ ⊆ C.cascadeStart hk Ω R) (φ : f.Fields) (Vout : t.label.stepOutBonds Ω → G.carrier)
    (w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (h : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout →
      ∀ᵐ A ∂(volume : Measure (t.label.regionUnitBonds Ω → LieSpace c.historyTests.cubeTest.hG)).restrict
          (fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n)),
        f.totalWeight φ (GField.glue t.haarBonds (GField.restrict t.haarBonds (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites
            (f.fibreData φ) T.g A w ((T.componentFibre hT f φ).outField Ω Vout))) (f.rest φ)) ≠ 0 →
          t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites
            (f.fibreData φ) T.g A w ((T.componentFibre hT f φ).outField Ω Vout)))) ≠ 0 →
          f.fibrePoint φ (GField.restrict t.haarBonds (c.historyTests.stepField t.label T.hLR Ω ((T.componentFibre hT f φ).W Ω).sites
            (f.fibreData φ) T.g A w ((T.componentFibre hT f φ).outField Ω Vout))) ∈ t.history) :
    ∀ᵐ Aout : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
      ∀ᵐ Ain : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
        (((φ, Vout, w, Aout) : t.stepTermField c f T Ω R Λ), Ain) ∉ badInner f hT Ω R Λ := by
  by_cases hw : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout
  swap
  · refine Filter.Eventually.of_forall fun Aout => Filter.Eventually.of_forall fun Ain hb => hw ?_
    exact hb.1.1
  by_cases hP : c.historyTests.plaquetteTestProduct n hk (t.label.stepTestRegion Ω)
      ((T.componentFibre hT f φ).fibreField Ω w ((T.componentFibre hT f φ).outField Ω Vout)) = 0
  · refine Filter.Eventually.of_forall fun Aout => Filter.Eventually.of_forall fun Ain hb => ?_
    exact hb.1.2.1 hP
  have hS : ((T.componentFibre hT f φ).fibreStep (.ofCascade Ω R Λ) w Vout).Hyp B O :=
    (T.componentFibre hT f φ).hyp_toBoundaryChangeStep (.ofCascade Ω R Λ)
        ((T.componentFibre hT f φ).boundaryChangeParams hN _
      (((T.componentFibre hT f φ).containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)) hw hP
  have hΛ' : Λ ⊆ C.cascadeStart hk Ω (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).R := by
    rw [Label.StepChoice.ofCascade_R_of_subset hR]
    exact hΛ
  have h1 := ae_restrict_of_ae (s := boundaryDomain T.g) ((ae_restrict_iff' (measurableSet_fluctDomain _ _)).1 (h hw))
  have hBh := (T.componentFibre hT f φ).boundaryChangeHolds hB
  have h2 := (ae_restrict_iff' (hBh.isOpen_outerPreDomain hS Λ).measurableSet).1 (hBh.ae_outerField hS hΛ' h1)
  refine h2.mono fun Aout h3 => ?_
  by_cases hAo : Aout ∈ ((T.componentFibre hT f φ).fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · refine Filter.Eventually.of_forall fun Ain hb => hAo ?_
    exact hb.1.2.2
  refine ((ae_restrict_iff' (isOpen_boundaryDomain T.g).measurableSet).1 (h3 hAo)).mono fun Ain h4 hb => ?_
  obtain ⟨-, hAd, h5, h6, h7⟩ := hb
  exact h7 (h4 (hS.fluctDomain_subset_boundaryDomain ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff.1 hAd).1) hAd
    ((totalWeight_stepField T hT φ Ω Vout hw _).trans_ne h5) h6)

/-- **For almost every field of the new term the old data have a history at almost every inner variable** (Core, the proof of `thm:step-density`, "The
history"), at which the old term has a density and `χ_n(Ω_n) ≠ 0`.  The weight of the old term
is `1` (the merge stop-gap: the step tests are carried by the component densities, ledger). -/
theorem IsDensityTerm.ae_mem_history {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    (hw1 : t.weight = 1) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites)
    (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛ : Λ ⊆ C.cascadeStart hk Ω R) :
    ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ := by
  have hG := measurableSet_badInner f hT (Ω := Ω) (R := R) (Λ := Λ)
  have hM : MeasurableSet {y : t.stepTermField c f T Ω R Λ | ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ} := by
    have h1 := measurable_measure_prodMk_left (ν := (volume : Measure ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).innerBonds Λ →
      LieSpace c.historyTests.cubeTest.hG))) hG (measurableSet_singleton 0)
    refine (congrArg MeasurableSet (Set.ext fun y => ?_)).mp h1
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, ae_iff, not_not]
    rfl
  have h : ∀ᵐ φ ∂f.componentMeasure, ∀ᵐ Vout : t.label.stepOutBonds Ω → G.carrier ∂(Measure.pi fun _ ↦ haar G),
      ∀ᵐ w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier ∂(Measure.pi fun _ ↦ haar G),
        ∀ᵐ Aout, ((φ, Vout, w, Aout) : t.stepTermField c f T Ω R Λ) ∈ {y : t.stepTermField c f T Ω R Λ | ∀ᵐ Ain, (y, Ain) ∉ badInner f hT Ω R Λ} := by
    refine (f.ae_ae_fibrePoint ht.ae_history).mono fun φ hφ => ?_
    have hp := (T.componentFibre hT f φ).ae_stepField Ω (p := fun V ↦
      f.totalWeight φ (GField.glue t.haarBonds (GField.restrict t.haarBonds V) (f.rest φ)) ≠ 0 →
        t.testFunction c (f.fibrePoint φ (GField.restrict t.haarBonds V)) ≠ 0 → f.fibrePoint φ (GField.restrict t.haarBonds V) ∈ t.history)
      (hφ.mono fun Vj hVj h0 ↦ by
        rw [fibrePoint_restrict_glue, GField.restrict_glue] at *
        exact hVj h0 (by rw [hw1]; exact one_ne_zero))
    refine hp.mono fun Vout hVout => ?_
    exact ((ae_restrict_iff' ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet).1 hVout).mono fun w hwA =>
      ae_ae_notMem_badInner hT hB hN hΛn hR hΛ φ Vout w hwA
  exact (Measure.ae_prod_iff_ae_ae hM).2 (h.mono fun φ h1 => (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hM)).2
    (h1.mono fun v h2 => (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left (measurable_prodMk_left hM))).2 h2))

end CoreTerm

end WilsonLoop

end CoreLean

end
