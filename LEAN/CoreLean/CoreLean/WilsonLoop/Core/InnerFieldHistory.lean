module

public import CoreLean.WilsonLoop.Core.StepChangeMeasurability
public import CoreLean.WilsonLoop.Core.StepTermIntegrand
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The inner fields which give the data of a step a history

In the proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The history")
the data of the new term have a history of the kind `def:history`(ii), with the field
`V_n = V_n(A)` of the step at a fluctuation `A = A^in + A^out` as the gauge field which the clause
asks for: on almost every field of the new term where its integrand does not vanish, the inner
fields `A^in` at which the old data with `V_n(A)` have a history and `χ_n(Ω_n)` and the tests of the
step do not vanish at `V_n(A)` have positive measure.  This file forms the set of these inner fields
at a fibre of the setting of `thm:step-identity`, for any set `P` of admissible fields `V_n`.

## Main definitions

* `HistoryTests.StepIdentitySetting.innerFluct`, `innerOldField`: the fluctuation `A^in + A^out` and
  the field `V_n(A^in + A^out)` at a fibre `(W, V^{out}_n)`, an outer variable and an inner field.
* `HistoryTests.StepIdentitySetting.historyInnerFields`: the inner fields at which the fluctuation
  lies in the domain, `V_n(A) ∈ P`, `χ_n(Ω_n) ≠ 0` and the tests of the step pass
  (`def:history`(ii)(b), (c)).

## Main statements

* `HistoryTests.StepIdentitySetting.hasHistory_stepNewData_of_mem`: at such an inner field, the data
  of the new sequence at the fibre have a history, if the old data with a field of `P` have one.
* `HistoryTests.StepIdentitySetting.volume_historyInnerFields_ne_zero`: where the outer factor and
  the integral over the inner variable do not vanish, these inner fields have positive measure, for
  `P` the support of `Φ`.
* `HistoryTests.StepIdentitySetting.measurableSet_volume_historyInnerFields_ne_zero`: the set of the
  parameters at which `W ∈ 𝒲` and they have positive measure is Borel.

## References

* Core, `def:history`(ii), `lem:step-term` and its proof, `def:density`(iv).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}

/-- **The fields at which the tests of a step pass form a Borel set.** -/
theorem HistoryTests.MinimiserSetting.measurableSet_stepTestsPass
    (hS : H.MinimiserSetting K hr hG eMc) (σ : ℓ.StepChoice hk) :
    MeasurableSet {V | H.StepTestsPass ℓ σ V} :=
  (((H.cubeTest.measurable_testProduct (n + 1) hk _ _).comp (measurable_stepAverage _ _ _ _))
    (measurableSet_singleton 0).compl).inter
    (hS.measurable_deviationTestProduct hk _ (measurableSet_singleton 0).compl)

namespace HistoryTests.StepIdentitySetting

/-! ### The inner fields -/

section Fields

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) (σ : ℓ.StepChoice hk)
  (Λ : Finset (C.r (n + 1) hk).Idx) (P : Set (GField G (C.cellNum n)))
  (w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier)
  (Vout : ℓ.stepOutBonds σ.region → G.carrier) (Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG)

/-- **The fluctuation `A = A^in + A^out` at a fibre** (Core, the proof of `lem:step-term`), with the
outer field `A^out = Ψ_{n+1}(A'^out)` of the step of the fibre of `(W, V^{out}_n)`. -/
def innerFluct (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG) :
    ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG :=
  σ.innerOuterFluct H.cubeTest.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout)

/-- **The field `V_n(A^in + A^out)` of the old term at a fibre** (Core, `eq:step-field`). -/
def innerOldField (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG) : GField G (C.cellNum n) :=
  H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g (T.innerFluct σ Λ w Vout Aout Ain) w
    (T.outField σ.region Vout)

/-- **The inner fields which give the data of the new sequence a history** (Core, `def:history`(ii)
at the gauge field `V_n = V_n(A^in + A^out)`), at a fibre `(W, V^{out}_n)`, an outer variable
`A'^out` and a set `P` of fields `V_n` (those at which the old data have a history): the fluctuation
lies in the domain `g_n ‖A‖_∞ ≤ (π/2) C₁₂ ε_n`, on which `eq:step-field` is defined; (b) `V_n ∈ P`
and `χ_n(Ω_n) ≠ 0` at `V_n`; (c) no factor of the tests of the step vanishes at `V_n`. -/
def historyInnerFields : Set (σ.innerBonds Λ → LieSpace H.cubeTest.hG) :=
  {Ain | T.innerFluct σ Λ w Vout Aout Ain ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) ∧
    T.innerOldField σ Λ w Vout Aout Ain ∈ P ∧
    H.labelTest ℓ (T.innerOldField σ Λ w Vout Aout Ain) ≠ 0 ∧
    H.StepTestsPass ℓ σ (T.innerOldField σ Λ w Vout Aout Ain)}

variable {P} in
theorem historyInnerFields_mono {P' : Set (GField G (C.cellNum n))} (h : P ⊆ P') :
    T.historyInnerFields σ Λ P w Vout Aout ⊆ T.historyInnerFields σ Λ P' w Vout Aout :=
  fun _ hA ↦ ⟨hA.1, h hA.2.1, hA.2.2⟩

/-- **`V_n(A^in + A^out)` is the fixed field off the Haar bonds of the label**: it is `V^{out}_n`
off `𝖻(Ω_{n+1})`, and `V^{out}_n` is the fixed field off its bonds. -/
theorem innerOldField_mem_extensions (Ain : σ.innerBonds Λ → LieSpace H.cubeTest.hG) :
    T.innerOldField σ Λ w Vout Aout Ain ∈ GField.extensions ℓ.haarBonds T.F := by
  have h : T.outField σ.region Vout ∈ GField.extensions ℓ.haarBonds T.F :=
    GField.extensions_mono sdiff_subset _ (GField.glue_mem_extensions _ _ _)
  rw [← GField.extensions_eq_of_mem h]
  exact GField.extensions_mono (ℓ.stepBonds_subset_haarBonds σ.region) _
    (stepField_mem_extensions _ _)

end Fields

/-! ### The history of the new data -/

/-- **The data of the new sequence have a history** (Core, `def:history`(ii), the proof of
`lem:step-term`, "The history"), at a fibre with `W ∈ 𝒲` and an inner field of
`historyInnerFields`, for a formation `F` of the label for which the old data with a field `V_n` of
`P` have a history.  The gauge field of `def:history`(ii) is `V_n = V_n(A^in + A^out)`: (a) it is
`V^{out}_n` on the layer `n` of the new label, whose bonds have no end in `Ω_{n+1}`, and its average
is `(W, M(V^{out}_n))` (`stepAverage_stepField`); (b) and (c) are the clauses of the set. -/
theorem hasHistory_stepNewData_of_mem {N₀ : HistoryNumbers C G}
    (T : N₀.toHistoryTests.StepIdentitySetting O K hr hG eMc ℓ hk) (σ : ℓ.StepChoice hk)
    {Λ : Finset (C.r (n + 1) hk).Idx} {P : Set (GField G (C.cellNum n))} {F : ℓ.Formation}
    (hP : ∀ V ∈ P, V ∈ GField.extensions ℓ.haarBonds T.F →
      F.HasHistory N₀ (Function.update T.V n V))
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    {Aout : σ.outerBonds Λ → LieSpace N₀.cubeTest.hG}
    {Ain : σ.innerBonds Λ → LieSpace N₀.cubeTest.hG}
    (hA : Ain ∈ T.historyInnerFields σ Λ P w Vout Aout) :
    (F.step hk σ T.hLR).HasHistory N₀
      (N₀.toHistoryTests.stepNewData ℓ T.hLR σ.region T.V w (T.outField σ.region Vout)) := by
  obtain ⟨hA, hVP, hχ, htests⟩ := hA
  have havg := N₀.toHistoryTests.stepAverage_stepField (T.isStepCoordinatePoint_stepRadius hw)
    (T.norm_lieForm_stepScaledFluct_le σ.region hA)
  refine (Label.Formation.hasHistory_step ..).2 ⟨T.innerOldField σ Λ w Vout Aout Ain,
    fun b hb ↦ ?_, fun b hb ↦ ?_, ?_, hχ, htests⟩
  · rw [stepNewData, Data.withStep_self]
    refine stepField_mem_extensions _ _ b fun h ↦ ?_
    rw [DomainSeq.layerBonds_eq_sdiff] at hb
    refine (mem_sdiff.1 hb).2 ?_
    rwa [show (ℓ.step σ T.hLR).toDomainSeq.Ω (n + 1) = _ from Label.step_Ω_succ σ T.hLR]
  · rw [stepNewData, Data.withStep_succ, ← havg]
    rfl
  · refine (Label.Formation.hasHistory_congr _ fun j hj b hb ↦ ?_).1
      (hP _ hVP (T.innerOldField_mem_extensions σ Λ w Vout Aout Ain))
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [Function.update_of_ne hjn.ne, Function.update_of_ne hjn.ne, stepNewData,
        Data.withStep_of_lt hjn]
    · rw [Function.update_self, Function.update_self]
    · rw [ℓ.layerBonds_of_lt hj hjn] at hb
      exact absurd hb (notMem_empty _)

/-! ### The inner fields where the integrand does not vanish -/

variable {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {σ : ℓ.StepChoice hk}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds σ.region → G.carrier}

/-- **Where the integral over the inner variable does not vanish, the inner fields with a history
have positive measure** (Core, the proof of `lem:step-term`, "The history"), at a choice `σ`, a
field `W ∈ 𝒲` at which `χ_{n+1}(Ω_{n+1}) ≠ 0` and the hypotheses of `prop:boundary-change` hold at
the step of the fibre, a union `Λ` in the start of the cascade and an outer variable at which the
outer factor does not vanish: the integrand vanishes off `historyInnerFields` for the support of `Φ`
(`innerOuterFluct_mem_fluctDomain_and_stepTestsPass`). -/
theorem volume_historyInnerFields_ne_zero {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region)
      (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : σ.R = R) {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ C.cascadeStart hk σ.region R)
    {t' : ℝ≥0∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : GField G (C.cellNum n) → E} {Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG}
    (hAout : Aout ∈ (T.fibreStep σ w Vout).outerPreDomain Λ)
    (h0 : (T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R
      (H.stepRadius O n) Aout ≠ 0)
    (hI : (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n)
      ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦
        T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) Aout ≠ 0) :
    volume (T.historyInnerFields σ Λ (Function.support Φ) w Vout Aout) ≠ 0 := by
  intro hv
  refine hI (integral_eq_zero_of_ae (measure_mono_null (fun Ain hAin ↦ ?_) hv))
  obtain ⟨hχΛ, hF⟩ := smul_ne_zero_iff.1 (Function.mem_support.1 hAin)
  obtain ⟨-, hF⟩ := Set.indicator_apply_ne_zero.1 hF
  obtain ⟨hz, hΦ⟩ := zetaTestWeight_ne_zero_of_fluctFactor_ne_zero hw hF
  obtain ⟨hA, ht⟩ :=
    innerOuterFluct_mem_fluctDomain_and_stepTestsPass hB hw hS hχ hϑ hR hΛ hAout h0 hχΛ
  have ht := ht hz
  rw [T.stepField_fibreStep hw] at hΦ ht
  exact ⟨hA, hΦ, ht⟩

/-! ### The measurability -/

section Measurable

variable {α : Type*} [MeasurableSpace α] {V : α → Data G C.toScales}
  {F : α → GField G (C.cellNum n)} (hT : T.HasReferenceFamilies) {Λ : Finset (C.r (n + 1) hk).Idx}
  {w : α → (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
  {Vout : α → ℓ.stepOutBonds σ.region → G.carrier}
  {Aout : α → σ.outerBonds Λ → LieSpace H.cubeTest.hG}
  (hV : Measurable V) (hF : Measurable F) (hw : Measurable w) (hVout : Measurable Vout)
  (hAout : Measurable Aout)

include hV hF hw hVout hAout

/-- The fluctuation `A^in + A^out` is Borel in the data, the fixed field, `W`, `V^{out}_n`, the
outer variable and the inner field, where `W ∈ 𝒲`. -/
theorem measurable_innerFluct_comp
    (hwt : ∀ a, w a ∈ (T.withData (V a) (F a) (hT _ _)).regularSet σ.region (Vout a))
    {Ain : α → σ.innerBonds Λ → LieSpace H.cubeTest.hG} (hAin : Measurable Ain) :
    Measurable fun a ↦ (T.withData (V a) (F a) (hT _ _)).innerFluct σ Λ (w a) (Vout a) (Aout a)
      (Ain a) := by
  have hVn := H.measurable_stepField_comp T.minimiserSetting (T.W σ.region)
    (fun a ↦ hT (V a) (F a) σ.region (Vout a)) hwt hV hw
    ((GField.measurable_glue _).comp (hVout.prodMk hF)) measurable_const
    T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl
    fun _ ↦ zero_mem_fluctDomain (H.stepRadius_nonneg O n)
  exact (σ.continuous_innerOuterFluct _ Λ).measurable.comp
    (hAin.prodMk ((T.toBoundaryChangeStep σ 1).measurable_outerField_comp T.minimiserSetting hV hVn
      hAout))

/-- The field `V_n(A^in + A^out)` is Borel in the data, the fixed field, `W`, `V^{out}_n`, the outer
variable and the inner field, where `W ∈ 𝒲` and the fluctuation lies in the domain. -/
theorem measurable_innerOldField_comp
    (hwt : ∀ a, w a ∈ (T.withData (V a) (F a) (hT _ _)).regularSet σ.region (Vout a))
    {Ain : α → σ.innerBonds Λ → LieSpace H.cubeTest.hG} (hAin : Measurable Ain)
    (hA : ∀ a, (T.withData (V a) (F a) (hT _ _)).innerFluct σ Λ (w a) (Vout a) (Aout a) (Ain a) ∈
      fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    Measurable fun a ↦ (T.withData (V a) (F a) (hT _ _)).innerOldField σ Λ (w a) (Vout a) (Aout a)
      (Ain a) :=
  H.measurable_stepField_comp T.minimiserSetting (T.W σ.region)
    (fun a ↦ hT (V a) (F a) σ.region (Vout a)) hwt hV hw
    ((GField.measurable_glue _).comp (hVout.prodMk hF))
    (measurable_innerFluct_comp hT hV hF hw hVout hAout hwt hAin)
    T.hyp.mul_stepRadius_le T.hyp.g_pos.le (H.stepRadius_nonneg O n) le_rfl hA

/-- The pairs of a parameter with `W ∈ 𝒲` and an inner field which gives a history form a Borel
set. -/
theorem measurableSet_mem_historyInnerFields
    (hwt : ∀ a, w a ∈ (T.withData (V a) (F a) (hT _ _)).regularSet σ.region (Vout a))
    {P : α → Set (GField G (C.cellNum n))}
    (hP : MeasurableSet {p : α × GField G (C.cellNum n) | p.2 ∈ P p.1}) :
    MeasurableSet {p : α × (σ.innerBonds Λ → LieSpace H.cubeTest.hG) | p.2 ∈
      (T.withData (V p.1) (F p.1) (hT _ _)).historyInnerFields σ Λ (P p.1) (w p.1) (Vout p.1)
        (Aout p.1)} := by
  -- the pairs at which the fluctuation lies in the domain
  set Q := {p : α × (σ.innerBonds Λ → LieSpace H.cubeTest.hG) |
    (T.withData (V p.1) (F p.1) (hT _ _)).innerFluct σ Λ (w p.1) (Vout p.1) (Aout p.1) p.2 ∈
      fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)}
  have hQ : MeasurableSet Q := (measurable_innerFluct_comp hT (hV.comp measurable_fst)
    (hF.comp measurable_fst) (hw.comp measurable_fst) (hVout.comp measurable_fst)
    (hAout.comp measurable_fst) (fun p ↦ hwt p.1) measurable_snd) (measurableSet_fluctDomain _ _)
  have h₁ : Measurable fun q : Q ↦ q.1.1 := measurable_fst.comp measurable_subtype_coe
  have hold := measurable_innerOldField_comp hT (hV.comp h₁) (hF.comp h₁) (hw.comp h₁)
    (hVout.comp h₁) (hAout.comp h₁) (fun q ↦ hwt q.1.1)
    (measurable_snd.comp measurable_subtype_coe) (fun q ↦ q.2)
  exact hQ.setOf_mem_and (((h₁.prodMk hold) hP).inter
    (((H.measurable_labelTest ℓ).comp hold (measurableSet_singleton 0).compl).inter
      (hold (T.minimiserSetting.measurableSet_stepTestsPass σ))))

/-- **The parameters at which `W ∈ 𝒲` and the inner fields with a history have positive measure form
a Borel set**, for data, a fixed field, `W`, `V^{out}_n`, an outer variable and a set of fields
`V_n` which are Borel in the parameter. -/
theorem measurableSet_volume_historyInnerFields_ne_zero {P : α → Set (GField G (C.cellNum n))}
    (hP : MeasurableSet {p : α × GField G (C.cellNum n) | p.2 ∈ P p.1}) :
    MeasurableSet {a | w a ∈ (T.withData (V a) (F a) (hT _ _)).regularSet σ.region (Vout a) ∧
      volume ((T.withData (V a) (F a) (hT _ _)).historyInnerFields σ Λ (P a) (w a) (Vout a)
        (Aout a)) ≠ 0} := by
  set Q := {a | w a ∈ (T.withData (V a) (F a) (hT _ _)).regularSet σ.region (Vout a)}
  have hQ : MeasurableSet Q := H.measurableSet_stepRegularSet_comp (T.W σ.region).sites T.ε hV hw
    ((GField.measurable_glue _).comp (hVout.prodMk hF))
  have hval : Measurable (Subtype.val : Q → α) := measurable_subtype_coe
  have h := measurableSet_mem_historyInnerFields hT (hV.comp hval) (hF.comp hval) (hw.comp hval)
    (hVout.comp hval) (hAout.comp hval) (fun q ↦ q.2)
    (P := fun q ↦ P q.1) (((hval.comp measurable_fst).prodMk measurable_snd) hP)
  exact hQ.setOf_mem_and (measurable_measure_prodMk_left (ν := volume) h
    (measurableSet_singleton 0).compl)

end Measurable

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
