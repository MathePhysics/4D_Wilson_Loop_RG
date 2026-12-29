module

public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The new term of the trivial term is positive at the trivial field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`) divides by the value at the trivial field of the trivial term `ℓ₀`, whose
"reference data, the trivial field, lie in the support of all its test functions".  The step of a
term without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`,
`def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of `(Ω_{n+1}, 𝖱, Λ_{n+1}) =
(𝕋, ∅, 𝕋)` (`Label.univStepTermIndex`, `Label.existsUnique_stepTermIndex_newΛ_eq_univ`).  This file
proves that this new term, times the factor `F` of a history (`Density.mulFactor`), is positive at
the field over the trivial block field, when the old term is positive and its integrand continuous
and positive at the trivial field in the block coordinate, under the hypotheses with which the step
carries a factor (`CoreTerm.StepFactorHyp`), by
`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`.  The step reads the
function `Φ` of the old term, its integrand divided by the test function `χ_n(Ω_n)`; near the
trivial field `χ_n(Ω_n) = 1` (`HistoryTests.MinimiserSetting.eventually_labelTest_eq_one`), so that
`Φ` is the integrand there.  This rests on the continuity of the plaquette tests at the trivial
field (`HistoryTests.MinimiserSetting.tendsto_test_nhds_one`, proved by `continuousAt_cubeTest`), so
that the positivity is proved with no `sorry` beyond the hypotheses of `thm:minimiser`.  The
continuity of the new term is in `Core/TrivialStepTermContinuity.lean`.

## Main statements

* `HistoryTests.StepIdentitySetting.eventually_labelTest_eq_one`: in the setting of
  `thm:step-identity`, the test functions are `1` near the trivial field.
* `HistoryTests.StepIdentitySetting.stepNewField_eq_iff_of_univ`: at `Ω_{n+1} = 𝕋` the field `W`
  is the block field.
* `DensityTerm.ComponentForm.fibreReducedIntegrand_of_Z_eq_empty`: without large fields, the
  function `Φ` of a fibre is the reduced integrand in the block coordinate;
  `DensityTerm.ComponentForm.fibreReducedIntegrand_eq_div`: the integrand divided by `χ_n(Ω_n)`.
* `CoreTerm.integrand_newStepTerm_univ_pos`: the new term of `(𝕋, ∅, 𝕋)` is positive at a field
  over the trivial block field.
* `CoreTerm.Z_newStepTerm_univ`, `CoreTerm.nonempty_componentForm_newStepTerm_univ`: the new term of
  `(𝕋, ∅, 𝕋)` has no large fields at the order `n + 1` and a component form, so that it has a
  block coordinate.
* `Density.label_term_mulFactor_step_univ`: the term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term
  without large fields has the label of `ℓ₀`.
* `Density.integrand_term_mulFactor_step_univ_pos`: it is positive at a field over the trivial block
  field.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Core `lem:step-term`, `def:step-operation`,
  `def:soft-test`, `thm:minimiser`, `thm:step-identity`, `lem:old-tests`.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The test function near the trivial field -/

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k}

/-- **In the setting of `thm:step-identity` the test functions of the order `n` are `1` near the
trivial field** (Core, `def:density`, `def:soft-test`; [WL] `sec:reference-gas`;
`MinimiserSetting.eventually_labelTest_eq_one`, with `κ_s > 0` and `ε_n > 0` of the numbers of
`lem:old-tests`). -/
theorem eventually_labelTest_eq_one (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
    (ℓ' : Label C n) : ∀ᶠ V in 𝓝 1, H.labelTest ℓ' V = 1 :=
  T.minimiserSetting.eventually_labelTest_eq_one T.hyp.numbers.κs_pos T.hyp.numbers.ε_pos ℓ'

variable (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

/-- **At `Ω_{n+1} = 𝕋` the field `W` is the block field** (Core, `thm:step-identity`): every bond of
`T^{(n+1)}` is one of `𝖼(Ω_{n+1})`, so that `(W, M(V^{out}_n)) = V` exactly when `W` is the
restriction of `V`. -/
theorem stepNewField_eq_iff_of_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ)
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
    {V : GField G (C.cellNum (n + 1))} :
    H.stepNewField ℓ T.hLR Ω w Vo = V ↔ w = GField.restrict _ V := by
  refine ⟨fun h ↦ h ▸ (GField.restrict_glue _ _).symm, fun h ↦ ?_⟩
  subst h
  funext μ x
  have hb : (μ, x) ∈ (ℓ.stepCoordinateSets T.hLR Ω).coarse := by
    rw [Label.coarse_stepCoordinateSets, hΩ, CubeGrid.unionSites_univ, Scales.bondsMeeting_univ]
    exact mem_univ _
  exact GField.glue_of_mem hb

end HistoryTests.StepIdentitySetting

/-! ### `Φ` without large fields -/

namespace DensityTerm.ComponentForm

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm) (c : DensityConstants C G)

/-- **Without large fields `Φ` of a fibre is the reduced integrand in the block coordinate** (Core,
`def:density`(iv), the proof of `lem:step-term`, "The integrand as a function of `V_n`"): the fields
of the components are a point (`Fields` is a product over no component), and the field of the term
over `V` is the field over `V` of the block coordinate (`DensityTerm.blockEquiv`). -/
theorem fibreReducedIntegrand_of_Z_eq_empty (h : t.label.Z n = ∅) (φ : f.Fields) :
    f.fibreReducedIntegrand c φ = t.reducedIntegrand c ∘ (t.blockEquiv h ⟨f⟩).symm := by
  have := Label.isEmpty_largeComponents_of_Z_eq_empty h
  funext V
  have hφ : (f.split ((t.blockEquiv h ⟨f⟩).symm V)).2 = φ := Subsingleton.elim _ _
  have := fibreReducedIntegrand_toBlock (f := f) (c := c) ((t.blockEquiv h ⟨f⟩).symm V)
  rwa [hφ, DensityTerm.toBlock_blockEquiv_symm, totalWeight, Finset.univ_eq_empty,
    Finset.prod_empty, one_smul] at this

/-- **Without large fields `Φ` of a fibre is the integrand divided by `χ_n(Ω_n)`** (Core, the proof
of `lem:step-term`, "The integrand as a function of `V_n`"): `Φ` is the reduced integrand in the
block coordinate (`fibreReducedIntegrand_of_Z_eq_empty`), the integrand divided by the test
function, with the convention `F/0 = 0` (`CoreTerm.reducedIntegrand`). -/
theorem fibreReducedIntegrand_eq_div (h : t.label.Z n = ∅) (φ : f.Fields)
    (V : GField G (C.cellNum n)) :
    f.fibreReducedIntegrand c φ V =
      t.integrand ((t.blockEquiv h ⟨f⟩).symm V) / (c.historyTests.labelTest t.label V : ℂ) := by
  rw [fibreReducedIntegrand_of_Z_eq_empty f c h, Function.comp_apply, CoreTerm.reducedIntegrand,
    CoreTerm.testFunction, DensityTerm.toBlock_blockEquiv_symm]

end DensityTerm.ComponentForm

/-! ### The new term of `(𝕋, ∅, 𝕋)` at the trivial field -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {t' : ℝ≥0∞}

/-- **The field `W` of a field of the new term of `Ω_{n+1} = 𝕋` is its block field** (Core,
`def:step-operation`, `thm:step-identity`): every bond of `T^{(n+1)}` is one of `𝖼(Ω_{n+1})`, so
`W` is the restriction of the block field (`StepIdentitySetting.stepNewField_eq_iff_of_univ`). -/
theorem stepTermW_eq_restrict_of_toBlock_eq (hΛ : t.label.NoLargeFields)
    {y : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ} {V : GField G (C.cellNum (n + 1))}
    (hy : t.stepTermToBlock c f T (Label.univRegion hΛ) ∅ univ y = V) :
    stepTermW y = GField.restrict _ V :=
  (T.stepNewField_eq_iff_of_univ (Label.coe_univRegion hΛ)).1 hy

/-- A field of the new term of `Ω_{n+1} = 𝕋` over the trivial block field has `W = 1`
(`stepTermW_eq_restrict_of_toBlock_eq`). -/
theorem stepTermW_eq_one_of_toBlock_eq_one (hΛ : t.label.NoLargeFields)
    {y : t.stepTermField c f T (Label.univRegion hΛ) ∅ univ}
    (hy : t.stepTermToBlock c f T (Label.univRegion hΛ) ∅ univ y = 1) : stepTermW y = 1 :=
  stepTermW_eq_restrict_of_toBlock_eq hΛ hy

/-- **The new term of `(𝕋, ∅, 𝕋)` is positive at a field over the trivial block field** (Core,
`lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`, `eq:flat-value-ratio`): for a
positive term without large fields, under the hypotheses with which the step carries a factor
(`StepFactorHyp`: `Φ` bounded, the integrand of the new term Borel, `ϑ_n ≤ (π/2) C₁₂ ε_n`), when
its integrand is continuous and positive at the trivial field in the block coordinate
(`StepIdentitySetting.stepTermIntegrand_univ_one_pos_of_complex`).  The step reads the function `Φ`
(the reduced integrand), which is the integrand near the trivial field, where `χ_n(Ω_n) = 1`
(`StepIdentitySetting.eventually_labelTest_eq_one`). -/
theorem integrand_newStepTerm_univ_pos (hΛ : t.label.NoLargeFields) (hF : t.StepFactorHyp c T)
    (hpos : t.IsPositive)
    (hc : ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) 1)
    (h1 : 0 < t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm 1))
    {y : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field}
    (hy : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).toBlock y = 1) :
    0 < (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand y := by
  have hZ := Label.noLargeFields_iff_Z_eq_empty.1 hΛ
  obtain ⟨M, hM⟩ := hF.bounded
  have he : (fun V ↦ t.reducedIntegrand c ((t.blockEquiv hZ ⟨f⟩).symm V)) =ᶠ[𝓝 1]
      fun V ↦ t.integrand ((t.blockEquiv hZ ⟨f⟩).symm V) :=
    (T.eventually_labelTest_eq_one t.label).mono fun V hV ↦
      reducedIntegrand_of_testFunction_eq_one (by
        rw [testFunction, DensityTerm.toBlock_blockEquiv_symm]
        exact hV)
  have hΦ := f.fibreReducedIntegrand_of_Z_eq_empty c hZ y.1
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
  dsimp only [CoreTerm.stepTermIntegrand]
  rw [stepTermW_eq_one_of_toBlock_eq_one hΛ (hk := hk) hy, hΦ]
  refine (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand_univ_one_pos_of_complex rfl
    hF.ϑ_le ((t.measurable_reducedIntegrand c).comp (MeasurableEquiv.measurable _))
    ⟨M, fun V ↦ hM _⟩ (fun V ↦ reducedIntegrand_nonneg hpos _) (hc.congr he.symm)
    (h1.trans_eq he.eq_of_nhds.symm) t' _ _

/-- **The new term of `(𝕋, ∅, 𝕋)` of a term without large fields has the label of `ℓ₀`** (Core,
`eq:step-term`; `Label.step_eq_top_iff`). -/
theorem label_newStepTerm_univ (hΛ : t.label.NoLargeFields) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).label = Label.top C (n + 1) hk :=
  (Label.step_eq_top_iff _ T.hLR).2
    ⟨Label.noLargeFields_iff_eq_top.1 hΛ, (Label.univStepTermIndex (hk := hk) hΛ).newΛ_choice⟩

variable (c f T hT t') in
/-- **The new term of `(𝕋, ∅, 𝕋)` has no large fields** (Core, `def:density`(iv), `eq:step-term`):
its label is that of `ℓ₀` (`label_newStepTerm_univ`), so that it has a block coordinate
(`DensityTerm.blockEquiv`). -/
theorem Z_newStepTerm_univ (hΛ : t.label.NoLargeFields) :
    (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).label.Z (n + 1) = ∅ :=
  Label.Z_eq_empty_of_eq_top (label_newStepTerm_univ hΛ)

variable (c f T hT t') in
/-- **The new term of `(𝕋, ∅, 𝕋)` has a component form** (Core, `def:density`(iv), `lem:step-term`;
`newStepTermComponentForm`), so that its block coordinate (`DensityTerm.blockEquiv`) is defined. -/
theorem nonempty_componentForm_newStepTerm_univ (hΛ : t.label.NoLargeFields) :
    Nonempty (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).ComponentForm :=
  ⟨t.newStepTermComponentForm c f T
    (subset_of_eq (Label.univStepTermIndex (hk := hk) hΛ).newΛ_choice) hT t'⟩

end CoreTerm

/-! ### The term of `F T ϱ` -/

namespace Density

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields has the label
of `ℓ₀`** (Core, `eq:step-term`; `label_term_step_eq_top_iff`, `Label.noLargeFields_iff_eq_top`). -/
theorem label_term_mulFactor_step_univ (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index}
    (hΛ : (ϱ.term i).label.NoLargeFields) :
    (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).label =
      Label.top C (n + 1) hk :=
  (ϱ.label_term_step_eq_top_iff σ i _).2 ⟨Label.noLargeFields_iff_eq_top.1 hΛ, rfl⟩

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields is positive at
the field over the trivial block field** (Core, `lem:step-term`, `thm:step-density`; [WL]
`sec:reference-gas`, `eq:history-factor`): the new term is
(`CoreTerm.integrand_newStepTerm_univ_pos`), and the factor `F` of a history is a positive real
number (`CoreTerm.historyFactor_pos`). -/
theorem integrand_term_mulFactor_step_univ_pos (σ : ϱ.StepData c hk) (a : ℝ) {i : ϱ.Index}
    (hΛ : (ϱ.term i).label.NoLargeFields) (hF : (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hpos : (ϱ.term i).IsPositive)
    (hc : ContinuousAt (fun V ↦ (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm V)) 1)
    (h1 : 0 < (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm 1))
    {y : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).Field}
    (hy : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).toBlock y = 1) :
    0 < (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand y :=
  mul_pos (CoreTerm.integrand_newStepTerm_univ_pos hΛ hF hpos hc h1 hy)
    (CoreTerm.historyFactor_pos _ _ _)

end Density

end WilsonLoop

end CoreLean
