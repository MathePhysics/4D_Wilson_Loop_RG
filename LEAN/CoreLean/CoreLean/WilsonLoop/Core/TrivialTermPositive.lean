module

public import CoreLean.WilsonLoop.Core.StepRegularSet
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.Core.TrivialStepWeight
public import CoreLean.WilsonLoop.Core.TrivialTerm

/-!
# The new term without large fields is positive over a block field

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`) divides by the value at the trivial field of the trivial term `ℓ₀`, whose
"reference data, the trivial field, lie in the support of all its test functions", and reads the
terms without large fields at the averages of a later background (`lem:background-averages`).  The
step of a term without large fields (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-term`, `def:step-operation`) has one new term with `Λ_{n+1} = 𝕋`, that of
`(Ω_{n+1}, 𝖱, Λ_{n+1}) = (𝕋, ∅, 𝕋)` (`Label.univStepTermIndex`,
`Label.existsUnique_stepTermIndex_newΛ_eq_univ`).  This file proves that this new term, times the
factor `F` of a history (`Density.mulFactor`), is positive over a block field `W` at
which `χ_{n+1}(𝕋)` does not vanish, when the old term is positive and its integrand continuous and
positive, in the block coordinate, at the field `V^{(n)}` of `W` (`HistoryTests.torusReference`),
under the hypotheses with which the step carries a factor (`CoreTerm.StepFactorHyp`), by
`HistoryTests.StepIdentitySetting.stepTermIntegrand_univ_pos_of_complex`.  The step reads the
function `Φ` of the old term, its integrand divided by the test function `χ_n(Ω_n)`, which is asked
to be continuous and not to vanish at `V^{(n)}`.  At the trivial field `V^{(n)} = 1`
(`HistoryTests.MinimiserSetting.torusReference_one`) and `χ_n(Ω_n) = 1` nearby
(`HistoryTests.MinimiserSetting.eventually_labelTest_eq_one`).  The continuity of the new term is in
`Core/TrivialStepTermContinuity.lean`.

## Main statements

* `HistoryTests.StepIdentitySetting.eventually_labelTest_eq_one`: in the setting of
  `thm:step-identity`, the test functions are `1` near the trivial field.
* `HistoryTests.StepIdentitySetting.stepNewField_eq_iff_of_univ`: at `Ω_{n+1} = 𝕋` the field `W`
  is the block field.
* `HistoryTests.StepIdentitySetting.restrict_mem_regularSet_univ`: at `Ω_{n+1} = 𝕋`, a block field
  with plaquettes at most `ε'` lies in `𝒲`;
  `HistoryTests.StepIdentitySetting.restrict_mem_regularSet_univ_of_regionTest_ne_zero`: so does one
  at which `χ_{n+1}(𝕋)` does not vanish.
* `DensityTerm.ComponentForm.fibreReducedIntegrand_of_Z_eq_empty`: without large fields, the
  function `Φ` of a fibre is the reduced integrand in the block coordinate;
  `DensityTerm.ComponentForm.fibreReducedIntegrand_eq_div`: the integrand divided by `χ_n(Ω_n)`.
* `HistoryTests.MinimiserSetting.torusReference_one`: the field `V^{(n)}` of the trivial field is
  trivial.
* `CoreTerm.integrand_newStepTerm_univ_pos_of_blockField`: the new term of `(𝕋, ∅, 𝕋)` is
  positive over a block field; `CoreTerm.integrand_newStepTerm_univ_pos` over the trivial one.
* `CoreTerm.Z_newStepTerm_univ`, `CoreTerm.nonempty_componentForm_newStepTerm_univ`: the new term of
  `(𝕋, ∅, 𝕋)` has no large fields at the order `n + 1` and a component form, so that it has a
  block coordinate.
* `Density.label_term_mulFactor_step_univ`: the term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term
  without large fields has the label of `ℓ₀`.
* `Density.integrand_term_mulFactor_step_univ_pos_of_blockField`: it is positive over a block field;
  `Density.integrand_term_mulFactor_step_univ_pos` over the trivial block field.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`, `lem:background-averages`; Core `lem:step-term`,
  `def:step-operation`, `def:soft-test`, `thm:minimiser`, `thm:step-identity`, `lem:old-tests`.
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

/-- **At `Ω_{n+1} = 𝕋` a block field lies in `𝒲` if its plaquettes are at most `ε'`** (Core, the
proof of `thm:step-identity`, `def:regular-data`): the support of the step is the torus, and the
data on the torus are regular when the plaquettes of the field of the order `n + 1` are small
(`DomainSeq.torus_isRegularData_univ_iff`).  The converse is
`plaqSmallOn_of_restrict_mem_regularSet_univ`. -/
theorem restrict_mem_regularSet_univ {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    (hV : ∀ p : Site (C.cellNum (n + 1)) × Fin 4 × Fin 4, p.2.1 < p.2.2 →
      (plaqDev V p : ℝ) ≤ H.newDataConstant T.ε)
    (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈ T.regularSet Ω Vout := by
  have hf : ℓ.NoLargeFields := Label.univ_mem_newRegions_iff.1 (hΩ ▸ Ω.2)
  change IsRegularData H.cubeTest.hr (ℓ.stepSeq T.hLR Ω) (T.W Ω).sites
    (H.stepNewData ℓ T.hLR Ω T.V (GField.restrict _ V) (T.outField Ω Vout)) _
  rw [T.sites_eq_univ hf hΩ, hf.stepSeq_eq hΩ, DomainSeq.torus_isRegularData_univ_iff,
    stepNewData, Data.withStep_succ, (T.stepNewField_eq_iff_of_univ hΩ (V := V)).2 rfl]
  exact hV

/-- **A block field at which `χ_{n+1}(𝕋)` does not vanish lies in `𝒲`** at `Ω_{n+1} = 𝕋` (Core,
the proof of `lem:step-term`, "The change of variables"; `lem:old-tests`): its plaquettes are at
most `ε'` (`plaqDev_le_of_regionTest_ne_zero`, `restrict_mem_regularSet_univ`). -/
theorem restrict_mem_regularSet_univ_of_regionTest_ne_zero {Ω : ℓ.newRegions hk}
    (hΩ : (Ω : Finset (C.r (n + 1) hk).Idx) = univ) {V : GField G (C.cellNum (n + 1))}
    (hV : H.regionTest (n + 1) hk univ V ≠ 0) (Vout : ℓ.stepOutBonds Ω → G.carrier) :
    GField.restrict (ℓ.stepCoordinateSets T.hLR Ω).coarse V ∈ T.regularSet Ω Vout := by
  have hs : (C.r (n + 1) hk).unionSites (Ω : Finset (C.r (n + 1) hk).Idx) = univ := by
    rw [hΩ, CubeGrid.unionSites_univ]
  exact T.restrict_mem_regularSet_univ hΩ (fun p hp ↦ T.plaqDev_le_of_regionTest_ne_zero (Ω := Ω)
    (hs ▸ hV) hp.ne (DomainSeq.centre_mem_plaqCornerSites hk p.1 p.2.1 p.2.2).1
    (hs ▸ mem_univ _)) Vout

end HistoryTests.StepIdentitySetting

/-- **The field `V^{(n)}` of the trivial block field is trivial** (Core, `eq:evaluation-field`; [WL]
`sec:reference-gas`), in the setting of `thm:minimiser`, for a rule which transports the trivial
field trivially. -/
theorem HistoryTests.MinimiserSetting.torusReference_one [NeZero N] {H : HistoryTests C G} {r : ℝ}
    {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    (hS : H.MinimiserSetting K hr hG eMc) (h𝔱 : H.𝔱.TransportsOne) {n : ℕ} (hk : n < C.k) :
    H.torusReference hk 1 = 1 := by
  have h1 : Function.update (1 : Data G C.toScales) (n + 1) 1 = 1 := Function.update_eq_self _ _
  rw [torusReference, h1]
  exact (hS.minimiserHyp hS.eMc_le_eM _
    (DomainSeq.Support.univ _ K.eM₁ hS.eM₁_le K.R₂)).toMinimiserUniquenessHyp.evaluationField_one
      h𝔱 n hk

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

/-! ### The new term of `(𝕋, ∅, 𝕋)` over a block field -/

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

/-- **The new term of `(𝕋, ∅, 𝕋)` is positive over a block field** (Core, `lem:step-term`,
`def:step-operation`; [WL] `lem:background-averages`, `sec:reference-gas`): for a positive term
without large fields, under the hypotheses with which the step carries a factor (`StepFactorHyp`:
`Φ` bounded, the integrand of the new term Borel, `ϑ_n ≤ (π/2) C₁₂ ε_n`), at a block field `W`
at which `χ_{n+1}(𝕋)` does not vanish, so that `W` lies in the set `𝒲`
(`StepIdentitySetting.restrict_mem_regularSet_univ_of_regionTest_ne_zero`), when the integrand of
the old term is, in its block coordinate, continuous and positive at the field `V^{(n)}` of `W`
(`HistoryTests.torusReference`), and `χ_n(Ω_n)` is continuous there and does not vanish.

The step reads the function `Φ`, the integrand divided by `χ_n(Ω_n)`
(`DensityTerm.ComponentForm.fibreReducedIntegrand_eq_div`), at the fields over `W`, which tend to
`V^{(n)}` as the fluctuation tends to zero (`StepIdentitySetting.stepTermIntegrand_univ_pos`). -/
theorem integrand_newStepTerm_univ_pos_of_blockField (hΛ : t.label.NoLargeFields)
    (hF : t.StepFactorHyp c T) (hpos : t.IsPositive)
    {W : GField G (C.cellNum (n + 1))}
    (hχW : c.historyTests.regionTest (n + 1) hk univ W ≠ 0)
    (hχc : ContinuousAt (c.historyTests.labelTest t.label) (c.historyTests.torusReference hk W))
    (hχ : c.historyTests.labelTest t.label (c.historyTests.torusReference hk W) ≠ 0)
    (hc : ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V))
      (c.historyTests.torusReference hk W))
    (h1 : 0 < t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm
      (c.historyTests.torusReference hk W)))
    {y : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field}
    (hy : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).toBlock y = W) :
    0 < (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand y := by
  have hZ := Label.noLargeFields_iff_Z_eq_empty.1 hΛ
  have φ : f.Fields := fun X ↦ (Label.isEmpty_largeComponents_of_Z_eq_empty hZ).elim X
  have := Label.isEmpty_largeComponents_of_Z_eq_empty hZ
  have hΩ := Label.coe_univRegion (hk := hk) hΛ
  obtain ⟨M, hM⟩ := hF.bounded
  set S := T.componentFibre hT f φ
  have hW := S.restrict_mem_regularSet_univ_of_regionTest_ne_zero hΩ hχW
  have hN (Vo : GField G (C.cellNum n)) :
      c.historyTests.stepNewField t.label S.hLR (Label.univRegion hΛ) (GField.restrict _ W) Vo =
        W := (S.stepNewField_eq_iff_of_univ hΩ).2 rfl
  have hV (Vout) : S.fibreField (Label.univRegion hΛ) (GField.restrict _ W)
      (S.outField (Label.univRegion hΛ) Vout) = c.historyTests.torusReference hk W := by
    rw [S.fibreField_eq_stepEvaluationFieldAt hΩ (hW _), S.stepEvaluationFieldAt_eq hΛ hΩ, hN]
  have hΦ := funext (f.fibreReducedIntegrand_eq_div c hZ φ)
  have key (Vout Aout) : 0 < S.stepTermIntegrand (Label.univRegion hΛ) ∅ t' univ
      (f.fibreReducedIntegrand c φ) (GField.restrict _ W) Vout Aout := by
    refine S.stepTermIntegrand_univ_pos_of_complex hΩ hF.ϑ_le
      (f.measurable_fibreReducedIntegrand_right c _) ⟨M, fun V ↦ ?_⟩ (fun V ↦ ?_) (hW _) ?_ ?_ ?_
      t' _
    · rw [f.fibreReducedIntegrand_of_Z_eq_empty c hZ]
      exact hM _
    · rw [f.fibreReducedIntegrand_of_Z_eq_empty c hZ]
      exact reducedIntegrand_nonneg hpos _
    · rwa [hN, hΩ, CubeGrid.unionSites_univ]
    · rw [hV, hΦ]
      exact hc.div (Complex.continuous_ofReal.continuousAt.comp hχc) (Complex.ofReal_ne_zero.2 hχ)
    · rw [hV, hΦ]
      exact div_pos h1 (Complex.zero_lt_real.2
        ((c.historyTests.labelTest_mem_Icc _ _).1.lt_of_ne' hχ))
  rw [integrand_newStepTerm_of_measurable (hF.measurable hT _ _ _)]
  dsimp only [CoreTerm.stepTermIntegrand]
  rw [stepTermW_eq_restrict_of_toBlock_eq hΛ (hk := hk) hy,
    Subsingleton.elim (stepTermFibre y) φ]
  exact key _ _

/-- **The new term of `(𝕋, ∅, 𝕋)` is positive at a field over the trivial block field** (Core,
`lem:step-term`, `def:step-operation`; [WL] `sec:reference-gas`, `eq:flat-value-ratio`): for a
positive term without large fields, under the hypotheses with which the step carries a factor
(`StepFactorHyp`: `Φ` bounded, the integrand of the new term Borel, `ϑ_n ≤ (π/2) C₁₂ ε_n`), when
its integrand is continuous and positive at the trivial field in the block coordinate
(`integrand_newStepTerm_univ_pos_of_blockField` at `W = 1`, where `V^{(n)} = 1` and `χ_n(Ω_n) = 1`
nearby, `StepIdentitySetting.eventually_labelTest_eq_one`). -/
theorem integrand_newStepTerm_univ_pos (hΛ : t.label.NoLargeFields) (hF : t.StepFactorHyp c T)
    (hpos : t.IsPositive)
    (hc : ContinuousAt (fun V ↦ t.integrand
      ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm V)) 1)
    (h1 : 0 < t.integrand ((t.blockEquiv (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨f⟩).symm 1))
    {y : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).Field}
    (hy : (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).toBlock y = 1) :
    0 < (t.newStepTerm c f T hT (Label.univRegion hΛ) ∅ t' univ).integrand y := by
  have h𝔱 := T.minimiserSetting.torusReference_one T.transportsOne hk
  have hκ := T.hyp.numbers.κs_pos
  have hχc : ContinuousAt (c.historyTests.labelTest t.label) 1 :=
    continuousAt_const.congr ((T.eventually_labelTest_eq_one t.label).mono fun _ hV ↦ hV.symm)
  have hχ : c.historyTests.labelTest t.label 1 ≠ 0 :=
    (T.minimiserSetting.labelTest_one hκ _).trans_ne one_ne_zero
  rw [← h𝔱] at hc h1 hχc hχ
  exact integrand_newStepTerm_univ_pos_of_blockField hΛ hF hpos
    ((T.minimiserSetting.regionTest_one hκ ..).trans_ne one_ne_zero) hχc hχ hc h1 hy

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

/-- **The term of `F T ϱ` of the index `(𝕋, ∅, 𝕋)` of a term without large fields is positive
over a block field** (Core, `lem:step-term`, `thm:step-density`; [WL] `lem:background-averages`,
`sec:reference-gas`, `eq:history-factor`): the new term is
(`CoreTerm.integrand_newStepTerm_univ_pos_of_blockField`), and the factor `F` of a history is a
positive real number (`CoreTerm.historyFactor_pos`). -/
theorem integrand_term_mulFactor_step_univ_pos_of_blockField (σ : ϱ.StepData c hk) (a : ℝ)
    {i : ϱ.Index} (hΛ : (ϱ.term i).label.NoLargeFields)
    (hF : (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hpos : (ϱ.term i).IsPositive) {W : GField G (C.cellNum (n + 1))}
    (hχW : c.historyTests.regionTest (n + 1) hk univ W ≠ 0)
    (hχc : ContinuousAt (c.historyTests.labelTest (ϱ.term i).label)
      (c.historyTests.torusReference hk W))
    (hχ : c.historyTests.labelTest (ϱ.term i).label (c.historyTests.torusReference hk W) ≠ 0)
    (hc : ContinuousAt (fun V ↦ (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm V))
      (c.historyTests.torusReference hk W))
    (h1 : 0 < (ϱ.term i).integrand (((ϱ.term i).blockEquiv
      (Label.noLargeFields_iff_Z_eq_empty.1 hΛ) ⟨σ.componentForm i⟩).symm
      (c.historyTests.torusReference hk W)))
    {y : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).Field}
    (hy : (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).toBlock y = W) :
    0 < (((ϱ.step σ).mulFactor a).term ⟨i, Label.univStepTermIndex hΛ⟩).integrand y :=
  mul_pos (CoreTerm.integrand_newStepTerm_univ_pos_of_blockField hΛ hF hpos hχW hχc hχ hc h1 hy)
    (CoreTerm.historyFactor_pos _ _ _)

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
