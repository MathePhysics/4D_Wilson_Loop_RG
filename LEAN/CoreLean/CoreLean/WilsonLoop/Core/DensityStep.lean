module

public import CoreLean.WilsonLoop.Core.StepTermIdentity
public import CoreLean.WilsonLoop.Core.StepTermIndex

/-!
# The step on a density, `T ϱ_n` — `thm:step-density`, `lem:step-term`, `eq:step-term`

Core `thm:step-density` (`Continuum Limit Drafts/BALABAN_CORE.tex`) lets `T ϱ_n` be "the image of
`ϱ_n` under the average `V_n ↦ M(V_n)`", and `lem:step-term` writes the image of each term of
`ϱ_n` as a sum of terms of the order `n + 1`, one for each region `Ω_{n+1}`, set `𝖱` and union
`Λ_{n+1}` (`eq:step-term`).  [WL] `thm:densities` and `def:construction` use it in
`ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n`.  This file defines `T ϱ_n` as a density (`Density`, data), whose terms
are the new terms `CoreTerm.stepTerm` of `Core/StepTermDensity.lean`, and states its
characterising properties: its measure is the image of the measure of `ϱ_n` under the average
(`eq:step-term`), it is positive, and it has the total mass of `ϱ_n`.

## Main definitions

* `CoreTerm.newStepTerm`: the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`, defined with no hypothesis;
  it is `CoreTerm.stepTerm` whenever the integrand of the latter is Borel
  (`newStepTerm_eq_stepTerm`), which holds for a term of a density under the hypotheses of
  `prop:boundary-change` (`CoreTerm.measurable_stepTermIntegrand`).
* `CoreTerm.StepTermHyp`: the hypotheses of `lem:step-term` for one term; it extends
  `CoreTerm.StepFactorHyp`, those with which the step carries a bounded factor.
* `Density.StepData`: the data of the step on a density: the numbers `O` of `lem:old-tests`, the
  factor `K_m ≥ 1` of the threshold `ϑ_n / K_m` of the regions `Λ_{n+1}` (`StepData.threshold`),
  and for each term a component form and a setting of `thm:step-identity` with its reference
  families. `Density.StepData.Hyp` gives the hypotheses of `lem:step-term` for every term.
* `Density.step ϱ σ`: **`T ϱ_n`**, the density of the order `n + 1` whose terms are the new terms
  of the terms of `ϱ_n`, with the couplings of `ϱ_n`.

## Main statements

* `CoreTerm.isPositive_newStepTerm`, `Density.isPositive_step`: the new terms of a positive term
  of a density are positive (Core, `thm:inductive`(i), "The positivity of the terms").
* `CoreTerm.isCutoff_newStepTerm`, `Density.isCutoff_term_step`: the new terms carry the cut-off
  function `φ_{n+1} = Label.cutoff` of their label (Core, `def:density`(i), the proof of
  `thm:step-density`, "The weight of the action").
* `CoreTerm.StepTermHyp.complexIntegral_eq_sum`: **`eq:step-term`** for one term, with the new
  terms `newStepTerm` and the sum over `Label.StepTermIndex` (`Core/StepTermIndex.lean`), the
  triples `(Ω_{n+1}, 𝖱, Λ_{n+1})` whose `Λ_{n+1}` is a region of the cascade; the terms of the other
  unions vanish (`CoreTerm.complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions`).
* `CoreTerm.StepTermHyp.map_toMeasure_eq_sum`: the image of the measure of a positive term under
  the average is the sum of the measures of its new terms (`eq:step-term`, measure form).
* `Density.StepData.Hyp.toMeasure_step`: **`T ϱ_n` is the image of `ϱ_n` under the average**
  (Core, `thm:step-density`, "Let `T ϱ_n` be the image of `ϱ_n` under the average", with
  `eq:step-term`).
* `Density.StepData.Hyp.toMeasure_step_apply_univ`: `T ϱ_n` has the total mass of `ϱ_n`.
* `DensityConstants.minimiserSetting`: the setting of `thm:minimiser` for constants of densities.
* `Density.StepData.exists_isConstruction`: the step data of the construction exist under the
  Core's hypotheses on the numbers. See `Core/DensityStepConstruction.lean` for this result
  and the image measure for those data.

## Implementation notes

* **Total definitions.**  `CoreTerm.stepTerm` takes the measurability of its integrand as an
  argument; it holds under the hypotheses of `prop:boundary-change`, not for every term.  The new
  term `newStepTerm` takes the integrand where it is Borel and `0` otherwise
  (`stepTermOfIntegrand`), so that the step is defined for every density and every choice of the
  data.  Its label, fields, measure, block field and state are those of `stepTerm` with no
  hypothesis.
* **What the characterisation reads.**  Users of `T ϱ_n` should use `toMeasure_step` (the image
  measure), `isPositive_step` and the term-level `eq:step-term`
  (`StepTermHyp.complexIntegral_eq_sum`), not the unfolding of `Density.step`.
* **The data of the step.**  The numbers of `thm:minimiser` are those of the density constants;
  the threshold is `ϑ_n / K_m`.  The setting of `thm:step-identity` of a term and the component
  form of its measure are given per term; the coupling, the supports and `ε̂` of the settings are
  pinned to the Core's, and the component forms to given ones, by `StepData.IsConstruction`.  The
  measure of `T ϱ_n` does not depend on these choices (`toMeasure_step`), but its split into terms
  does, and the statements about single terms are about the step with the data of the
  construction.
* **What is still owed** (the same as for `stepTerm`, ledger): the new terms carry the action, the
  fluctuation fields and the pending variables of the old term at the base point of the fibre,
  not the action `𝒩` of `eq:step-exponent` with the local form of `𝐓_{n+1}` (the weights of the
  components, `𝔑`, `𝔚`, `𝗃_b` and the factors `𝗓_c` of `lem:jacobian-factor`).  So no clause of
  `IsDensity` is claimed for `T ϱ_n` here; the measure is the Core's.  That the data of its terms
  have a history at the points of their history sets, and that these carry the integrands, is in
  `Core/StepTermHistory.lean`.
* **The couplings.**  `DensityCouplings` holds the couplings, the coefficients and the families of
  regular terms of all the scales, so the couplings of `T ϱ_n` are those of `ϱ_n`; that its
  families at the scale `n + 1` are `𝐄^{(n+1)}`, `𝐄^{(n+1)}_c` (`thm:step-density`(ii)) is a
  property of the construction which chooses them.

## References

* Core, `thm:step-density`, `lem:step-term` and its proof, `eq:step-term`,
  `def:step-operation`, `thm:inductive`(i).
* [WL] `thm:densities`, `def:construction`, `eq:history-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal ComplexOrder

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The measure of a positive term on a set -/

namespace ExpansionTerm

variable {V : Type*} [MeasurableSpace V] {u : ExpansionTerm V}

/-- **The integral of an indicator against a positive term is the measure `𝐓[F]` of the set**
(`IsPositive.complexIntegral_eq_integral`, `integral_indicator_one`). -/
theorem IsPositive.complexIntegral_indicator_one (h : u.IsPositive) {s : Set V}
    (hs : MeasurableSet s) :
    u.complexIntegral (fun v ↦ ((s.indicator 1 v : ℝ) : ℂ)) = (u.toMeasure.real s : ℂ) := by
  rw [h.complexIntegral_eq_integral (f := fun v ↦ ((s.indicator (1 : V → ℝ) v : ℝ) : ℂ))
      (Complex.measurable_ofReal.comp (measurable_one.indicator hs)).aestronglyMeasurable,
    integral_complex_ofReal, integral_indicator_one hs]

end ExpansionTerm

/-! ### The new terms of a term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (hT : T.HasReferenceFamilies) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx)

open scoped Classical in
/-- **The new term `T^{(n+1)}` of `(Ω_{n+1}, 𝖱, Λ_{n+1})`, with no hypothesis** (Core,
`lem:step-term`, `def:step-operation`): the term `stepTerm` with the integrand
`stepTermIntegrand` where that is Borel, and `0` otherwise (`stepTermOfIntegrand`).  For a term
of a density under the hypotheses of `prop:boundary-change` the integrand is Borel
(`measurable_stepTermIntegrand`), and the new term is `stepTerm` (`newStepTerm_eq_stepTerm`). -/
def newStepTerm : CoreTerm C G (n + 1) :=
  t.stepTermOfIntegrand c f T hT Ω R Λ
    (if Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) then
      t.stepTermIntegrand c f T hT Ω R t' Λ else 0)
    (by split_ifs with h; exacts [h, measurable_const])
    (t.stepTermWeight c f T hT Ω R t' Λ) (t.measurable_stepTermWeight c f T hT Ω R t' Λ)

variable {t c f T hT Ω R t' Λ} in
/-- **The new term is `stepTerm` when the integrand of the latter is Borel.** -/
theorem newStepTerm_eq_stepTerm (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ)) :
    t.newStepTerm c f T hT Ω R t' Λ = t.stepTerm c f T hT Ω R t' Λ hm :=
  t.stepTermOfIntegrand_congr c f T hT Ω R Λ _ _ (ite_eq_left hm) _ _

open scoped Classical in
/-- The integrand of the new term: `stepTermIntegrand` where it is Borel, `0` otherwise. -/
theorem integrand_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y =
      if Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) then
        t.stepTermIntegrand c f T hT Ω R t' Λ y else 0 := by
  split_ifs with h
  · exact congrFun (ite_eq_left h) y
  · exact congrFun (ite_eq_right h) y

variable {t c f T hT Ω R t' Λ} in
/-- The integrand of the new term is `stepTermIntegrand` when the latter is Borel. -/
theorem integrand_newStepTerm_of_measurable
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = t.stepTermIntegrand c f T hT Ω R t' Λ y :=
  congrFun (ite_eq_left hm) y

variable {t c f T hT Ω R t' Λ} in
/-- The integrand of the new term vanishes when `stepTermIntegrand` is not Borel. -/
theorem integrand_newStepTerm_of_not_measurable
    (hm : ¬Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0 :=
  congrFun (ite_eq_right hm) y

variable {t c f T hT Ω R t' Λ} in
/-- **The integrand of the new term of a union `Λ` which is not a region of the cascade vanishes**
(Core, `def:step-operation`: its factor `𝟏_Λ` is zero). -/
theorem integrand_newStepTerm_eq_zero_of_notMem_cascadeRegions
    (hΛ : Λ ∉ C.cascadeRegions hk Ω R) (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).integrand y = 0 := by
  rw [integrand_newStepTerm]
  split_ifs
  · exact congrFun (stepTermIntegrand_eq_zero_of_notMem_cascadeRegions hΛ) y
  · rfl

variable {t c f T hT Ω R t' Λ} in
/-- **The new term of a union `Λ` which is not a region of the cascade does not contribute to
`eq:step-term`** (Core, `def:step-operation`): its integrand vanishes. -/
theorem complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hΛ : Λ ∉ C.cascadeRegions hk Ω R) (F : GField G (C.cellNum (n + 1)) → E) :
    (t.newStepTerm c f T hT Ω R t' Λ).complexIntegral F = 0 := by
  simp [ExpansionTerm.complexIntegral, integrand_newStepTerm_eq_zero_of_notMem_cascadeRegions hΛ]

/-- **The label of the new term is the label of the step** of the choice
`ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`, with no hypothesis. -/
@[simp]
theorem label_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).label = t.label.step (.ofCascade Ω R Λ) T.hLR :=
  rfl

/-- The weight of the new term is the tests of the step (`stepTermWeight`), with no
hypothesis. -/
@[simp]
theorem weight_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).weight = t.stepTermWeight c f T hT Ω R t' Λ :=
  rfl

/-- The fields of the new term are `(φ, V^{out}_n, W, A'^{out})`. -/
theorem field_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).Field = t.stepTermField c f T Ω R Λ :=
  rfl

/-- The measure of the new term is `∏_X τ_X ⊗ Haar ⊗ Haar ⊗ Lebesgue`. -/
theorem measure_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).measure = t.stepTermMeasure c f T Ω R Λ :=
  rfl

@[simp]
theorem toBlock_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).toBlock y = t.stepTermToBlock c f T Ω R Λ y :=
  rfl

/-- **The action of the new term** is that of the old term with the cut-off function `φ_{n+1}` of
the new label (`Label.cutoff`; Core, `thm:step-density`, the proof, "The weight of the action");
its other data are not yet the action `𝒩` of `eq:step-exponent` (debt #920). -/
theorem action_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).action =
      t.action.updateCutoff (n + 1) ((t.label.step (.ofCascade Ω R Λ) T.hLR).cutoff (n + 1)) :=
  rfl

/-- **The cut-off function `φ_{n+1}` of the new term is that of its label** (`Label.cutoff`), the
function which the factor `F_{n+1}` of `thm:step-density` reads (`CoreTerm.historyFactor`). -/
@[simp]
theorem cutoff_newStepTerm_succ :
    (t.newStepTerm c f T hT Ω R t' Λ).action.cutoff (n + 1) =
      (t.newStepTerm c f T hT Ω R t' Λ).label.cutoff (n + 1) :=
  TermAction.cutoff_updateCutoff_self _ _ _

/-- The cut-off functions of the other scales are those of the old term. -/
theorem cutoff_newStepTerm_of_ne {j : ℕ} (hj : j ≠ n + 1) :
    (t.newStepTerm c f T hT Ω R t' Λ).action.cutoff j = t.action.cutoff j :=
  TermAction.cutoff_updateCutoff_of_ne _ _ _ hj

/-- **The cut-off function `φ_{n+1}` of the new term is a cut-off function of its label** (Core,
`def:density`(i) at the scale `n + 1`, as the proof of `thm:step-density` chooses it): values in
`[0, 1]`, `0` outside `Λ_{n+1}`, `1` on `Λ^{∼-1}_{n+1}`. -/
theorem isCutoff_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).label.IsCutoff (n + 1) hk
      ((t.newStepTerm c f T hT Ω R t' Λ).action.cutoff (n + 1)) := by
  rw [cutoff_newStepTerm_succ]
  exact Label.isCutoff_cutoff _ _ _

/-- The new term is formed from `τ_t` by the step of the choice `ofCascade Ω_{n+1} 𝖱 Λ_{n+1}`. -/
@[simp]
theorem formation_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).formation =
      t.formation.step hk (.ofCascade Ω R Λ) T.hLR :=
  rfl

@[simp]
theorem history_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).history = t.stepTermHistory c f T hT Ω R Λ :=
  rfl

/-- The data of the new term are those of the new sequence at the fibre; with the action, the
fluctuation fields and the pending variables of the old term at the base point of the fibre,
the state is not yet the Core's (debt #920). -/
@[simp]
theorem data_newStepTerm (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).data y = t.stepTermData c f T Ω R Λ y :=
  rfl

/-- **The background of the new term is that of its label at its data**
(`HasAxialBackground`), with no hypothesis. -/
theorem hasAxialBackground_newStepTerm :
    (t.newStepTerm c f T hT Ω R t' Λ).HasAxialBackground c c.historyTests.𝔱 :=
  fun _ _ ↦ rfl

/-! ### Positivity -/

variable {t c f T hT Ω R t' Λ} in
/-- **The new terms of a positive term are positive** (Core, `thm:inductive`(i), "The positivity
of the terms"): the reduced integrand `Φ` of a positive term on the fibres is nonnegative
(`fibreReducedIntegrand_nonneg`), and the other factors of the integrand are nonnegative
(`stepTermIntegrand_nonneg_of_complex`). -/
theorem isPositive_newStepTerm (hpos : t.IsPositive) :
    (t.newStepTerm c f T hT Ω R t' Λ).IsPositive := by
  intro y
  rw [integrand_newStepTerm]
  split_ifs
  · exact StepIdentitySetting.stepTermIntegrand_nonneg_of_complex _ _ _ _ _
      (f.fibreReducedIntegrand_nonneg hpos _) _ _ _
  · exact le_rfl

/-! ### `eq:step-term` -/

/-- **The hypotheses of `lem:step-term` with which the step carries a bounded factor** ([WL]
`prop:step-identity`, `eq:carried-step`): `Φ` is bounded, the numbers satisfy the hypotheses of
`prop:boundary-change`, `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` for every region, and `ϑ_n ≤ (π/2) C₁₂ ε_n`.
These are the clauses of `StepTermHyp` which the bound `|𝖨⟨F⟩| ≤ sup |F| 𝖨` and the identity
`T(W ϱ) = ⟨F⟩ T ϱ` use (`Core/CarriedFactor.lean`).  They do not ask the regularity of the data
(`StepTermHyp.dataRegular`). -/
structure StepFactorHyp : Prop where
  /-- `Φ` is bounded.  Assumed; the Core proves it (the proof of `lem:step-term`, "The identity of
  the step"; ledger #922; for a density, `IsDensity.exists_norm_reducedIntegrand_le`). -/
  bounded : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M
  /-- The numbers satisfy the hypotheses of `prop:boundary-change`. -/
  boundaryChange : ∃ B : BoundaryChangeConstants,
    K.IsBoundaryChangeConstants hr hG eMc O B ∧ c.historyTests.BoundaryChangeNumbers B O n T.ε
  /-- `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` for every region (`Label.boundaryHull`): the Core's clause
  `Λ_n ⊆ W(Ω_{n+1})` for `n ≥ 1`, and no condition for `n = 0` (`Label.boundaryHull_subset_iff`),
  where `Λ₀ = 𝕋` cannot lie in a support on which a field `V₀` with large plaquettes is regular (see
  `Label.boundaryRegion`). -/
  boundaryHull_subset : ∀ Ω, T.ContainsBoundaryHull Ω
  /-- `ϑ_n ≤ (π/2) C₁₂ ε_n`. -/
  ϑ_le : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)

variable {t c f T t'} in
/-- Under the hypotheses with which the step carries a factor, the integrand of every new term is
Borel (`measurable_stepTermIntegrand`). -/
theorem StepFactorHyp.measurable (h : t.StepFactorHyp c T) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ) :=
  have ⟨_, hB, hN⟩ := h.boundaryChange
  t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN (h.boundaryHull_subset Ω)

/-- **The hypotheses of `lem:step-term` for a term** (Core, `lem:step-term`; the hypotheses of
`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm`): the integrand of the term is
carried by its history set and the support of `χ_n(Ω_n)` (`HasHistorySupport`: a term of a
density, `IsDensityTerm.hasHistorySupport`, or one with a further factor in its integrand, as the
terms of the numerator of [WL] `eq:carried-step`), its state off the Haar block reads the fields
of the components (`StateLocal`), its integrand is integrable and its reduced integrand `Φ` is
bounded and invariant on the fibres under the gauge transformations of the step; its data are
regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support `W(Ω_{n+1})` of every region whose weight does
not vanish (`StepDataRegular`), the numbers satisfy the hypotheses of `prop:boundary-change` with
`Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n`, and the threshold of the regions is at most `ϑ_n`.

For the terms of a density of an order `n ≥ 1`, `Φ` bounded is
`IsDensity.exists_norm_reducedIntegrand_le` and the regularity of the data is
`prop:history-regular`(i), on supports in `W⁺` (`DataRegular.stepDataRegular`,
`IsDensity.complexIntegral_term_eq_integral_regionChangeSum`). -/
structure StepTermHyp : Prop extends t.StepFactorHyp c T where
  /-- The integrand is carried by the history set and the support of `χ_n(Ω_n)` (`def:density`). -/
  hasHistorySupport : t.HasHistorySupport c
  /-- The state off the Haar block reads the fields of the components. -/
  stateLocal : f.StateLocal
  /-- The integrand of the term is integrable. -/
  integrable : Integrable t.integrand t.measure
  /-- `Φ` is invariant on almost every fibre under the gauge transformations of the step.
  Assumed; the Core proves it (the proof of `lem:step-term`; ledger #888). -/
  gaugeInvariant : f.IsStepGaugeInvariant c hk
  /-- The data are regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support `W(Ω_{n+1})` of the setting,
  for every region whose weight does not vanish.  Assumed; the Core proves it from
  `prop:history-regular`(i) (ledger #889; for a density of an order `n ≥ 1`,
  `IsDensityTerm.dataRegular` with `DataRegular.stepDataRegular`; at the order `0`,
  `stepDataRegular_of_ord_zero`). -/
  dataRegular : t.StepDataRegular c T
  /-- The threshold of the regions is at most `ϑ_n`. -/
  threshold_le : t' ≤ c.historyTests.ϑ n

namespace StepTermHyp

variable {t c f T t'} (h : t.StepTermHyp c f T t')
include h

/-- Under the hypotheses of `lem:step-term` every new term is `stepTerm`. -/
theorem newStepTerm_eq (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (Λ : Finset (C.r (n + 1) hk).Idx) :
    t.newStepTerm c f T hT Ω R t' Λ = t.stepTerm c f T hT Ω R t' Λ (h.measurable hT Ω R Λ) :=
  newStepTerm_eq_stepTerm _

/-- **`eq:step-term`: the step of a term of a density is the sum of its new terms** (Core,
`lem:step-term`, `eq:step-term`): under the hypotheses of the lemma, for every bounded Borel
function `F` of the gauge fields of `T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} ∫ F d T^{(n+1)}`,

the sum over `Label.StepTermIndex`, with the new terms `newStepTerm`: the triple sum of
`HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm` over all the unions `Λ_{n+1}`,
in which the terms of those which are not regions of the cascade vanish
(`complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions`). -/
theorem complexIntegral_eq_sum {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F)
    (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∑ q : t.label.StepTermIndex hk,
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).complexIntegral
          (fun V ↦ (F V : ℂ)) := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  rw [h.hasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm h.stateLocal h.integrable
    h.bounded h.gaugeInvariant T hT h.dataRegular hB hN h.boundaryHull_subset h.ϑ_le
    h.threshold_le hF hFb, Label.sum_stepTermIndex_eq_sum_univ t.label hk
      (g := fun Ω R Λ ↦ (t.newStepTerm c f T hT Ω R t' Λ).complexIntegral (fun V ↦ (F V : ℂ)))
      fun _ _ _ _ hΛ ↦ complexIntegral_newStepTerm_eq_zero_of_notMem_cascadeRegions hΛ _]
  simp_rw [h.newStepTerm_eq hT]

variable (hpos : t.IsPositive)
include hpos

/-- **The new terms have finite masses** under the hypotheses of `lem:step-term`, for a positive
term: they are positive (`isPositive_newStepTerm`) and their integrands are integrable
(`integrable_stepTermIntegrand`). -/
theorem mass_newStepTerm_ne_top (q : t.label.StepTermIndex hk) :
    (t.newStepTerm c f T hT q.region q.R t' q.newΛ).mass ≠ ∞ := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  have hp := isPositive_newStepTerm (c := c) (f := f) (T := T) (hT := hT) (Ω := q.region)
    (R := q.R) (t' := t') (Λ := q.newΛ) hpos
  rw [h.newStepTerm_eq hT] at hp ⊢
  exact hp.integrable_iff.1 (integrable_stepTermIntegrand h.integrable h.bounded T hT hB hN
    (h.boundaryHull_subset q.region) h.ϑ_le h.threshold_le q.R_subset q.newΛ)

/-- **`eq:step-term`, measure form: the image of a positive term under the average is the sum of
the measures of its new terms** (Core, `lem:step-term`): `M_*(𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}]) =
Σ_{(Ω_{n+1}, 𝖱, Λ_{n+1})} T^{(n+1)}`.  Both sides are finite measures that agree on the integrals
of the indicators of Borel sets (`complexIntegral_eq_sum`). -/
theorem map_toMeasure_eq_sum :
    t.toMeasure.map (stepAverage C.toScales c.hr n hk) =
      ∑ q : t.label.StepTermIndex hk,
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).toMeasure := by
  ext s hs
  have hπ := measurable_stepAverage C.toScales c.hr n hk
  rw [Measure.map_apply hπ hs, FunLike.coe_sum, Finset.sum_apply]
  have key := h.complexIntegral_eq_sum hT (measurable_one.indicator hs)
    ⟨1, fun V ↦ by by_cases hV : V ∈ s <;> simp [hV]⟩
  have hl : (fun V ↦ ((s.indicator 1 (stepAverage C.toScales c.hr n hk V) : ℝ) : ℂ)) =
      fun V ↦ (((stepAverage C.toScales c.hr n hk ⁻¹' s).indicator 1 V : ℝ) : ℂ) := by
    funext V
    by_cases hV : stepAverage C.toScales c.hr n hk V ∈ s <;> simp [hV]
  rw [hl, hpos.complexIntegral_indicator_one (hπ hs)] at key
  simp_rw [(isPositive_newStepTerm hpos).complexIntegral_indicator_one hs] at key
  rw [← Complex.ofReal_sum, Complex.ofReal_inj] at key
  simp only [Measure.real] at key
  rw [← ENNReal.toReal_sum] at key
  · refine (ENNReal.toReal_eq_toReal_iff' ?_ ?_).1 key
    · exact ne_top_of_le_ne_top (by
        rw [ExpansionTerm.toMeasure_apply_univ]; exact hpos.integrable_iff.1 h.integrable)
        (measure_mono (Set.subset_univ _))
    · exact ENNReal.sum_ne_top.2 fun q _ ↦ ne_top_of_le_ne_top
        (by rw [ExpansionTerm.toMeasure_apply_univ]; exact h.mass_newStepTerm_ne_top hT hpos q)
        (measure_mono (Set.subset_univ _))
  · exact fun q _ ↦ ne_top_of_le_ne_top
      (by rw [ExpansionTerm.toMeasure_apply_univ]; exact h.mass_newStepTerm_ne_top hT hpos q)
      (measure_mono (Set.subset_univ _))

end StepTermHyp

end CoreTerm

/-! ### The step on a density -/

namespace Density

open CoreTerm

variable [NeZero N] {n : ℕ} (ϱ : Density C G n) (c : DensityConstants C G) (hk : n < C.k)

/-- **The setting of `thm:minimiser` for constants of densities** (`HistoryTests.MinimiserSetting`):
if the theorem holds at the numbers of the constants, only `M_c ≤ M₂` (Core `def:parameters`) is to
be asked, since `M_c ≥ L (R₂ + 1) M₁` is a condition of the constants. -/
theorem _root_.CoreLean.WilsonLoop.DensityConstants.minimiserSetting
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (h : c.eMc ≤ C.eM₂) :
    c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc where
  isMinimalOrbit := hK
  L_eq := rfl
  eMc_le_mT := c.heMc
  cubeTest_eq := c.cubeTest_eq_cubeTestParams
  R₂_mul_M₁_le := c.R₂_mul_M₁_le
  eMc_le_eM₂ := h

/-- **The data of the step on a density** (Core, `thm:step-density`, `lem:step-term`).  The
numbers of `thm:minimiser`, the log radius and `M_c` are those of the density constants `c`.
The data are: the numbers `O` of `lem:old-tests`; the factor `K_m ≥ 1` of the second threshold
`ϑ_n / K_m` of `def:step-regions`(vi) (`StepData.threshold`); and for each term of `ϱ` a component
form of its measure and a setting of `thm:step-identity` for its label, with the reference
families at every data.  The Core's `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}` is formed from numbers
of `thm:unit-lattice` and `lem:mean-admissible` which are not formalised; only `K_m ≥ 1` is
asked.  The couplings, the supports and the number `ε̂` of the settings are pinned to the Core's
by `StepData.IsConstruction`. -/
structure StepData where
  /-- The numbers of `lem:old-tests`. -/
  O : OldTestsConstants
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m` of `def:step-regions`(vi). -/
  Km : ℝ≥0∞
  /-- `K_m ≥ 1`. -/
  one_le_Km : 1 ≤ Km
  /-- A component form of the measure of each term. -/
  componentForm : ∀ i, (ϱ.term i).ComponentForm
  /-- A setting of `thm:step-identity` for the label of each term, with the numbers of `c`. -/
  setting : ∀ i,
    c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc (ϱ.term i).label hk
  /-- The settings have the reference families at every data. -/
  hasReferenceFamilies : ∀ i, (setting i).HasReferenceFamilies

variable {ϱ c hk}

namespace StepData

variable (σ : ϱ.StepData c hk)

/-- **The second threshold `ϑ_n / K_m` of `def:step-regions`(vi)**, at which the regions
`Λ_{n+1}` of the new terms are formed. -/
def threshold : ℝ≥0∞ :=
  c.historyTests.ϑ n / σ.Km

/-- The second threshold is at most `ϑ_n`, as `K_m ≥ 1`. -/
theorem threshold_le : σ.threshold ≤ c.historyTests.ϑ n :=
  ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le σ.one_le_Km)

end StepData

/-- **The step on a density, `T ϱ_n`** (Core, `thm:step-density`: "Let `T ϱ_n` be the image of
`ϱ_n` under the average `V_n ↦ M(V_n)`"; `lem:step-term`, `eq:step-term`; [WL] `thm:densities`):
the density of the order `n + 1` whose terms are the new terms `T^{(n+1)}` of
`(Ω_{n+1}, 𝖱, Λ_{n+1})` of the terms of `ϱ_n` (`CoreTerm.newStepTerm`) at the threshold
`ϑ_n / K_m`, indexed by the terms of `ϱ_n` and `Label.StepTermIndex`, with the couplings of `ϱ_n`.
Under `StepData.Hyp` its measure is the image of that of `ϱ_n` under the average
(`StepData.Hyp.toMeasure_step`, `IsDensity.toMeasure_step`). -/
def step (σ : ϱ.StepData c hk) : Density C G (n + 1) where
  Index := Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk
  term p := (ϱ.term p.1).newStepTerm c (σ.componentForm p.1) (σ.setting p.1)
    (σ.hasReferenceFamilies p.1) p.2.region p.2.R σ.threshold p.2.newΛ
  couplings := ϱ.couplings

variable (σ : ϱ.StepData c hk)

@[simp]
theorem index_step : (ϱ.step σ).Index = Σ i : ϱ.Index, (ϱ.term i).label.StepTermIndex hk :=
  rfl

/-- The terms of `T ϱ_n` are the new terms of the terms of `ϱ_n`. -/
@[simp]
theorem term_step (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    (ϱ.step σ).term ⟨i, q⟩ =
      (ϱ.term i).newStepTerm c (σ.componentForm i) (σ.setting i)
        (σ.hasReferenceFamilies i) q.region q.R σ.threshold q.newΛ :=
  rfl

/-- `T ϱ_n` has the couplings of `ϱ_n`. -/
@[simp]
theorem couplings_step : (ϱ.step σ).couplings = ϱ.couplings :=
  rfl

/-- **The labels of `T ϱ_n` are those of `ϱ_n` extended by the step** (Core,
`thm:step-density`(i)): the label of the term `(t, Ω_{n+1}, 𝖱, Λ_{n+1})` is the label of `t`
extended by the step of the choice of the index (`Label.StepTermIndex.choice`). -/
theorem label_term_step (i : ϱ.Index) (q : (ϱ.term i).label.StepTermIndex hk) :
    ((ϱ.step σ).term ⟨i, q⟩).label =
      (ϱ.term i).label.step q.choice (σ.setting i).hLR :=
  rfl

/-- **The cut-off function `φ_{n+1}` of every term of `T ϱ_n` is one of its label** (Core,
`def:density`(i), `thm:step-density`): it is `Label.cutoff` of the new label, the function which
the factor `F_{n+1}` reads (`CoreTerm.historyFactor`). -/
theorem isCutoff_term_step (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).label.IsCutoff (n + 1) hk (((ϱ.step σ).term p).action.cutoff (n + 1)) :=
  CoreTerm.isCutoff_newStepTerm ..

/-- **`T ϱ_n` is positive** (Core, `thm:inductive`(i), "The positivity of the terms"), for a
positive density (`CoreTerm.isPositive_newStepTerm`). -/
theorem isPositive_step (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toDensityExpansion.IsPositive :=
  fun p ↦ CoreTerm.isPositive_newStepTerm (hpos p.1)

/-- **The step on a density is positive** (`isPositive_step`, `IsDensity.isPositive`). -/
theorem IsDensity.isPositive_step {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S) :
    (ϱ.step σ).toDensityExpansion.IsPositive :=
  Density.isPositive_step σ hϱ.isPositive

/-- **The hypotheses of `lem:step-term` for every term of `ϱ_n`** (`CoreTerm.StepTermHyp`), at
the threshold `ϑ_n / K_m`. -/
def StepData.Hyp : Prop :=
  ∀ i, (ϱ.term i).StepTermHyp c (σ.componentForm i) (σ.setting i) σ.threshold

variable {σ}

/-- **`T ϱ_n` is the image of `ϱ_n` under the average** (Core, `thm:step-density`: "Let `T ϱ_n`
be the image of `ϱ_n` under the average `V_n ↦ M(V_n)`", and `lem:step-term`, `eq:step-term`):
for a positive density under the hypotheses of `lem:step-term`, the measure of the density of
the new terms is `M_* ϱ_n` (`CoreTerm.StepTermHyp.map_toMeasure_eq_sum`, summed over the terms). -/
theorem StepData.Hyp.toMeasure_step (h : σ.Hyp) (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toMeasure = ϱ.toMeasure.map (stepAverage C.toScales c.hr n hk) := by
  ext s hs
  have hπ := measurable_stepAverage C.toScales c.hr n hk
  rw [Measure.map_apply hπ hs]
  simp only [toMeasure, DensityExpansion.toMeasure, TermExpansion.toMeasure_apply _ hs,
    TermExpansion.toMeasure_apply _ (hπ hs)]
  refine (tsum_sigma' (β := fun i ↦ (ϱ.term i).label.StepTermIndex hk)
    fun p ↦ ((ϱ.step σ).term p).toMeasure s).trans (tsum_congr fun i ↦ ?_)
  have hi := congrArg (· s) ((h i).map_toMeasure_eq_sum (σ.hasReferenceFamilies i) (hpos i))
  simp only [Measure.map_apply hπ hs, FunLike.coe_sum, Finset.sum_apply] at hi
  rw [tsum_fintype]
  exact hi.symm

/-- **`T ϱ_n` has the total mass of `ϱ_n`** (Core, `thm:step-density`: `T ϱ_n` is an image of
`ϱ_n`), under the hypotheses of `toMeasure_step`. -/
theorem StepData.Hyp.toMeasure_step_apply_univ (h : σ.Hyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) :
    (ϱ.step σ).toMeasure Set.univ = ϱ.toMeasure Set.univ := by
  rw [h.toMeasure_step hpos, Measure.map_apply (measurable_stepAverage C.toScales c.hr n hk)
    MeasurableSet.univ, Set.preimage_univ]

end Density

end WilsonLoop

end CoreLean
