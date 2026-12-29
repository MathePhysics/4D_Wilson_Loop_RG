module

public import CoreLean.CollarDomain
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.FirstStepRegular
public import CoreLean.WilsonLoop.Core.StepSupport

/-!
# The step data of the construction — `lem:step-term`, `prop:history-regular`

The step of `Core/DensityStep.lean` is defined for any choice of settings. The Core takes
the coupling `g_n` and the number `ε̂ = max {ε_n, δ̄_n}` for every term. At positive orders it
takes the support `W⁺` of the label. At order zero the support is `Ω₁^∼`, where the tests of
the step give regularity of `V₀` by `lem:old-tests`(i).

## Main definitions

* `Density.StepData.IsConstruction` specifies these choices and the component form of each term,
  which is given with the density (Core `def:density`(iv), [WL] `def:construction`).

## Main statements

* `Density.StepData.exists_isConstruction`: the step data of the construction exist under the
  Core's hypotheses on the numbers.
* `Density.StepData.IsConstruction.support_eq_empty`: at the order `0` the support of the region
  `Ω₁ = ∅` is empty, for all such step data.
* `Density.IsDensity.stepData_hyp`, `Density.IsDensity.toMeasure_step`: the hypotheses of
  `lem:step-term` and the image measure in `thm:step-density` for a density, with `Φ` bounded
  (`IsDensity.exists_norm_expExponent_le`) and the regularity of the data (`prop:history-regular`(i)
  at the orders `n ≥ 1`, `lem:old-tests`(i) at the order `0`) discharged; the gauge invariance of
  `Φ` on the fibres is assumed.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Density

open CoreTerm

variable [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

namespace StepData

variable (σ : ϱ.StepData c hk)

/-- **The step data of the Core's construction** (Core, `lem:step-term`; [WL] `def:construction`),
for the constants `δ̄_j` of `prop:history-regular`: the coupling of the setting of every term is
`g_n` of the couplings of `ϱ`, its supports `W(Ω_{n+1})` are the sets `Label.stepSupport` (at the
orders `n ≥ 1` the set `W⁺` of the label, the Core's "regular … on the support `W⁺`, which contains
`Ω^∼_{n+1}` and `Λ_n`"; at the order `0` the set `Ω₁^∼`, on which the tests of the step make the
field `V₀` regular, the third remark after `lem:old-tests`), and its number `ε̂` is
`max {ε_n, δ̄_n}`.  The measure of `T ϱ_n` does not depend on these choices (`Hyp.toMeasure_step`);
its split into terms does, and the statements about single terms (`thm:densities`(i), the
conditional words, `thm:stopping-identity`) are about the step with these data.  The component form
of the measure of each term is the given one, `form`: in Core `def:density`(iv) the form of a term
is part of the construction (`def:step-operation`, `def:r-operation`), not a choice.  The measure of
`T ϱ_n` does not depend on it.  Such data exist for all forms, under the Core's hypotheses on the
numbers (`StepData.exists_isConstruction`). -/
structure IsConstruction (δ : ℕ → ℝ) (form : ∀ i, (ϱ.term i).ComponentForm) : Prop where
  /-- The coupling of every setting is `g_n`. -/
  coupling_eq : ∀ i, (σ.setting i).g = ϱ.couplings.coupling n
  /-- The supports of every setting are those of the step: `Ω₁^∼` at the order `0`, and `W⁺` of the
  label at the orders `n ≥ 1`. -/
  support_eq : ∀ i Ω, ((σ.setting i).W Ω).sites = (ϱ.term i).label.stepSupport Ω
  /-- The number `ε̂` of every setting is `max {ε_n, δ̄_n}`. -/
  ε_eq : ∀ i, (σ.setting i).ε = max (c.ε n).toReal (δ n)
  /-- The component form of every term is the given one (Core `def:density`(iv)). -/
  componentForm_eq : ∀ i, σ.componentForm i = form i

/-- **The state off the Haar block reads the fields of the components** in the component forms of
the step data of the construction (Core `def:density`(iv), `lem:step-term`, whose exponent is formed
"the fluctuation fields of the label being fixed"), if it does in the given forms. -/
theorem IsConstruction.stateLocal {σ : ϱ.StepData c hk} {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (h : ∀ i, (form i).StateLocal) (i : ϱ.Index) : (σ.componentForm i).StateLocal :=
  hσ.componentForm_eq i ▸ h i

/-- **The supports of the construction contain the boundary hull** required by
`prop:boundary-change` at every order. -/
theorem IsConstruction.containsBoundaryHull {σ : ϱ.StepData c hk} {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (i : ϱ.Index) (Ω : (ϱ.term i).label.newRegions hk) :
    (σ.setting i).ContainsBoundaryHull Ω := by
  rw [(σ.setting i).containsBoundaryHull_iff, hσ.support_eq]
  exact (ϱ.term i).label.boundaryHull_subset_stepSupport Ω

/-- **At the order `0` the support of the region `Ω₁ = ∅` is empty**
(`Label.stepSupport_zero_eq_empty`), for all step data of the construction: the step reads nothing
of the field `V₀` at the region of the fields none of whose tests need pass. -/
theorem IsConstruction.support_eq_empty {ϱ : Density C G 0} {hk : 0 < C.k} {σ : ϱ.StepData c hk}
    {δ : ℕ → ℝ} {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (i : ϱ.Index) {Ω : (ϱ.term i).label.newRegions hk}
    (hΩ : (Ω : Finset (C.r (0 + 1) hk).Idx) = ∅) : ((σ.setting i).W Ω).sites = ∅ :=
  (hσ.support_eq i Ω).trans (Label.stepSupport_zero_eq_empty _ hΩ)

end StepData

variable (ϱ c hk) in
/-- **The step data of the construction exist** under the Core's hypotheses on the numbers
(`thm:step-identity`, `lem:old-tests`, `lem:step-term`, with the coupling `g_n` and
`ε̂ = max {ε_n, δ̄_n}`): the setting of `thm:minimiser` and the numbers `O` of `lem:old-tests`,
the hypotheses of `thm:step-identity` at `g_n`, `ε̂ ≤ c₈`, `C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`, the
mean transports, and the reference families of `thm:fluctuation-coordinates` on the supports (which
hold for `ε'` small, `HistoryTests.StepIdentitySetting.exists_forall_hasReferenceFamilies`), for any
component forms of the terms.  The supports are `Label.stepSupport`
(`Label.exists_support_stepSeq_eq_stepSupport`); `ε_n ≤ ε̂` and
`Ω^∼_{n+1} ⊆ W(Ω_{n+1})` (`Label.unionSites_enlarge_subset_stepSupport`) are proved.  So
`StepData.IsConstruction` is not vacuous; for the run of the construction the hypotheses are the
numbers of the step (`RunData.IsStepNumbers.exists_isConstruction`), at the order `0` with the
empty region included (`RunData.IsStepNumbers.exists_isConstruction_initial`). -/
theorem StepData.exists_isConstruction
    (form : ∀ i, (ϱ.term i).ComponentForm)
    (O : OldTestsConstants) {Km : ℝ≥0∞} (hKm : 1 ≤ Km) (δ : ℕ → ℝ)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hO : c.minimiser.IsOldTestsConstants c.hr c.hG c.eMc O) {a₈ : ℝ}
    (hyp : c.historyTests.StepIdentityHyp O n (ϱ.couplings.coupling n) a₈)
    (hc₈ : max (c.ε n).toReal (δ n) ≤ O.c₈)
    (htail : ENNReal.ofReal (O.tailBound C (n + 1) * max (c.ε n).toReal (δ n)) ≤
      c.historyTests.ϑ n)
    (hmean : c.historyTests.UsesMeanTransports)
    (hRef : ∀ i (V : Data G C.toScales) (F : GField G (C.cellNum n))
      (Ω : (ϱ.term i).label.newRegions hk) (Vout : (ϱ.term i).label.stepOutBonds Ω → G.carrier),
      c.historyTests.IsStepReferenceFamily (ϱ.term i).label hyp.numbers.lt_eight_mul_L_mul_R Ω
        ((ϱ.term i).label.stepSupport Ω) V (max (c.ε n).toReal (δ n))
        (GField.glue ((ϱ.term i).label.stepOutBonds Ω) Vout F)) :
    ∃ σ : ϱ.StepData c hk, σ.O = O ∧ σ.Km = Km ∧ σ.IsConstruction δ form := by
  classical
  choose W hW using fun i (Ω : (ϱ.term i).label.newRegions hk) ↦
    (ϱ.term i).label.exists_support_stepSeq_eq_stepSupport c hyp.numbers.lt_eight_mul_L_mul_R Ω
  have hεn : c.ε n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_mul_of_one_le_left zero_le one_le_two).trans hyp.numbers.two_mul_ε_le)
  let T : ∀ i, c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc
      (ϱ.term i).label hk := fun i ↦
    { minimiserSetting := hS
      isOldTestsConstants := hO
      g := ϱ.couplings.coupling n
      a₈ := a₈
      hyp := hyp
      W := W i
      ΩD := fun Ω ↦ ((ϱ.term i).label.stepSeq hyp.numbers.lt_eight_mul_L_mul_R
          Ω).toSeqDom.collarDomain
      V := fun _ _ _ ↦ 1
      F := fun _ _ ↦ 1
      ε := max (c.ε n).toReal (δ n)
      oldTestsParams := fun σ ↦
        { enlarge_subset := by
            rw [DomainSeq.Support.congr_sites, hW]
            exact (ϱ.term i).label.unionSites_enlarge_subset_stepSupport σ.region
          ε_le := by
            rw [DensityConstants.historyTests_ε]
            exact (ENNReal.ofReal_toReal hεn).symm.le.trans
              (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          le_c₈ := hc₈
          tailBound_mul_le := htail
          usesMeanTransports := hmean }
      isStepReferenceFamily := fun Ω Vout ↦ by rw [hW]; exact hRef i _ _ Ω Vout }
  refine ⟨
    { O := O
      Km := Km
      one_le_Km := hKm
      componentForm := form
      setting := T
      hasReferenceFamilies := fun i V F Ω Vout ↦ ?_ },
    rfl, rfl, ⟨fun _ ↦ rfl, fun i Ω ↦ hW i Ω, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  change c.historyTests.IsStepReferenceFamily _ _ Ω (W i Ω).sites V _ _
  rw [hW]
  exact hRef i V F Ω Vout

variable {σ : ϱ.StepData c hk}

/-! ### The step on a density of the Core -/

variable {δ : ℕ → ℝ} {form : ∀ i, (ϱ.term i).ComponentForm}

/-- **`δ̄_n ≤ ε' = 2 L² (1 + κ_s) ε̂`** for the step data of the construction, whose settings have
`ε̂ = max {ε_n, δ̄_n}` (the Core, the proof of `lem:step-term`: "regular with the constant
`δ̄_n ≤ 2 L² (1 + κ_s) ε̂`"), from `κ_s > 0` and `L ≥ 1`. -/
theorem StepData.IsConstruction.δ_le_newDataConstant (hσ : σ.IsConstruction δ form)
    (i : ϱ.Index) :
    δ n ≤ c.historyTests.newDataConstant (σ.setting i).ε := by
  rw [hσ.ε_eq i]
  have hκ : 0 < c.historyTests.κs := (σ.setting i).hyp.numbers.κs_pos
  have h0 : 0 ≤ max (c.ε n).toReal (δ n) := le_max_of_le_left ENNReal.toReal_nonneg
  exact (le_max_right _ _).trans (c.historyTests.self_le_newDataConstant hκ.le h0)

/-- **The hypotheses of `lem:step-term` for the step data of the construction whose data are regular
where the step reads them** (Core, `lem:step-term` and its proof), from:
* the clauses with which the step carries a bounded factor (`CoreTerm.StepFactorHyp`: `Φ` bounded,
  the hypotheses of `prop:boundary-change`, `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, `ϑ_n ≤ (π/2) C₁₂ ε_n`);
* for each term: the integrand is carried by the history set and the support of `χ_n(Ω_n)`, is
  integrable, `Φ` is invariant on the fibres under the gauge transformations of the step (ledger
  #888), and its data are regular on the support of every region whose weight does not vanish
  (`CoreTerm.StepDataRegular`).
The state off the Haar block reads the fields of the components in the given forms
(`IsConstruction.stateLocal`). -/
theorem StepData.IsConstruction.hyp_of_stepDataRegular (hσ : σ.IsConstruction δ form)
    (hl : ∀ i, (form i).StateLocal)
    (hf : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hs : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk)
    (hreg : ∀ i, (ϱ.term i).StepDataRegular c (σ.setting i)) : σ.Hyp := fun i ↦
  { hf i with
    hasHistorySupport := hs i
    stateLocal := hσ.stateLocal hl i
    integrable := hint i
    gaugeInvariant := hΦu i
    dataRegular := hreg i
    threshold_le := σ.threshold_le }

/-- **At the order `0` the data are regular where the step reads them** (Core, `lem:old-tests`(i)),
for the step data of the construction, whose supports are `Ω₁^∼` (`Label.stepSupport_zero`), and any
field `V₀` (`CoreTerm.stepDataRegular_of_ord_zero`). -/
theorem StepData.IsConstruction.stepDataRegular_of_ord_zero {ϱ : Density C G 0} {hk : 0 < C.k}
    {σ : ϱ.StepData c hk} {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (hl : ∀ i, (form i).StateLocal) (i : ϱ.Index) :
    (ϱ.term i).StepDataRegular c (σ.setting i) :=
  CoreTerm.stepDataRegular_of_ord_zero (hσ.stateLocal hl i) fun Ω ↦
    ((hσ.support_eq i Ω).trans ((ϱ.term i).label.stepSupport_zero Ω)).subset

/-- **The hypotheses of `lem:step-term` for the step data of the construction** (Core,
`lem:step-term` and its proof), at every order `n`: `hyp_of_stepDataRegular`, with the regularity of
the data
* at the orders `n ≥ 1` from `prop:history-regular`(i) with constants `δ̄_j ≤ δ̄_n` for `j ≤ n`, for
  terms whose data at the history set have a history (`def:density`(iv)): the data are regular on
  `W⁺`, which contains the supports (`CoreTerm.dataRegular_of_hasHistory`,
  `IsConstruction.δ_le_newDataConstant`);
* at the order `0` from `lem:old-tests`(i): the supports are `Ω₁^∼`, on which the data `V₀` are
  regular where the tests of the step pass (`stepDataRegular_of_ord_zero`).  The last three
  hypotheses are not used there. -/
theorem StepData.IsConstruction.hyp (hσ : σ.IsConstruction δ form)
    (hl : ∀ i, (form i).StateLocal)
    (hf : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hs : ∀ i, (ϱ.term i).HasHistorySupport c)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk)
    (hhist : ∀ i, (ϱ.term i).HasHistories c)
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n) :
    σ.Hyp := by
  refine hσ.hyp_of_stepDataRegular hl hf hs hint hΦu fun i ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hσ.stepDataRegular_of_ord_zero hl i
  · exact ((CoreTerm.dataRegular_of_hasHistory (hσ.stateLocal hl i) (hhist i) hH hn hδ).mono
      (hσ.δ_le_newDataConstant i)).stepDataRegular fun Ω ↦
        (hσ.support_eq i Ω).subset.trans ((ϱ.term i).label.stepSupport_subset_supportPlus Ω)

/-- **The hypotheses of `lem:step-term` hold for a density**, of every order `n` (Core,
`lem:step-term` and its proof), for the step data of the construction
(`StepData.IsConstruction.hyp`), given:
* `prop:history-regular`(i) with constants `δ̄_j ≤ δ̄_n` for `j ≤ n`, used at the orders `n ≥ 1`;
* the hypotheses of `prop:boundary-change` on the numbers and `ϑ_n ≤ (π/2) C₁₂ ε_n`
  (`Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})` holds for every label, `Label.boundaryHull_subset_stepSupport`);
* for each term: the integrand is integrable, and `Φ` is invariant on the fibres under the gauge
  transformations of the step.  The last is assumed (ledger #888); the Core proves it;
* the state of the terms is local in the given forms, which the Core takes tacitly (ledger #877).
`Φ` bounded is `IsDensity.exists_norm_expExponent_le`, and the data have a
history by `IsDensityTerm.hasHistories`. -/
theorem IsDensity.stepData_hyp {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S)
    (hσ : σ.IsConstruction δ form) (hl : ∀ i, (form i).StateLocal)
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk) :
    σ.Hyp :=
  hσ.hyp hl (fun i ↦ ⟨hϱ.exists_norm_reducedIntegrand_le i, ⟨B, hB, by rwa [hσ.ε_eq i]⟩,
      hσ.containsBoundaryHull i, hϑ⟩)
    (fun i ↦ (hϱ.term i).hasHistorySupport) hint hΦu (fun i ↦ (hϱ.term i).hasHistories) hH hδ

/-- **`T ϱ_n` is the image of `ϱ_n` under the average, for a density of the Core** (Core,
`thm:step-density`, `lem:step-term`, `eq:step-term`), for the step data of the construction,
under the hypotheses of `IsDensity.stepData_hyp`; the gauge invariance of `Φ` on the fibres is
assumed (ledger #888). -/
theorem IsDensity.toMeasure_step {S : DensitySpaces N C} (hϱ : ϱ.IsDensity c S)
    (hσ : σ.IsConstruction δ form) (hl : ∀ i, (form i).StateLocal)
    (hH : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure)
    (hΦu : ∀ i, (σ.componentForm i).IsStepGaugeInvariant c hk) :
    (ϱ.step σ).toMeasure = ϱ.toMeasure.map (stepAverage C.toScales c.hr n hk) :=
  (hϱ.stepData_hyp hσ hl hH hδ hB hN hϑ hint hΦu).toMeasure_step hϱ.isPositive

end Density

end WilsonLoop

end CoreLean
