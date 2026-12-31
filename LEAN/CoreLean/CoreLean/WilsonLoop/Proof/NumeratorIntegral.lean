module

public import CoreLean.WilsonLoop.Core.DensityIntegrable
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.ROperationTestBound
public import CoreLean.WilsonLoop.Core.StageGaugeActionOfLabel
public import CoreLean.WilsonLoop.Core.StepRunInvariance
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun
public import CoreLean.WilsonLoop.Proof.OperationData
public import CoreLean.WilsonLoop.Proof.RunGaugeAction
public import CoreLean.WilsonLoop.Proof.RunLabels
public import CoreLean.WilsonLoop.Proof.TermHistories

/-!
# The integral of the numerator along a flow — [WL] `eq:numerator-integral`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:two-integrals`): "Each
operation of the construction preserves the integral of a density: the block averaging `T` does
… and the `𝐑`-operation does, for complex measures as well, by Core, `lem:r-integrals` … for the
numerator we shall construct densities `N_k` with `Z_K(𝒞) = ∫ N_k(V_k) dV_k`, `N₀ = W_𝒞 ϱ₀`"
(`eq:numerator-integral`); and after `prop:step-identity`: "Since the averaging preserves integrals,
the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`".

This file proves `eq:numerator-integral` for the numerator `N_n` of a history of a tube
(`ParameterConstants.TubeSetting.numeratorDensity`) which is a flow up to the order `n`, by
induction on `n`: one step is `N_{n+1} = 𝐑 T N_n` (`complexIntegral_numeratorDensity_succ`, the
factor `F_{n+1}` being one along a flow), the operation `𝐑` preserves the integral
(`Density.complexIntegral_rCoreMeanOn`) and so does the step (`eq:step-term` for the density
with the factor: `Density.StepData.Hyp.complexIntegral_step`).  The carried loop stays bounded by
the bound of `W_𝒞` along the run (`RunData.norm_carriedFactor_le`: the factor which a step carries
is an expectation of the factor, `Density.norm_stepFactor_le`), at every order, the order `0`
included (`stepData_factorHyp_historyDensity`).

## Main definitions

* `ParameterConstants.TubeSetting.HasRIntegralsSteps`: the terms of the fresh densities of the run
  satisfy the hypotheses of `lem:r-integrals` in the components on which the operation acts (a named
  hypothesis, ledger #675).

## Main statements

* `RunData.finite_index_run`: the densities of a run from a density with finitely many terms have
  finitely many terms.
* `RunData.isBigO_integrand_run`, `ParameterConstants.TubeSetting.isBigO_integrand_historyDensity`:
  the integrands of the terms of a run are dominated by their test functions.
* `RunData.integrable_integrand_run`: they are integrable.
* `ParameterConstants.TubeSetting.exists_norm_reducedIntegrand_historyDensity_le`,
  `integrable_historyDensity`, `isStepGaugeInvariant_componentForm_historyDensity`: the clauses of
  `lem:step-term` for the terms of the run (the first two proved, from the domination; the last from
  the next statement).
* `ParameterConstants.TubeSetting.exists_isRunInvariant_historyForm`: the terms of the run, and
  their products with the carried loop, are invariant under the gauge transformations of their
  labels at almost every field.
* `ParameterConstants.TubeSetting.stepData_factorHyp_historyDensity`,
  `ParameterConstants.TubeSetting.norm_carriedLoop_le`: the step data of the run carry bounded
  factors at every order, and the carried loop is bounded by the bound of `W_𝒞`.
* `ParameterConstants.TubeSetting.hasHistorySupport_historyDensity`,
  `ParameterConstants.TubeSetting.hasHistories_historyDensity`: the terms of the run are
  carried by their history sets, and their data have a history on them (`def:density`(iv)).
* `ParameterConstants.TubeSetting.stepData_hyp_historyDensity`: the hypotheses of `lem:step-term`
  for the step data of the run, from the clauses, the history sets and
  `prop:history-regular`(i) (`HasRegularHistories`).
* `ParameterConstants.TubeSetting.isStepGaugeInvariant_carriedLoop`,
  `isRIntegralsSetting_fresh_numeratorDensity`: the hypotheses of `prop:step-identity` and of
  `lem:r-integrals` (from those of the terms of `F_{n+1} T ϱ^h_n`) along the run, from the
  invariance of the terms.
* `ParameterConstants.TubeSetting.isStagesGaugeInvariant_fresh_numeratorDensity`: the terms of
  `F_{n+1} T N_n` are invariant under the groups of the stages of the operation.
* `RunData.IsStepNumbers.stepData_hyp_initial`: the hypotheses of `lem:step-term` for the step data
  of `ϱ₀`, for every field `V₀`.
* `ParameterConstants.TubeSetting.complexIntegral_step_numeratorDensity_zero`,
  `complexIntegral_step_numeratorDensity`: `∫ F d(T N_n) = ∫ F ∘ M dN_n`, at the order `0` and at
  every order.
* `ParameterConstants.TubeSetting.complexIntegral_numeratorDensity_succ_of_isFlow`:
  `∫ N_{n+1} = ∫ N_n` at a step of a flow, given the step and the hypotheses of
  `lem:r-integrals`.
* `ParameterConstants.TubeSetting.complexIntegral_numeratorDensity`: **[WL]
  `eq:numerator-integral`**, `∫ N_n = ∫ W_𝒞 ϱ₀` along a flow.

## Implementation notes

* **The gauge group is connected.**  `lem:r-integrals`
  (`Density.complexIntegral_rCoreMeanOn`) asks `[ConnectedSpace G.carrier]`, as the
  main theorem does; [WL] takes `G` compact and connected.
* **The invariance along the run.** [WL] and the Core prove the gauge invariance of the terms of the
  construction and of their products with the carried loop (Core `lem:step-term`, `thm:inductive`;
  [WL] `prop:step-identity`, from the form of the dressed loop, `thm:inductive-step`), and that of
  the terms of `T N_n` under the groups of the stages of the operation (Core
  `lem:stage-invariance`(ii)). Here both come from one open statement, that the step `T` keeps the
  invariance of a term (`Density.exists_isRunInvariant_stepComponentForm`, `sorry`). It belongs to
  the section "The Step on a Term" of the Core, which is formalised upstream.
* **Two hypotheses on the run.** The first follows from the definition of a run of [WL].
  The second depends on data still free with the present definitions.
  - the regularity of the data of the terms comes from `prop:history-regular`, with the numbers of
    the run (`HasRegularHistories`, ledger #889), a field of `RunFamily.IsWLRun`;
  - the hypotheses of `lem:r-integrals` for the terms of `F_{n+1} T ϱ^h_n` (`HasRIntegralsSteps`,
    ledger #675): they depend on the smallness `s` of the box measures and on the data of the
    operation, which the run data leave free.
* **The order `0`.**  The data of the term of `ϱ₀` are the field `V₀`, which need not be regular,
  and `prop:history-regular` is stated for the orders `m ≥ 1` (ledger #891).  `StepTermHyp` asks the
  regularity on the support `Ω₁^∼` of a region whose weight does not vanish
  (`StepTermHyp.dataRegular`), where `lem:old-tests`(i) gives it
  (`CoreTerm.stepDataRegular_of_ord_zero`).  So at the order `0` the hypotheses of `lem:step-term`
  hold for every field `V₀` (`RunData.IsStepNumbers.stepData_hyp_initial`), and the step is treated
  on its own (`complexIntegral_step_numeratorDensity_zero`), without the hypotheses on the terms of
  the run.  The bound of the carried factor uses only `Density.StepData.FactorHyp`, at every order.

## References

* [WL] `sec:two-integrals`, `eq:two-integrals`, `eq:numerator-integral`, `prop:step-identity`,
  `eq:carried-step`, `def:construction`, `thm:densities`.
* Core `lem:step-term`, `eq:step-term`, `lem:r-integrals`, `thm:inductive`.
-/

@[expose] public section

open Asymptotics MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### Along a run -/

namespace RunData

variable (𝔇 : RunData C G) {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- One step of the construction keeps finitely many terms
(`Density.instFiniteIndexRCoreMeanOn`). -/
instance instFiniteIndexNext {n : ℕ} {ϱ : Density C G n} [Finite ϱ.Index]
    (f : ∀ i, (ϱ.term i).ComponentForm) (hk : n < C.k) (𝔥 : ϱ.TermMarks hk.le) (a : ℝ) :
    Finite (𝔇.next f hk 𝔥 a).Index :=
  Density.instFiniteIndexRCoreMeanOn (𝔇.nextData f hk 𝔥 a) _ _ _ _ _ _

/-- **The densities of a run from a density with finitely many terms have finitely many terms**
(`instFiniteIndexNext` at every step). -/
theorem finite_index_run [Finite ϱ₀.Index] :
    ∀ (n : ℕ) (h : n ≤ C.k), Finite (𝔇.run f₀ a n h).Index
  | 0, _ => ‹_›
  | n + 1, h =>
    have := finite_index_run n (Nat.le_of_succ_le h)
    𝔇.instFiniteIndexNext (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h _ (a n)

variable {𝔇} in
/-- **The terms of `𝐑 F T ϱ` are dominated by their test functions** (Core, `lem:box-tests`,
`def:density`(iv), at the next order) when the step carries bounded factors, the data of the terms
of `ϱ` are averages off the domains, and the densities of the boxes are bounded
(`prop:box-denominator`): the terms of `F T ϱ` are dominated by the tests of a fresh density
(`Density.hasFreshTests_term_stepOpt`), and the operation turns this into the domination by the
new test functions (`Density.isBigO_integrand_term_rCoreMeanOn`). -/
theorem isBigO_integrand_term_next {n : ℕ} {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight)
    (hd : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (hbox : 𝔇.HasBoxDensityBounds ϱ.couplings.coupling (n + 1)) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).integrand =O[⊤] ((𝔇.next f hk 𝔥 a).term p).testFunction 𝔇.c :=
  Density.isBigO_integrand_term_rCoreMeanOn
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
    (𝔇.hasFreshTests_fresh hσ hw a) rfl (𝔇.hasStageField_fresh hd a _ _)
    (Density.hasBoundedWeight_stepOptComponentForm a _) p
    (hbox _ _ _ fun X hX ↦ p.2.2.treatsSmallOld X (p.2.2.choice.first_subset hX))

variable {f₀} in
/-- **The integrands of the terms of a run are dominated by their test functions** (Core, the
proof of `lem:step-term`, "It is bounded", at every order), if those of `ϱ₀` are, its data are
averages off the domains, the numbers of the steps below `n` satisfy the Core's hypotheses
(`IsStepNumbers`), and the densities of the boxes of the operations up to the order `n` are bounded
(`HasBoxDensityBounds`): at each order the step carries a bounded factor
(`IsStepNumbers.factorHyp`, `Φ` being bounded by the domination,
`CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO`), and `𝐑 F T` keeps the domination
(`isBigO_integrand_term_next`). -/
theorem isBigO_integrand_run
    (h₀ : ∀ i, (ϱ₀.term i).integrand =O[⊤] (ϱ₀.term i).testFunction 𝔇.c)
    (hw₀ : ∀ i, (f₀ i).HasBoundedWeight)
    (hd : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr) {g : ℕ → ℝ} :
    ∀ (n : ℕ) (h : n ≤ C.k), (∀ j < n, 𝔇.IsStepNumbers g j) →
      (∀ j < n, 𝔇.HasBoxDensityBounds ϱ₀.couplings.coupling (j + 1)) →
      ∀ i, ((𝔇.run f₀ a n h).term i).integrand =O[⊤] ((𝔇.run f₀ a n h).term i).testFunction 𝔇.c
  | 0, _, _, _ => h₀
  | n + 1, _, hnum, hbox => fun p ↦
    isBigO_integrand_term_next
      (fun _ hσ ↦ (hnum n n.lt_succ_self).factorHyp hσ fun i ↦
        CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
          (isBigO_integrand_run h₀ hw₀ hd n _ (fun j hj ↦ hnum j (hj.trans n.lt_succ_self))
            (fun j hj ↦ hbox j (hj.trans n.lt_succ_self)) i))
      (𝔇.hasBoundedWeight_runForm f₀ a hw₀ n _)
      (𝔇.hasAveragedData_run f₀ a hd n _)
      (by rw [couplings_run]; exact hbox n n.lt_succ_self) _ p

variable {𝔇} in
/-- **The terms of `F T ϱ` are terms of a fresh density** (`Density.IsIntegratedOutSetting`; Core,
`lem:box-tests`, `lem:stage-coordinates`(iii), `def:box-weight`), for run data with the Core's
numbers of the operation, in the setting of `thm:minimiser`: they carry the tests of a fresh density
(`hasFreshTests_fresh`) and form their block field from the data (`hasStageField_fresh`) if the step
carries bounded factors and the data of `ϱ` are averages off the domains, the weights of the boxes
are Borel (`HasCoreNumbers.isBoxWeightMeasurable`), and they are integrable if the terms of `ϱ` are
(`Density.integrable_integrand_mulFactor_stepOpt`). -/
theorem isIntegratedOutSetting_fresh {n : ℕ} {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k}
    (hN : 𝔇.HasCoreNumbers)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc)
    (hσ : ∀ σ ∈ 𝔇.stepData f hk, σ.FactorHyp) (hw : ∀ i, (f i).HasBoundedWeight)
    (hd : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (hint : ∀ i, Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (S : (𝔇.fresh f hk a).ComponentSets) :
    (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) S
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c := fun i _ ↦
  { toHistoryTests_eq := rfl
    hasStageField := 𝔇.hasStageField_fresh hd a _ _ i
    freshTest_ne_zero := (𝔇.hasFreshTests_fresh hσ hw a i).freshTest_ne_zero
    isBoxWeightMeasurable := fun _ _ hX ↦ hN.isBoxWeightMeasurable hS hX _ _
    integrable := Density.integrable_integrand_mulFactor_stepOpt hσ hint a i }

variable {f₀} in
/-- **The integrands of the terms of a run are integrable** (Core `def:density`(iv),
`thm:inductive`(i): the terms of a density are finite measures), if those of `ϱ₀` are and are
dominated by their test functions, its data are averages off the domains, the numbers of the steps
below `n` satisfy the Core's hypotheses (`IsStepNumbers`), the densities of the boxes are bounded
(`HasBoxDensityBounds`) and the run data have the Core's numbers of the operation
(`HasCoreNumbers`): at each order the step carries a bounded factor (`IsStepNumbers.factorHyp`, by
the domination `isBigO_integrand_run`), so that the terms of `F T ϱ` are integrable terms of a fresh
density (`isIntegratedOutSetting_fresh`), and the integrals over the old fields, being changes of
variables, keep the integrability (`Density.integrable_integrand_term_rCoreMeanOn`).  A term without
such integrals is dropped (`next`), so their existence is not asked. -/
theorem integrable_integrand_run
    (h₀ : ∀ i, (ϱ₀.term i).integrand =O[⊤] (ϱ₀.term i).testFunction 𝔇.c)
    (hw₀ : ∀ i, (f₀ i).HasBoundedWeight)
    (hd : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (hint : ∀ i, Integrable (ϱ₀.term i).integrand (ϱ₀.term i).measure)
    (hN : 𝔇.HasCoreNumbers) {g : ℕ → ℝ} :
    ∀ (n : ℕ) (h : n ≤ C.k), (∀ j < n, 𝔇.IsStepNumbers g j) →
      (∀ j < n, 𝔇.HasBoxDensityBounds ϱ₀.couplings.coupling (j + 1)) →
      ∀ i, Integrable ((𝔇.run f₀ a n h).term i).integrand ((𝔇.run f₀ a n h).term i).measure
  | 0, _, _, _ => hint
  | n + 1, _, hnum, hbox => fun p ↦
    have hnum' : ∀ j < n, 𝔇.IsStepNumbers g j := fun j hj ↦ hnum j (hj.trans n.lt_succ_self)
    have hbox' : ∀ j < n, 𝔇.HasBoxDensityBounds ϱ₀.couplings.coupling (j + 1) :=
      fun j hj ↦ hbox j (hj.trans n.lt_succ_self)
    Density.integrable_integrand_term_rCoreMeanOn
      (Density.isConstruction_constructionROperationData _ _ _ _ _ _)
      (isIntegratedOutSetting_fresh hN (hnum n n.lt_succ_self).minimiserSetting
        (fun _ hσ ↦ (hnum n n.lt_succ_self).factorHyp hσ fun i ↦
          CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
            (𝔇.isBigO_integrand_run a h₀ hw₀ hd n _ hnum' hbox' i))
        (𝔇.hasBoundedWeight_runForm f₀ a hw₀ n _) (𝔇.hasAveragedData_run f₀ a hd n _)
        (integrable_integrand_run h₀ hw₀ hd hint hN n _ hnum' hbox') _ _) p

/-! #### The first step -/

variable {𝔇} in
/-- **The step data of the construction for `ϱ₀` satisfy the hypotheses of `lem:step-term`** (Core,
`lem:step-term` at `n = 0`), under the Core's hypotheses on the numbers of the step
(`IsStepNumbers`), with no hypothesis on the field `V₀`.  `ϱ₀` has one term, whose test function is
`1` (`CoreTerm.testFunction_of_ord_zero`) and whose weight is bounded by `1` and gauge invariant;
the data `V₀` are regular where the step reads them, by `lem:old-tests`(i)
(`CoreTerm.stepDataRegular_of_ord_zero`).  Such step data exist
(`IsStepNumbers.exists_isConstruction_initial`). -/
theorem IsStepNumbers.stepData_hyp_initial {g : ℕ → ℝ} (hnum : 𝔇.IsStepNumbers g 0)
    {hk : 0 < C.k} : ∀ σ ∈ 𝔇.stepData (Density.initialForm g) hk, σ.Hyp := fun σ hσ ↦
  have hc := (𝔇.isConstruction_of_mem_stepData hσ).2.2
  hc.hyp_of_stepDataRegular (Density.stateLocal_initialForm g)
    (hnum.factorHyp hσ fun _ ↦ ⟨1, Density.norm_reducedIntegrand_initialTerm_le_one _ _⟩)
    (fun _ ↦ Density.hasHistorySupport_initialTerm (g 0) 𝔇.c)
    (fun _ ↦ Density.integrable_initialWeight _)
    (fun i ↦ Density.isStepGaugeInvariant_initialTerm (g 0) 𝔇.c hk (σ.componentForm i))
    (hc.stepDataRegular_of_ord_zero (Density.stateLocal_initialForm g))

end RunData

/-! ### The hypotheses along the run of a history -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W)

instance instFiniteIndexHistoryDensity (n : ℕ) (hn : n ≤ S.k) :
    Finite (S.historyDensity 𝔇 β x n hn).Index :=
  𝔇.finite_index_run _ _ n hn

instance instFiniteIndexNumeratorDensity (n : ℕ) (hn : n ≤ S.k) :
    Finite (S.numeratorDensity 𝔇 β x W hW n hn).Index :=
  inferInstanceAs (Finite (S.historyDensity 𝔇 β x n hn).Index)

/-! #### The clauses of `lem:step-term` for the terms of the run -/

/-- **The integrands of the terms of the run of a history are dominated by their test functions**
(Core, the proof of `lem:step-term`, "It is bounded"), at every order: at the order `0`
`|F| ≤ 1 = χ_0` for the term of `ϱ₀` (`Density.norm_reducedIntegrand_initialTerm_le_one`), and
along the run `RunData.isBigO_integrand_run`, the densities of the boxes being bounded by
`prop:box-denominator` (`IsOperationNumbers.hasBoxDensityBounds`). -/
theorem isBigO_integrand_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).integrand =O[⊤]
      ((S.historyDensity 𝔇 β x n hn).term i).testFunction 𝔇.c :=
  𝔇.isBigO_integrand_run _ (fun _ ↦ isBigO_top.2 ⟨1, fun y ↦ by
    rw [CoreTerm.testFunction_of_ord_zero, norm_one, one_mul]
    exact Density.norm_initialWeight_le_one _ y⟩)
    (Density.hasBoundedWeight_initialForm _) (Density.hasAveragedData_initial _ _) n hn hnum
    (fun _ hj ↦ hop.hasBoxDensityBounds hR hx ((Nat.succ_le_of_lt hj).trans hn)) i

/-- **`Φ` is bounded on the terms of the run of a history** (Core, the proof of `lem:step-term`,
"The identity of the step"; for a density, `Density.IsDensity.exists_norm_reducedIntegrand_le`),
at every order: the integrand is dominated by the test function
(`isBigO_integrand_historyDensity`).  At the orders `n ≥ 1` this rests on the domination of the new
terms of a step by the tests of a fresh density
(`CoreTerm.StepFactorHyp.hasFreshTests_newStepTerm`) and its transport by the operation `𝐑`
(`Density.isBigO_integrand_term_rCoreMeanOn`, proved), with the geometry of the proof of
`lem:box-tests` (`Label.mem_refine_D₁_of_mem_freshTestCubes_step`, proved).  In the step, the
bound `‖Dψ_b - 1‖ ≤ C ‖𝐇^{(n)}(b)‖/ϑ_n` of the derivatives of the maps of the bonds
(`exists_norm_val_fderiv_boundaryBondMap_sub_le`, from the proofs of `lem:change-terms`(i) and
`prop:boundary-change`(ii)) bounds `|det DΨ_{n+1}|` on `𝒜'`
(`BoundaryChangeConstants.Holds.exists_abs_det_fderiv_change_le`) and with it the factors of the
measure of a new term (`CoreTerm.StepFactorHyp.isBigO_integrand_newStepTerm_of_stepZeta_le`; the
Core keeps them in the operation `𝐓_{n+1}`). -/
theorem exists_norm_reducedIntegrand_historyDensity_le (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ∃ M, ∀ y, ‖((S.historyDensity 𝔇 β x n hn).term i).reducedIntegrand 𝔇.c y‖ ≤ M :=
  CoreTerm.exists_norm_reducedIntegrand_le_of_isBigO
    (S.isBigO_integrand_historyDensity 𝔇 β x hR hop hx hn hnum i)

/-- **The integrands of the terms of the run of a history are integrable** (Core `thm:inductive`(i),
`def:density`(iv): the terms of a density are finite measures; [WL] `thm:densities`), at every
order: `RunData.integrable_integrand_run`, for the bounded weight of `ϱ₀`
(`Density.integrable_initialWeight`).  The hypotheses on the constants of the operation
(`IsRunData`, `IsOperationNumbers`) and on the history are those of the bound of the box densities
(`IsOperationNumbers.hasBoxDensityBounds`) and of the Borel weights of the boxes
(`RunData.HasCoreNumbers.isBoxWeightMeasurable`).  It holds for every component form which the step
data choose and for all integrals of the construction over the old fields: neither the invariance of
`Φ` on the fibres, nor the regularity of the data, nor the existence of these integrals
(`hasROperationData_historyDensity`) is used. -/
theorem integrable_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    Integrable ((S.historyDensity 𝔇 β x n hn).term i).integrand
      ((S.historyDensity 𝔇 β x n hn).term i).measure :=
  𝔇.integrable_integrand_run _
    (S.isBigO_integrand_historyDensity 𝔇 β x hR hop hx (Nat.zero_le _)
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
    (Density.hasBoundedWeight_initialForm _) (Density.hasAveragedData_initial _ _)
    (fun _ ↦ Density.integrable_initialWeight _)
    hop.hasCoreNumbers n hn hnum
    (fun _ hj ↦ hop.hasBoxDensityBounds hR hx ((Nat.succ_le_of_lt hj).trans hn)) i

/-- **The step data of the run of a history carry bounded factors** (`Density.StepData.FactorHyp`),
at every order: the numbers of the step (`RunData.IsStepNumbers.factorHyp`) and `Φ` bounded
(`exists_norm_reducedIntegrand_historyDensity_le`).  No regularity of the data is asked. -/
theorem stepData_factorHyp_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn, σ.FactorHyp := fun _ hσ ↦
  (hnum n le_rfl).factorHyp hσ (S.exists_norm_reducedIntegrand_historyDensity_le 𝔇 β x hR hop hx
    hn.le fun j hj ↦ hnum j hj.le)

/-- **The terms of the run of a history are invariant under the gauge transformations of their
labels** (Core, `lem:step-term`, "The identity of the step", `thm:inductive`; [WL]
`prop:step-identity`, `thm:densities`), at every order `n ≤ k`: every term has an action of the
group of its label on its fields, in the component form which the run carries, with which its state
transforms, and for which its integrand, and the integrand times the carried loop of a bounded
gauge-invariant `W`, are invariant, for each transformation at almost every field
(`GaugeAction.IsRunInvariant`).  The numbers of the steps below `n` satisfy the Core's hypotheses.

**The statement goes beyond the Core.**  The Core proves the invariance of a term of the order `n`
for two families of transformations only: the lifts `ũ` of the next step, which are `id` near `Z_n`
(the proof of `lem:step-term`), and the groups `𝒢_j` of the stages of a small and old component
(`lem:stage-invariance`(ii)); it reads it off the closed formula of the integrand.  Here the
integrand is defined by recursion, so the invariance is carried by an induction on `n`, and these
families do not suffice for it: a transformation `ũ` of the order `n` moves the points of `T^{(n)}`,
while those of the step before are `id` there.  The group `𝒢(ℓ)` of the label (`Label.gaugeGroup`)
contains both families and does not grow in a step.  It contains transformations which move the
fields near a component with no relic region, hence the action on the fields of the components,
which the Core needs for the groups `𝒢_j` only.

The proof is the induction on `n` (`RunData.exists_isRunInvariant_run`): the term of `ϱ₀` has the
property, and the step `F T` and the operation `𝐑` keep it.  It rests on one open statement, that
the step `T` keeps it (`Density.exists_isRunInvariant_stepComponentForm`, `sorry`), which belongs to
the section "The Step on a Term" of the Core.

**The bound of `W`.**  The operation needs that the integrand times the carried loop is integrable,
which the bound gives (`RunData.norm_carriedFactor_le`).

**The hypothesis on the numbers.**  `IsOperationNumbers` is the standing assumption of the Core,
"let the constants of the construction be chosen, let the system of parameters be admissible"
(`thm:r-operation`, `thm:inductive`).  Without it the terms after an operation need not be
integrable (`integrable_historyDensity`).

**The integrals over the old fields are a choice** among those of the construction
(`Density.constructionROperationData`).  Two choices give new integrands which agree at almost every
field, so that the statement says the same for both. -/
theorem exists_isRunInvariant_historyForm (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ∃ a : (S.historyForm 𝔇 β x n hn i).GaugeAction,
      a.IsRunInvariant (S.carriedLoop 𝔇 β x W hW n hn i) :=
  have ⟨_, hB⟩ := hWb
  have hσ (j : ℕ) (hj : j < n) := S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx
    (hj.trans_le hn) fun m hm ↦ hnum m (hm.trans_lt hj)
  𝔇.exists_isRunInvariant_run _ _
    (fun _ ↦ ⟨.ofOrdZero _, Density.isRunInvariant_initialTerm _ hWu⟩) (fun _ _ ↦ hB _)
    (Density.stateLocal_initialForm _) (fun _ ↦ Density.outerVariables_initialTerm _)
    (fun _ ↦ Label.isSpaced_zero) (Density.isPositive_initial _) n hn hσ
    (fun j hj ↦ (hnum j hj).minimiserSetting)
    (fun j hj ↦ RunData.isIntegratedOutSetting_fresh hop.hasCoreNumbers
      (hnum j hj).minimiserSetting (hσ j hj)
      (𝔇.hasBoundedWeight_runForm _ _ (Density.hasBoundedWeight_initialForm _) j _)
      (𝔇.hasAveragedData_run _ _ (Density.hasAveragedData_initial _ _) j _)
      (S.integrable_historyDensity 𝔇 β x hR hop hx (hj.le.trans hn)
        fun m hm ↦ hnum m (hm.trans hj)) _ _) i

/-- **`Φ` is invariant on the fibres under the gauge transformations of the step** (Core, the proof
of `lem:step-term`; `DensityTerm.ComponentForm.IsStepGaugeInvariant`), for the component forms of
the step data of the run of a history, which are those that the run carries
(`Density.StepData.IsConstruction.componentForm_eq`): from the invariance along the run
(`exists_isRunInvariant_historyForm`) with the factor `1`, by the theorem of Fubini
(`GaugeAction.IsAEInvariant.isStepGaugeInvariant`).

`IsOperationNumbers` is the standing assumption of the Core, "let the constants of the construction
be chosen, let the system of parameters be admissible" (`thm:r-operation`, `thm:inductive`). -/
theorem isStepGaugeInvariant_componentForm_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn, ∀ i,
      (σ.componentForm i).IsStepGaugeInvariant 𝔇.c hn := fun σ hσ i ↦ by
  obtain ⟨a, ha⟩ := S.exists_isRunInvariant_historyForm 𝔇 β x (fun _ ↦ 1) measurable_const hR hop hx
    hn.le (fun j hj ↦ hnum j hj.le) ⟨1, fun _ ↦ norm_one.le⟩ (fun _ _ ↦ rfl) i
  rw [𝔇.componentForm_eq_of_mem_stepData hσ i]
  exact ha.integrand.isStepGaugeInvariant 𝔇.c hn

/-! #### The hypotheses of `lem:step-term` for the step data of the run -/

/-- **The terms of the run of a history are carried by their history sets and the supports of their
test functions** (Core, `def:density`(iv), `lem:box-tests`, `thm:inductive`; [WL] `thm:densities`),
at every order `n ≤ k`, if the numbers of the steps below `n` satisfy the Core's hypotheses: the
term of `ϱ₀` is, and the steps, which carry bounded factors, and the operations keep it
(`RunData.hasHistorySupport_term_run`). -/
theorem hasHistorySupport_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasHistorySupport 𝔇.c :=
  𝔇.hasHistorySupport_term_run _ (fun _ ↦ Density.hasHistorySupport_initialTerm _ 𝔇.c) n hn
    (fun _ hj ↦ S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx (hj.trans_le hn)
      fun l hl ↦ hnum l (hl.trans_lt hj)) i

/-- **The data of the terms of the run of a history have a history at the points of their history
sets** (Core, `def:history`, `def:density`(iv), `thm:inductive`; [WL] `thm:densities`), at every
order `n ≤ k`, for all run data: `RunData.hasHistories_term_run`, from the term of `ϱ₀`, of
which `def:history`(i) asks nothing. -/
theorem hasHistories_historyDensity {n : ℕ} (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).HasHistories 𝔇.c :=
  𝔇.hasHistories_term_run _ (Density.stateLocal_initialForm _)
    (Density.componentLocal_initialForm _) (Density.hasAveragedData_initial _ _)
    (fun _ _ _ ↦ Label.Formation.hasHistory_zero _) n hn i

/-- **The step data of the run of a history satisfy the hypotheses of `lem:step-term`** at every
order (Core, `thm:inductive`, `lem:step-term` and its proof; [WL] `thm:densities`,
`prop:construction-admissible`), for run data of the tube whose numbers satisfy the Core's
hypotheses of the steps up to the order `n` and those of `prop:history-regular`
(`HasRegularHistories`): `Density.StepData.IsConstruction.hyp`, with the bounded factors
(`stepData_factorHyp_historyDensity`), the history sets of the terms
(`hasHistorySupport_historyDensity`, `hasHistories_historyDensity`), and the regularity of
the data from `prop:history-regular`(i) with `δ̄_j ≤ δ̄_n` (`lem:cascade-factor`(i),
`HasRegularHistories.δ_le`).  At the order `0`, `RunData.IsStepNumbers.stepData_hyp_initial` gives
them without the invariance along the run. -/
theorem stepData_hyp_historyDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn, σ.Hyp := fun σ hσ ↦
  have hnum' : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j := fun j hj ↦ hnum j hj.le
  (𝔇.isConstruction_of_mem_stepData hσ).2.2.hyp (S.stateLocal_historyForm 𝔇 β x n hn.le)
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hσ)
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le hnum')
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le hnum')
    (S.isStepGaugeInvariant_componentForm_historyDensity 𝔇 β x hR hop hx hn hnum σ hσ)
    (S.hasHistories_historyDensity 𝔇 β x hn.le) (hreg.historyRegular hR)
    fun _ hj ↦ hreg.δ_le hR hj

/-- **The carried loop is bounded by the bound of `W_𝒞`** along the run of a history whose numbers
satisfy the Core's hypotheses of the steps below the order `n` ([WL] `prop:step-identity`;
`RunData.norm_carriedFactor_le`, `stepData_factorHyp_historyDensity`). -/
theorem norm_carriedLoop_le (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) {B : ℝ}
    (hB : ∀ V, ‖W V‖ ≤ B) (i : (S.historyDensity 𝔇 β x n hn).Index)
    (y : ((S.historyDensity 𝔇 β x n hn).term i).Field) :
    ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B :=
  𝔇.norm_carriedFactor_le _ (Density.isPositive_initial _) _ (fun _ _ ↦ hB _) n hn
    (fun _ hj ↦ S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx (hj.trans_le hn) fun l hl ↦
      hnum l (hl.trans_lt hj)) i y

/-- **`W` times `Φ` is invariant on the fibres under the gauge transformations of the first step**
([WL], the proof of `prop:step-identity`, at `k = 0`: "the word is the product of the Wilson loops
of `V_0`, which is invariant under every gauge transformation"), for a gauge-invariant `W`, in every
component form of the term of `ϱ₀`
(`DensityTerm.ComponentForm.isStepGaugeInvariant_of_ord_zero`): the integrand is `W` times the
weight of `ϱ₀`, both gauge invariant. -/
theorem isStepGaugeInvariant_carriedLoop_zero (hk : 0 < S.k)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (σ : (S.historyDensity 𝔇 β x 0 hk.le).StepData 𝔇.c hk)
    (i : (S.historyDensity 𝔇 β x 0 hk.le).Index) :
    ((σ.componentForm i).mulIntegrand (S.carriedLoop 𝔇 β x W hW 0 hk.le i)
      (S.measurable_carriedLoop 𝔇 β x W hW 0 hk.le i)).IsStepGaugeInvariant 𝔇.c hk :=
  DensityTerm.ComponentForm.isStepGaugeInvariant_of_ord_zero _ _ _
    (F := fun V ↦ Density.initialWeight ((S.parameterSystem x).coupling 0) V * W V)
    (fun _ ↦ rfl) fun u V ↦ by rw [Density.initialWeight_smul, hWu]

/-- **`Φ` times the carried loop is invariant on the fibres under the gauge transformations of the
step** ([WL], the proof of `prop:step-identity`: "We show that `𝒲_k(V_k^u) = 𝒲_k(V_k)` for these
`u`"; at `k = 0` "the word is the product of the Wilson loops of `V_0`, which is invariant under
every gauge transformation"), for a bounded gauge-invariant `W`, at the step data of the run of a
history.

[WL] derives it from the covariance of the factors of a dressed loop (`def:dressed-loop`(iii),
`thm:inductive-step`; `DressedLoopForm.IsDressed`, `exists_isEnsembleDressedAt`).  Here it comes
from the invariance along the run (`exists_isRunInvariant_historyForm`), as that of `Φ` does
(`isStepGaugeInvariant_componentForm_historyDensity`).  At the order `0` it is proved, in every
component form (`isStepGaugeInvariant_carriedLoop_zero`).

`IsOperationNumbers` is the standing assumption of the Core on the constants and the numbers (see
`isStepGaugeInvariant_componentForm_historyDensity`). -/
theorem isStepGaugeInvariant_carriedLoop (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn, ∀ i,
      ((σ.componentForm i).mulIntegrand (S.carriedLoop 𝔇 β x W hW n hn.le i)
        (S.measurable_carriedLoop 𝔇 β x W hW n hn.le i)).IsStepGaugeInvariant 𝔇.c hn :=
  fun σ hσ i ↦ by
  obtain ⟨a, ha⟩ := S.exists_isRunInvariant_historyForm 𝔇 β x W hW hR hop hx hn.le
    (fun j hj ↦ hnum j hj.le) hWb hWu i
  rw [𝔇.componentForm_eq_of_mem_stepData hσ i]
  exact DensityTerm.ComponentForm.GaugeAction.IsAEInvariant.isStepGaugeInvariant
    (a := a.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le i)) ha.integrand_mul 𝔇.c hn

/-- **The terms of the fresh densities of the run satisfy the hypotheses of `lem:r-integrals`**
(Core, `lem:r-integrals`, whose hypothesis on the boxes is `prop:box-denominator`;
`thm:inductive`(i) and its proof): at every order `n < k` at which the numbers of the steps up to
`n` satisfy the Core's hypotheses, the terms of `F_{n+1} T ϱ^h_n` satisfy the hypotheses of
`lem:r-integrals` at every choice of the orientations, in the components on which the operation acts
(`historyOldComponents`, (i)–(v) of `def:treated-components`), with the data `op (n + 1)` of the
operation, the stages of the couplings of the run and the smallness `s` of the box measures
(`Density.IsRIntegralsSetting`).

It holds for run data of the tube with the numbers of the operation, along every history
(`hasRIntegralsSteps`, `Proof/RunRIntegrals.lean`): the clauses of `CoreTerm.IsRIntegralsSetting`
come from the integration of the old components by the operation
(`isIntegratedOutSetting_fresh_historyDensity`), the setting of `thm:minimiser`
(`Label.IsBoxWeightMeasurable.isBoxMeasurable`), the stage invariance below, and Core
`prop:box-denominator` (`IsOperationNumbers.boxNormaliser_ne_zero`).  It is a hypothesis of
`isRIntegralsSetting_fresh_numeratorDensity`, `complexIntegral_numeratorDensity`,
`totalMass_historyDensity_of_isFlow`, `stoppingValue_eq_expect_div_of_isFlow`,
`stoppingValue_eq_of_isFlow` and `ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect`;
`hasRIntegralsSteps` discharges it for run data with the numbers of the operation.

The stage invariance asks nothing at the orders at which no component can be small and old
(`CoreTerm.isStagesGaugeInvariant_of_not_isActive`).  At the others the maps come from an action of
the group of the label with which the term is invariant
(`GaugeAction.IsRunInvariant.isStagesGaugeInvariant`): the terms of `F_{n+1} T ϱ^h_n` have one
(`Density.exists_isRunInvariant_stepOptComponentForm`, `exists_isRunInvariant_historyForm`).
The Core has the maps from `lem:stage-invariance`(ii).

`StepFrame.Run.HasRIntegralsSteps` states the same hypotheses for a run of the Core; it replaces
this one once the concrete run is retired. -/
def HasRIntegralsSteps : Prop :=
  ∀ n (hn : n < S.k), (∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) →
    (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).IsRIntegralsSetting
      (𝔇.op (n + 1)) (S.historyOldComponents 𝔇 β x n hn) 𝔇.hL
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s

/-- **The relic regions of the labels of the terms of `F_{n+1} T ϱ^h_n` are isolated** (Core,
`def:label`): the labels of the run are spaced (`isSpaced_label_historyDensity`), and the step keeps
this (`Density.isSpaced_label_stepOpt`). -/
theorem isolatedRelics_label_fresh_historyDensity {n : ℕ} (hn : n < S.k)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).term
      p).label.IsolatedRelics :=
  (Density.isSpaced_label_stepOpt (S.isSpaced_label_historyDensity 𝔇 β x n hn.le) _
    p).isolatedRelics

/-- **The terms of `F_{n+1} T ϱ^h_n` have actions of the groups of their labels with which they are
invariant, together with the factor which the step carries** (Core, `lem:step-term` and the proof
of `lem:stage-invariance`(ii), "For a step at scale `i + 1`"; [WL] `eq:carried-step`), for a
bounded gauge-invariant `W`: the terms of the run have such actions, also with the carried loop
(`exists_isRunInvariant_historyForm`), and the step keeps them
(`Density.exists_isRunInvariant_stepOptComponentForm`, which rests on the one open statement
`Density.exists_isRunInvariant_stepComponentForm`, of the section "The Step on a Term" of the
Core).  The invariance of the terms under the stages follows
(`isStagesGaugeInvariant_fresh_numeratorDensity`,
`isStagesGaugeInvariant_fresh_historyDensity`). -/
theorem exists_isRunInvariant_freshForm_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) :
    ∃ a : (𝔇.freshForm (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n) p).GaugeAction,
      a.IsRunInvariant (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n hn.le) _ p) :=
  have hℓ := S.isSpaced_label_historyDensity 𝔇 β x n hn.le
  Density.exists_isRunInvariant_stepOptComponentForm
    (S.exists_isRunInvariant_historyForm 𝔇 β x W hW hR hop hx hn.le (fun j hj ↦ hnum j hj.le)
      hWb hWu)
    (S.measurable_carriedLoop 𝔇 β x W hW n hn.le) (S.stateLocal_historyForm 𝔇 β x n hn.le)
    (fun i ↦ (hℓ i).separated) (hnum n le_rfl).minimiserSetting (historyCoeff β x n)
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
    (fun _ hσ ↦ 𝔇.componentForm_eq_of_mem_stepData hσ) p

/-- **The terms of `F_{n+1} T N_n` are invariant under the groups of their stages** (Core
`lem:stage-invariance`(ii), `CoreTerm.IsStagesGaugeInvariant`; for the carried loop [WL]
`def:dressed-loop`(iii), Supplement `S-prop:ensemble-operation`), for a bounded gauge-invariant `W`,
in every set of components.  The density `F_{n+1} T N_n` is `F_{n+1} T ϱ^h_n` with the factor which
the step carries (`mulFactor_step_numeratorDensity`).

The Core takes the gauge transformations of the fields of the term and uses that every factor of the
density is covariant.  Here the terms of the run have actions of the groups of their labels with
which they are invariant, also with the carried loop (`exists_isRunInvariant_historyForm`); the step
keeps this (`Density.exists_isRunInvariant_stepOptComponentForm`, which rests on the one open
statement `Density.exists_isRunInvariant_stepComponentForm`, of the section "The Step on a Term" of
the Core); and the groups of the stages act through the group of the label
(`GaugeAction.IsRunInvariant.isStagesGaugeInvariant_mulIntegrand`).

`IsOperationNumbers` is the Core's standing assumption on the constants and the numbers (see
`isStepGaugeInvariant_componentForm_historyDensity`).

The statement is not vacuous: the densities of a history have step data at every order
(`exists_isConstruction_historyDensity`). -/
theorem isStagesGaugeInvariant_fresh_numeratorDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) (X) :
    (((𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).mulIntegrand
      (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n hn.le) _)
      (Density.measurable_stepOptFactor _ _)).term p).IsStagesGaugeInvariant (𝔇.op (n + 1)) X :=
  (S.exists_isRunInvariant_freshForm_historyDensity 𝔇 β x W hW hR hop hx hn hnum hWb hWu
    p).choose_spec.isStagesGaugeInvariant_mulIntegrand
      (S.isolatedRelics_label_fresh_historyDensity 𝔇 β x hn p) _ X
      (Density.measurable_stepOptFactor _ _ p)

/-- **The terms of `F_{n+1} T N_n` satisfy the hypotheses of `lem:r-integrals`** (Core,
`lem:r-integrals`; [WL] `sec:two-integrals`: the `𝐑`-operation preserves the integral "for complex
measures as well"), at every choice of the orientations, with the stages of the couplings of the
run, for a bounded gauge-invariant `W` (`Density.IsRIntegralsSetting`), when the terms of
`F_{n+1} T ϱ^h_n` do (`HasRIntegralsSteps`).  They have one more factor, which is bounded
(`Density.norm_stepOptFactor_le`, `norm_carriedLoop_le`), so that
`Density.IsRIntegralsSetting.mulIntegrand` applies.  Their invariance under the stages of the
operation (Core `lem:stage-invariance`(ii)) is `isStagesGaugeInvariant_fresh_numeratorDensity`. -/
theorem isRIntegralsSetting_fresh_numeratorDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).mulIntegrand
      (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n hn.le) _)
      (Density.measurable_stepOptFactor _ _)).IsRIntegralsSetting
        (𝔇.op (n + 1)) (S.historyOldComponents 𝔇 β x n hn) 𝔇.hL
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling) 𝔇.s :=
  have ⟨B, hB⟩ := hWb
  (hrun n hn hnum).mulIntegrand _
    (fun p ↦ ⟨B, Density.norm_stepOptFactor_le _
      (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
      (S.isPositive_historyDensity 𝔇 β x n hn.le)
      (S.norm_carriedLoop_le 𝔇 β x W hW hR hop hx hn.le (fun j hj ↦ hnum j hj.le) hB) p⟩)
    fun p ↦ S.isStagesGaugeInvariant_fresh_numeratorDensity 𝔇 β x W hW hR hop hx hn hnum hWb hWu p _

/-! ### The step preserves the integral of the numerator -/

/-- **`eq:step-term` for the numerator at the order `0`: `∫ F d(T N₀) = ∫ F ∘ M dN₀`** ([WL]
`sec:two-integrals`: "the block averaging `T` does [preserve the integral], because
`∫ δ(Ū(c) V(c)⁻¹) dV(c) = 1` for the Haar measure"; Core `thm:step-density`, `lem:step-term`),
for the step data of the run of a history, a bounded gauge-invariant `W`, and a bounded Borel `F`.
In [WL] and the Core `T ϱ` is the image of `ϱ` under the average, and the identity is its
definition; here `T` is formed with the new terms of `lem:step-term` (`Density.step`), and the
identity is `StepData.Hyp.complexIntegral_step` for `ϱ₀` with the factor `W`
(`RunData.IsStepNumbers.stepData_hyp_initial`, `isStepGaugeInvariant_carriedLoop_zero`).

The identity holds for every field `V₀` (ledger #891).  The support of the first step to a region
`Ω₁` is `Ω₁^∼`, as in the third remark of the Core after `lem:old-tests`
(`Density.StepData.IsConstruction.support_eq`, `Label.stepSupport`).  Where the weight of the region
does not vanish its tests pass, and `lem:old-tests`(i) gives from them the regularity of `V₀` on
`Ω₁^∼`, which is what `thm:step-identity` reads (`CoreTerm.StepDataRegular`; the regularity on the
torus `W⁺` may fail).  The region `Ω₁ = ∅` has the empty support
(`Density.StepData.IsConstruction.support_eq_empty`) and asks nothing of `V₀`: its term carries the
fields with large plaquettes everywhere. -/
theorem complexIntegral_step_numeratorDensity_zero (hk : 0 < S.k)
    (hnum : 𝔇.IsStepNumbers (S.parameterSystem x).coupling 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x 0 hk.le) hk,
      ∀ {F : GField G (S.cubeSystem.cellNum 1) → ℝ}, Measurable F → (∃ c, ∀ V, |F V| ≤ c) →
        ((S.numeratorDensity 𝔇 β x W hW 0 hk.le).step
          (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW 0 hk.le))).complexIntegral
            (fun V ↦ (F V : ℂ)) =
          (S.numeratorDensity 𝔇 β x W hW 0 hk.le).complexIntegral
            (fun V ↦ (F (stepAverage S.cubeSystem.toScales 𝔇.c.hr 0 hk V) : ℂ)) := by
  intro σ hσ F hF hFb
  obtain ⟨B, hB⟩ := hWb
  have hb (i) : ∃ B, ∀ y, ‖S.carriedLoop 𝔇 β x W hW 0 hk.le i y‖ ≤ B := ⟨B, fun _ ↦ hB _⟩
  exact (Density.StepData.Hyp.mulIntegrand σ (hnum.stepData_hyp_initial σ hσ) hb
    (S.isStepGaugeInvariant_carriedLoop_zero 𝔇 β x W hW hk hWu σ)).complexIntegral_step hF hFb

/-- **`eq:step-term` for the numerator: `∫ F d(T N_n) = ∫ F ∘ M dN_n`** ([WL] `sec:two-integrals`,
after `prop:step-identity`: "the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`"),
for the step data of the run of a history, a bounded gauge-invariant `W`, and a bounded Borel
`F`: at the order `0` `complexIntegral_step_numeratorDensity_zero`; at the orders `n ≥ 1`
`Density.StepData.Hyp.complexIntegral_step` for the density with the factor
(`Density.StepData.Hyp.mulIntegrand`), from `stepData_hyp_historyDensity`, the bounded
carried loop (`norm_carriedLoop_le`) and `isStepGaugeInvariant_carriedLoop`. -/
theorem complexIntegral_step_numeratorDensity (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    ∀ σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn,
      ∀ {F : GField G (S.cubeSystem.cellNum (n + 1)) → ℝ}, Measurable F →
        (∃ c, ∀ V, |F V| ≤ c) →
        ((S.numeratorDensity 𝔇 β x W hW n hn.le).step
          (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n hn.le))).complexIntegral
            (fun V ↦ (F V : ℂ)) =
          (S.numeratorDensity 𝔇 β x W hW n hn.le).complexIntegral
            (fun V ↦ (F (stepAverage S.cubeSystem.toScales 𝔇.c.hr n hn V) : ℂ)) := by
  intro σ hσ F hF hFb
  rcases Nat.eq_zero_or_pos n with rfl | -
  · exact S.complexIntegral_step_numeratorDensity_zero 𝔇 β x W hW hn (hnum 0 le_rfl) hWb hWu σ hσ
      hF hFb
  obtain ⟨B, hB⟩ := hWb
  exact (Density.StepData.Hyp.mulIntegrand σ
    (S.stepData_hyp_historyDensity 𝔇 β x hR hop hx hreg hn hnum σ hσ)
    (fun i ↦ ⟨B, S.norm_carriedLoop_le 𝔇 β x W hW hR hop hx hn.le
      (fun j hj ↦ hnum j hj.le) hB i⟩)
    (S.isStepGaugeInvariant_carriedLoop 𝔇 β x W hW hR hop hx hn hnum ⟨B, hB⟩ hWu σ
      hσ)).complexIntegral_step hF hFb

/-! ### The integral of the numerator -/

/-- **The terms of `F_{n+1} T ϱ^h_n` are terms of a fresh density**
(`Density.IsIntegratedOutSetting`; Core, `lem:box-tests`, `lem:r-integrals`), for every history:
`RunData.isIntegratedOutSetting_fresh`, with the bounded factors of the step
(`stepData_factorHyp_historyDensity`) and the integrable terms of `ϱ^h_n`
(`integrable_historyDensity`). -/
theorem isIntegratedOutSetting_fresh_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).IsIntegratedOutSetting
      (𝔇.op (n + 1)) (S.historyOldComponents 𝔇 β x n hn)
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n hn.le).couplings.coupling)
      𝔇.s 𝔇.c :=
  RunData.isIntegratedOutSetting_fresh hop.hasCoreNumbers (hnum n le_rfl).minimiserSetting
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum)
    (S.hasBoundedWeight_historyForm 𝔇 β x n hn.le)
    (S.hasAveragedData_historyDensity 𝔇 β x n hn.le)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le fun j hj ↦ hnum j hj.le) _ _

/-- **`∫ N_{n+1} = ∫ N_n` at a step of a flow** ([WL] `sec:two-integrals`, after
`prop:step-identity`: "the proposition gives `∫ (T N_k) dV_{k+1} = ∫ N_k dV_k`", and the
`𝐑`-operation preserves the integral), for step data of `ϱ^h_n` which carry a bounded carried loop,
when the step preserves the integral of `N_n`, the terms of `F_{n+1} T ϱ^h_n` are terms of a fresh
density and have integrals over the old fields (Core `thm:r-operation`(i)), and with the factor
which the step carries they satisfy the hypotheses of `lem:r-integrals`: `N_{n+1} = 𝐑 T N_n`
(`complexIntegral_numeratorDensity_succ`, `F_{n+1} = 1`), and `𝐑` preserves the integral
(`Density.complexIntegral_constructionROperationMulOn`). -/
theorem complexIntegral_numeratorDensity_succ_of_isFlow [ConnectedSpace G.carrier] (n : ℕ)
    (h : n + 1 ≤ S.k) {σ : (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).StepData 𝔇.c h}
    (hσ : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h = some σ)
    (hσf : σ.FactorHyp) {B : ℝ}
    (hWb : ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h) i y‖ ≤ B)
    (hD : 𝔇.HasROperationData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
      (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) (historyCoeff β x n))
    (hS : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
      (historyCoeff β x n)).IsIntegratedOutSetting (𝔇.op (n + 1))
        (S.historyOldComponents 𝔇 β x n h)
        (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).couplings.coupling)
        𝔇.s 𝔇.c)
    (hT : ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).complexIntegral
          (fun _ ↦ (1 : ℂ)) =
      (S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).complexIntegral (fun _ ↦ (1 : ℂ)))
    (hr : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (historyCoeff β x n)).mulIntegrand
          (Density.stepOptFactor (S.carriedLoop 𝔇 β x W hW n (Nat.le_of_succ_le h)) _)
          (Density.measurable_stepOptFactor _ _)).IsRIntegralsSetting
      (𝔇.op (n + 1)) (S.historyOldComponents 𝔇 β x n h) 𝔇.hL
      (𝔇.c.stageNumbers (S.historyDensity 𝔇 β x n (Nat.le_of_succ_le h)).couplings.coupling) 𝔇.s)
    (hflow : historyCoeff β x n = 0) :
    (S.numeratorDensity 𝔇 β x W hW (n + 1) h).complexIntegral (fun _ ↦ (1 : ℂ)) =
      (S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).complexIntegral
        (fun _ ↦ (1 : ℂ)) := by
  have e := S.mulFactor_step_numeratorDensity 𝔇 β x W hW n h hσ hσf (fun i ↦ ⟨B, hWb i⟩)
    (historyCoeff β x n)
  have e' : ((S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
      (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _))).mulFactor
        (historyCoeff β x n) =
      (S.numeratorDensity 𝔇 β x W hW n (Nat.le_of_succ_le h)).step
        (σ.mulIntegrand _ (S.measurable_carriedLoop 𝔇 β x W hW n _)) := by
    rw [hflow, Density.mulFactor_zero]
  rw [S.complexIntegral_numeratorDensity_succ 𝔇 β x W hW n h hS, ← hT, ← e', e]
  have : Finite (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
      (historyCoeff β x n)).Index :=
    have := Density.instFiniteIndexStepOpt _
      (𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h)
    Density.instFiniteIndexMulFactor _ _
  exact Density.complexIntegral_constructionROperationMulOn hD hS
    Density.markedOldComponents_subset _ hr fun _ ↦ Label.isRIntegralsTest_const _ G _ _ (1 : ℂ)

/-- **[WL] `eq:numerator-integral`: `∫ N_n = ∫ W_𝒞 ϱ₀ = Z_K(𝒞)` along a flow** (`sec:two-integrals`:
"Each operation of the construction preserves the integral of a density: the block averaging `T`
does … and the `𝐑`-operation does, for complex measures as well, by Core `lem:r-integrals`"): for
a history of the tube which is a flow up to the order `n` (the factors `F_{j+1}` are one, [WL]
`def:construction`), run data of the tube whose numbers satisfy the hypotheses of the steps and
those of `prop:history-regular`(i) (`HasRegularHistories`) and whose steps satisfy the hypotheses of
`lem:r-integrals` (`HasRIntegralsSteps`), and a bounded gauge-invariant observable `W`, the integral
of the numerator of the order `n` is that of `W ϱ₀`.  The construction supplies
`HasRegularHistories` through `RunFamily.IsWLRun.hasRegularHistories` (Core `prop:history-regular`,
ledger #889).  The remaining hypothesis is `HasRIntegralsSteps` (ledger #675, the smallness `s` and
the data of the operation).
By induction on `n` (`complexIntegral_numeratorDensity_succ_of_isFlow`), with the step data of
`exists_isConstruction_historyDensity`, which carry bounded factors
(`stepData_factorHyp_historyDensity`), the integrals over the old fields of
`hasROperationData_historyDensity`, the carried loop bounded by the bound of `W`
(`norm_carriedLoop_le`), the step preserving the integral (`complexIntegral_step_numeratorDensity`)
and the hypotheses of `lem:r-integrals` (`isRIntegralsSetting_fresh_numeratorDensity`).  The gauge
group is connected, as in the main theorem: `lem:r-integrals` asks it. -/
theorem complexIntegral_numeratorDensity [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇)
    (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V) :
    (S.numeratorDensity 𝔇 β x W hW n hn).complexIntegral (fun _ ↦ (1 : ℂ)) =
      ((Density.initial (S.parameterSystem x).coupling).term PUnit.unit).complexIntegral W := by
  induction n with
  | zero =>
    set ϱ₀ := Density.initial (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling
    have hW₀ : ∀ i, Measurable fun y ↦ W ((ϱ₀.term i).toBlock y) :=
      fun i ↦ hW.comp (ϱ₀.term i).measurable_toBlock
    change (ϱ₀.mulIntegrand _ hW₀).complexIntegral (fun _ ↦ (1 : ℂ)) = _
    rw [Density.complexIntegral_eq_sum, Fintype.sum_unique]
    refine (ExpansionTerm.complexIntegral_mulIntegrand_comp_toBlock _ hW _).trans ?_
    simp only [smul_eq_mul, mul_one]
    rfl
  | succ n ih =>
    have hn' : n < S.k := hn
    have hnum' : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j :=
      fun j hj ↦ hnum j (Nat.lt_succ_of_le hj)
    obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
      (S.exists_isConstruction_historyDensity 𝔇 β x hR hn' (hnum n n.lt_succ_self))
    have hT := S.complexIntegral_step_numeratorDensity 𝔇 β x W hW hR hop hx hreg hn' hnum'
      hWb hWu σ hσ (F := fun _ ↦ 1) measurable_const ⟨1, fun _ ↦ by simp⟩
    simp only [Complex.ofReal_one] at hT
    obtain ⟨B, hB⟩ := hWb
    rw [S.complexIntegral_numeratorDensity_succ_of_isFlow 𝔇 β x W hW n hn hσ
      (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn' hnum' σ hσ)
      (S.norm_carriedLoop_le 𝔇 β x W hW hR hop hx hn'.le (fun j hj ↦ hnum' j hj.le) hB)
      (S.hasROperationData_historyDensity 𝔇 β x hR hop hx hreg hn hnum')
      (S.isIntegratedOutSetting_fresh_historyDensity 𝔇 β x hR hop hx hn' hnum') hT
      (S.isRIntegralsSetting_fresh_numeratorDensity 𝔇 β x W hW hR hop hx hrun hn' hnum' ⟨B, hB⟩
        hWu) (hflow n n.lt_succ_self)]
    exact ih hn'.le (fun j hj ↦ hnum j (hj.trans n.lt_succ_self))
      fun j hj ↦ hflow j (hj.trans n.lt_succ_self)

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
