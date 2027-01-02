module

public import CoreLean.WilsonLoop.Proof.PendingLocalityRun
public import CoreLean.WilsonLoop.Proof.RetainedStepLaw
public import CoreLean.WilsonLoop.Proof.RouteObservables
import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.FinprodSigma
import CoreLean.WilsonLoop.Proof.StepReadingKernel

/-!
# The step pulls tests of the route observables back — Supplement `prop:ensemble-operation`(ii)

The step of Core `thm:step-density` makes several fresh terms from one old term. This file sums
over them the integrals of a test of the key, the route observables and the pending family against
the loop which the step carries. The sum is the integral of the old loop against one test of the
key, the observables and the pending family of the old term.

## Main definitions

* `Label.stepObs`: the observables and the pending family of a fresh term, from its retained state
  and from the record and the pending family of the old term.
* `MarkedDensity.stepOpt`: the step of a density with its marks.
* `Density.StepData.termObsKernel`: the pullback of a test through one index of the step.
* `Density.StepData.obsKernel`: the pullback of a test, summed over the indices of the step.

## Main statements

* `MarkedDensity.routeObsWith_stepOpt`: the observables of a fresh term are `Label.stepObs`.
* `Density.StepData.isKeyTest_obsKernel` and `Density.StepData.obsKernel_congr`: the pullback is a
  test, and it reads the pending family only if the given test does.
* `Density.StepData.IsConstruction.finsum_integral_stepOpt`: the identity at one old term.
* `TubeSetting.exists_routePullback_freshLoop_pending`: the identity along a history.

## Implementation notes

The pullback of `h` at the key `j` and the observables `(ω, a)` is the sum, over the indices
`q = (Ω_{n+1}, 𝖱, Λ_{n+1})` of the label whose new key satisfies `p`, of the kernel
`Density.StepData.factorKernel` of `σ' ↦ h (key (j, q)) (obs (σ', ω, a))` at the retained state
which `ω` determines. So it reads neither the step setting nor the component form of the term.

The identity is stated for an optional step data `o` with `o = some σ`, since the fresh density of a
run is defined from `RunData.stepData`, which takes values in an `Option`.

## References

Supplement `prop:ensemble-operation`(ii), [WL] `sec:assembly`, `eq:carried-step`,
`eq:history-factor`, Core `lem:step-term`, `thm:step-density` and `lem:step-gluing`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The observables of a fresh term -/

/-- **The observables and the pending family of a fresh term** with the label `ℓ`, from its retained
state and from the record and the pending family of the old term (Core `lem:step-term`). The step
adds the entry of order `n + 1` to the record and keeps the pending family. See
`MarkedDensity.routeObsWith_stepOpt`. -/
def Label.stepObs (ℓ : Label C (n + 1)) (P : CubeTestParams C G) (𝔱 : TransportRule G C.toScales)
    (p : RetainedSpace N C G (n + 1) × (ScaleForms N C.size × PendingFamily G C)) :
    MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C :=
  (ℓ.obsOfState P 𝔱 p.1 (Function.update p.2.1 (n + 1) (p.1.2.2 (n + 1))), p.2.2)

/-- The observables of a fresh term are a measurable function of its retained state and of the
record and the pending family of the old term (Core `lem:step-term`). -/
theorem Label.measurable_stepObs (ℓ : Label C (n + 1)) (P : CubeTestParams C G)
    (𝔱 : TransportRule G C.toScales) : Measurable (ℓ.stepObs P 𝔱) := by
  have hnew : Measurable fun p : RetainedSpace N C G (n + 1) × (ScaleForms N C.size ×
      PendingFamily G C) ↦ p.1.2.2 (n + 1) :=
    (measurable_pi_apply (n + 1)).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hrec : Measurable fun p : RetainedSpace N C G (n + 1) × (ScaleForms N C.size ×
      PendingFamily G C) ↦ Function.update p.2.1 (n + 1) (p.1.2.2 (n + 1)) :=
    (measurable_update' (a := n + 1) (X := fun _ ↦ Form1 N C.size)).comp
      ((measurable_fst.comp measurable_snd).prodMk hnew)
  exact ((ℓ.measurable_obsOfState P 𝔱).comp (measurable_fst.prodMk hrec)).prodMk
    (measurable_snd.comp measurable_snd)

variable [NeZero N] {c : DensityConstants C G} {hk : n < C.k}

/-- **The step of a density with its marks** (Core `thm:step-density`, [WL] `eq:history-factor`):
the terms record their new outer variable and carry the factor of `a`, and the marks are those of
the old term and of the new regions. `TubeSetting.markedFresh` is the case of a history. -/
def MarkedDensity.stepOpt (s : MarkedDensity C G n hk.le) (a : ℝ)
    (o : Option (s.density.StepData c hk)) : MarkedDensity C G (n + 1) hk :=
  ⟨(s.density.stepOptWithFluct o).mulFactor a, Density.stepOptIndex .historyMark s.marks a o⟩

/-- **The observables of a fresh term** are a function of its retained state and of the record and
the pending family of the old term at the base point (Core `lem:step-term`,
`thm:r-operation`(i)). -/
theorem MarkedDensity.routeObsWith_stepOpt (s : MarkedDensity C G n hk.le)
    (σ : s.density.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (A : ∀ i, (s.density.term i).Field → PendingFamily G C)
    (hpend : ∀ i, (s.density.term i).HasTrivialPending) (i : s.density.Index)
    (q : (s.density.term i).label.StepTermIndex hk)
    (y : (s.density.term i).stepTermField c (σ.componentForm i) (σ.setting i) q.region q.R
      q.newΛ) :
    (s.stepOpt a (some σ)).routeObsWith (Density.stepOptPending A (some σ)) ⟨i, q⟩ y =
      ((s.density.term i).label.step q.choice hLR).stepObs c.cubeTest c.historyTests.𝔱
        (((s.density.term i).recordedStepTerm c (σ.componentForm i) (σ.setting i)
            (σ.hasReferenceFamilies i) q σ.threshold).retainedState y,
          ((s.density.term i).fluct ((s.density.term i).stepTermBase c (σ.componentForm i)
              (σ.setting i) q.region q.R q.newΛ y),
            A i ((s.density.term i).stepTermBase c (σ.componentForm i) (σ.setting i) q.region q.R
              q.newΛ y))) := by
  refine Prod.ext (((s.stepOpt a (some σ)).routeObs_eq_obsOfState (P := c.cubeTest)
    (𝔱 := c.historyTests.𝔱) ⟨i, q⟩ rfl
    (Density.hasTrivialPending_term_stepOpt hpend (some σ) ⟨i, q⟩)).trans ?_) rfl
  refine congrArg (((s.density.term i).label.step q.choice hLR).obsOfState c.cubeTest
    c.historyTests.𝔱 (((s.density.term i).recordedStepTerm c (σ.componentForm i) (σ.setting i)
      (σ.hasReferenceFamilies i) q σ.threshold).retainedState y)) ?_
  exact congrArg (Function.update _ (n + 1)) (Label.outerFluct_step_update_self q hLR _ _).symm

/-! ### The pullback of a test -/

namespace Density.StepData

variable {ϱ : Density C G n}

/-- **The pullback of a test through one index of the step** (Core `lem:step-term`, [WL]
`eq:carried-step`): the kernel of the step at the label `ℓ` and the index `q`, with the factor of a
history, applied to the test `h` of the observables of the fresh term. -/
def termObsKernel (σ : ϱ.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ) (ℓ : Label C n)
    (q : ℓ.StepTermIndex hk) (h : MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ)
    (ω : MarkedDensity.RouteObs C G n × PendingFamily G C) : ℂ :=
  σ.factorKernel hLR a ℓ q (fun ω' ↦ h ((ℓ.step q.choice hLR).stepObs c.cubeTest c.historyTests.𝔱
    (ω', (ω.1.2.1, ω.2)))) (ℓ.stateOfObs c.hr ω.1)

open scoped Classical in
/-- **The pullback of a test through the step** (Supplement `prop:ensemble-operation`(ii), Core
`thm:step-density`): the sum of `termObsKernel` over the indices of the label whose new key
satisfies `p`. It is a function of the key and the observables of the old term. -/
def obsKernel (σ : ϱ.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (p : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) → Prop)
    (h : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) →
      MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ)
    (j : Label C n × (C.HistorySlot n hk.le → Density.HistoryMark))
    (ω : MarkedDensity.RouteObs C G n × PendingFamily G C) : ℂ :=
  ∑ q : j.1.StepTermIndex hk, if p (MarkedDensity.stepKey hLR j q) then
    σ.termObsKernel hLR a j.1 q (h (MarkedDensity.stepKey hLR j q)) ω else 0

section Test

variable (σ : ϱ.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)

/-- The pullback of a Borel test through one index of the step is Borel (Core, implicit in
`lem:step-term`). -/
theorem measurable_termObsKernel (ℓ : Label C n) (q : ℓ.StepTermIndex hk)
    {h : MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ} (hh : Measurable h) :
    Measurable (σ.termObsKernel hLR a ℓ q h) :=
  (σ.measurable_retainedKernel_prod ℓ q
    (((Label.measurable_retainedHistoryFactor _ _ _ a).comp measurable_fst).mul
      (hh.comp (Label.measurable_stepObs _ _ _)))).comp
    (((ℓ.measurable_stateOfObs c.hr).comp measurable_fst).prodMk
      (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))

/-- The pullback of a bounded test through one index of the step is bounded (Core, implicit in
`lem:step-term`). -/
theorem exists_norm_termObsKernel_le (ℓ : Label C n) (q : ℓ.StepTermIndex hk)
    {h : MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ} (hb : ∃ B, ∀ ω, ‖h ω‖ ≤ B) :
    ∃ B, ∀ ω, ‖σ.termObsKernel hLR a ℓ q h ω‖ ≤ B := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨b, hb⟩ := σ.exists_norm_retainedKernel_le ℓ q
  obtain ⟨b', hb'⟩ := (ℓ.step q.choice hLR).exists_norm_retainedHistoryFactor_le c.cubeTest
    c.historyTests.𝔱 a
  refine ⟨b * (b' * B), fun ω ↦ hb _ _ (fun ω' ↦ ?_) _⟩
  rw [norm_mul]
  exact mul_le_mul (hb' _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb' ω'))

variable {σ hLR a}
  {p : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) → Prop}
  {h : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) →
    MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ}

/-- **The pullback of a test through the step is a test** (Supplement
`prop:ensemble-operation`(ii)): it is Borel and bounded at each key. -/
theorem isKeyTest_obsKernel (hh : TermExpansion.IsKeyTest h) :
    TermExpansion.IsKeyTest (σ.obsKernel hLR a p h) := by
  classical
  intro j
  choose B hB using fun q : j.1.StepTermIndex hk ↦
    σ.exists_norm_termObsKernel_le hLR a j.1 q (hh (MarkedDensity.stepKey hLR j q)).2
  refine ⟨Finset.measurable_fun_sum _ fun q _ ↦ ?_, ∑ q, |B q|, fun ω ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)⟩
  · split_ifs
    · exact σ.measurable_termObsKernel hLR a j.1 q (hh _).1
    · exact measurable_const
  · split_ifs
    · exact (hB q ω).trans (le_abs_self _)
    · simp

/-- If a test does not read the pending family, neither does its pullback through the step
([WL] `sec:old-regions`). -/
theorem obsKernel_congr (hab : ∀ j ω a b, h j (ω, a) = h j (ω, b)) (j ω a' b') :
    σ.obsKernel hLR a p h j (ω, a') = σ.obsKernel hLR a p h j (ω, b') := by
  unfold obsKernel termObsKernel Label.stepObs
  simp only [fun j ω ↦ hab j ω a' b']

end Test

/-! ### The identity at one old term -/

section Identity

variable {s : MarkedDensity C G n hk.le} {σ : s.density.StepData c hk} {δ : ℕ → ℝ}
  {form : ∀ i, (s.density.term i).ComponentForm}
  {A : ∀ i, (s.density.term i).Field → PendingFamily G C} {i : s.density.Index}
  {W : ∀ i, (s.density.term i).Field → ℂ}

/-- Where the integrand of the old term does not vanish, the pullback through one index at the
observables of the term is the kernel of the step at its retained state (Core `def:density`(i)). -/
theorem ae_termObsKernel_routeObsWith_eq (σ : s.density.StepData c hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (A : ∀ i, (s.density.term i).Field → PendingFamily G C)
    (hb : (s.density.term i).BackgroundHasData c.hr) (ha : (s.density.term i).HasAveragedData c.hr)
    (q : (s.density.term i).label.StepTermIndex hk)
    (h : MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ) :
    ∀ᵐ x ∂(s.density.term i).toExpansionTerm.weighted,
      σ.termObsKernel hLR a (s.density.term i).label q h (s.routeObsWith A i x) =
        σ.factorKernel hLR a (s.density.term i).label q (fun ω' ↦
          h (((s.density.term i).label.step q.choice hLR).stepObs c.cubeTest c.historyTests.𝔱
            (ω', ((s.density.term i).fluct x, A i x)))) ((s.density.term i).retainedState x) :=
  ExpansionTerm.ae_weighted_of_integrand_ne_zero fun _ hx ↦
    congrArg (σ.factorKernel hLR a _ q _) (s.stateOfObs_routeObs i hb ha hx)

/-- **One fresh term** (Core `lem:step-term`, [WL] `eq:carried-step`): the integral of a test of its
observables against the loop which the step carries is the integral of the old loop against the
pullback of the test through the index of the term. -/
theorem IsConstruction.integral_stepOpt (hσ : σ.IsConstruction δ form) (hF : σ.FactorHyp)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (hpos : s.density.toDensityExpansion.IsPositive) (hs : (form i).StateLocal)
    (hh : (s.density.term i).HasHistorySupport c)
    (hint : Integrable (s.density.term i).integrand (s.density.term i).measure)
    (hb : (s.density.term i).BackgroundHasData c.hr) (ha : (s.density.term i).HasAveragedData c.hr)
    (hpend : ∀ i, (s.density.term i).HasTrivialPending) (hA : Measurable (A i))
    (hAl : (form i).PendingLocal (A i)) (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    (q : (s.density.term i).label.StepTermIndex hk)
    {h : MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ} (hm : Measurable h)
    (hhb : ∃ B, ∀ ω, ‖h ω‖ ≤ B) :
    ∫ y, h ((s.stepOpt a (some σ)).routeObsWith (stepOptPending A (some σ)) ⟨i, q⟩ y) *
        stepOptFactor W (some σ) ⟨i, q⟩ y
        ∂((s.stepOpt a (some σ)).density.term ⟨i, q⟩).toExpansionTerm.weighted =
      ∫ x, σ.termObsKernel hLR a (s.density.term i).label q h (s.routeObsWith A i x) * W i x
        ∂(s.density.term i).toExpansionTerm.weighted := by
  -- The record and the pending family are constant on the fibres of the component form.
  have hloc : ∀ x y, ((form i).split x).2 = ((form i).split y).2 →
      ((s.density.term i).fluct x, A i x) = ((s.density.term i).fluct y, A i y) := fun x y hxy ↦
    Prod.ext (hs.fluct_eq x y hxy) (hAl.eq_of_split_eq hxy)
  have key := hσ.integral_stepFactor_retainedKernel hF hpos i hs hh hint a q hW hWb
    ((s.density.term i).measurable_fluct.prodMk hA) hloc
    (hm.comp (Label.measurable_stepObs ((s.density.term i).label.step q.choice hLR) c.cubeTest
      c.historyTests.𝔱)) (hhb.imp fun _ hB _ ↦ hB _)
  refine (integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans (key.trans (integral_congr_ae
    ((ae_termObsKernel_routeObsWith_eq σ hLR a A hb ha q h).mono fun x hx ↦ ?_)))
  · exact congrArg (h · * stepFactor W σ ⟨i, q⟩ y) (s.routeObsWith_stepOpt σ hLR a A hpend i q y)
  · exact congrArg (· * W i x) hx.symm

/-- The integral of the pullback of a test is the sum of the integrals over the indices of the step
(Core `thm:step-density`). -/
theorem integral_obsKernel_mul (σ : s.density.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    (a : ℝ) [IsFiniteMeasure (s.density.term i).toExpansionTerm.weighted] (hA : Measurable (A i))
    (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    (p : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) → Prop)
    [DecidablePred p]
    {h : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) →
      MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ}
    (hh : TermExpansion.IsKeyTest h) :
    ∫ x, σ.obsKernel hLR a p h (s.key i) (s.routeObsWith A i x) * W i x
        ∂(s.density.term i).toExpansionTerm.weighted =
      ∑ q : (s.density.term i).label.StepTermIndex hk,
        if p (MarkedDensity.stepKey hLR (s.key i) q) then
          ∫ x, σ.termObsKernel hLR a (s.density.term i).label q
              (h (MarkedDensity.stepKey hLR (s.key i) q)) (s.routeObsWith A i x) * W i x
            ∂(s.density.term i).toExpansionTerm.weighted
        else 0 := by
  have hobs : Measurable (s.routeObsWith A i) := (s.measurable_routeObs i).prodMk hA
  simp only [obsKernel, Finset.sum_mul]
  refine (integral_finsetSum _ fun q _ ↦ ?_).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
  · obtain ⟨B, hB⟩ := σ.exists_norm_termObsKernel_le hLR a (s.density.term i).label q
      (hh (MarkedDensity.stepKey hLR (s.key i) q)).2
    obtain ⟨b, hb⟩ := hWb
    split_ifs
    · exact (Integrable.of_bound ((σ.measurable_termObsKernel hLR a _ q (hh _).1).comp
        hobs).aestronglyMeasurable B (ae_of_all _ fun y ↦ hB _)).mul_bdd hW.aestronglyMeasurable
          (ae_of_all _ hb)
    · simp
  · split_ifs
    · rfl
    · simp

/-- **The step pulls a test of the observables back through one old term** (Supplement
`prop:ensemble-operation`(ii), [WL] `eq:carried-step`, Core `thm:step-density`, `lem:step-gluing`):
sum over the fresh terms made from the term `i`, with key in `p`, the integrals of `h` against the
carried loop. The sum is the integral of `W i` against the pullback `obsKernel` of `h` at the key
and the observables of `i`.

The hypotheses on the old term are proved along a history
(`TubeSetting.exists_routePullback_freshLoop_pending`). -/
theorem IsConstruction.finsum_integral_stepOpt (hσ : σ.IsConstruction δ form) (hF : σ.FactorHyp)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (hpos : s.density.toDensityExpansion.IsPositive) (hs : (form i).StateLocal)
    (hh : (s.density.term i).HasHistorySupport c)
    (hint : Integrable (s.density.term i).integrand (s.density.term i).measure)
    (hb : (s.density.term i).BackgroundHasData c.hr) (ha : (s.density.term i).HasAveragedData c.hr)
    (hpend : ∀ i, (s.density.term i).HasTrivialPending) (hA : Measurable (A i))
    (hAl : (form i).PendingLocal (A i)) (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b)
    (p : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) → Prop)
    {h : Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) →
      MarkedDensity.RouteObs C G (n + 1) × PendingFamily G C → ℂ}
    (hp : TermExpansion.IsKeyTest h) {o : Option (s.density.StepData c hk)} (ho : o = some σ) :
    ∑ᶠ q : {q // stepOptParent (σ := o) q = i ∧ p ((s.stepOpt a o).key q)},
        ∫ y, h ((s.stepOpt a o).key q.1)
            ((s.stepOpt a o).routeObsWith (stepOptPending A o) q.1 y) * stepOptFactor W o q.1 y
          ∂((s.stepOpt a o).density.term q.1).toExpansionTerm.weighted =
      ∫ y, σ.obsKernel hLR a p h (s.key i) (s.routeObsWith A i y) * W i y
        ∂(s.density.term i).toExpansionTerm.weighted := by
  classical
  subst ho
  have : IsFiniteMeasure (s.density.term i).toExpansionTerm.weighted :=
    ExpansionTerm.isFiniteMeasure_weighted _ ((hpos i).integrable_iff.1 hint)
  rw [integral_obsKernel_mul σ hLR a hA hW hWb p hp, ← finsum_eq_sum_of_fintype]
  -- The fresh terms made from `i` are the pairs `⟨i, q⟩`.
  refine (finsum_sigma_fst_eq (κ := fun i ↦ (s.density.term i).label.StepTermIndex hk) i
    (fun q ↦ p ((s.stepOpt a (some σ)).key q)) fun q ↦
      ∫ y, h ((s.stepOpt a (some σ)).key q)
          ((s.stepOpt a (some σ)).routeObsWith (stepOptPending A (some σ)) q y) *
            stepOptFactor W (some σ) q y
        ∂((s.stepOpt a (some σ)).density.term q).toExpansionTerm.weighted).trans ?_
  refine (finsum_subtype_eq_finsum_cond (f := fun q ↦
    ∫ y, h ((s.stepOpt a (some σ)).key ⟨i, q⟩)
        ((s.stepOpt a (some σ)).routeObsWith (stepOptPending A (some σ)) ⟨i, q⟩ y) *
          stepOptFactor W (some σ) ⟨i, q⟩ y
      ∂((s.stepOpt a (some σ)).density.term ⟨i, q⟩).toExpansionTerm.weighted)
    fun q ↦ p ((s.stepOpt a (some σ)).key ⟨i, q⟩)).trans (finsum_congr fun q ↦ ?_)
  rw [finsum_eq_if]
  exact ite_congr rfl (fun _ ↦ hσ.integral_stepOpt hF hLR a hpos hs hh hint hb ha hpend hA hAl hW
    hWb q (hp _).1 (hp _).2) fun _ ↦ rfl

end Identity

end Density.StepData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The step of one old term pulls tests back to key tests** ([WL] `sec:assembly`, Supplement
`prop:ensemble-operation`(ii); Core `lem:step-term`, `thm:step-density` and `lem:step-gluing`).

Fix a predicate `p` on the keys and a test `h` at the order `n + 1`. For each term `i` of `ϱ^h_n`,
sum over its fresh children with key in `p` the integrals of `h` against the loop which the step
carries. The sum is the integral of `W i` against `g` at the key and the observables of `i`. The
test `g` depends on neither `W` nor `i`.

The observables are the block field, the background, the outer field, the pending value stored in
the state and the pending family of the relic regions (`pendingReading`, `freshPending`), which the
insertions of bound groups read ([WL] `sec:old-regions`). If `h` does not read the family, neither
does `g`. The step keeps the relic regions and carries both pending values at its base point.

The test `g` is `Density.StepData.obsKernel` for the step data of the run. Integrating over the
fresh fields at a fixed old field leaves a kernel at the retained state of the old term, which its
observables determine, so the step setting and the component form do not enter otherwise. -/
theorem exists_routePullback_freshLoop_pending (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hreg : S.HasRegularHistories 𝔇) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (p : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → Prop)
    (h : (Label S.cubeSystem (n + 1) × (S.cubeSystem.HistorySlot (n + 1) hn →
      Density.HistoryMark)) → MarkedDensity.RouteObs S.cubeSystem G (n + 1) ×
        PendingFamily G S.cubeSystem → ℂ)
    (hh : TermExpansion.IsKeyTest h) :
    ∃ g : (Label S.cubeSystem n × (S.cubeSystem.HistorySlot n hn.le → Density.HistoryMark)) →
        MarkedDensity.RouteObs S.cubeSystem G n × PendingFamily G S.cubeSystem → ℂ,
      TermExpansion.IsKeyTest g ∧
      ((∀ j ω a b, h j (ω, a) = h j (ω, b)) → ∀ j ω a b, g j (ω, a) = g j (ω, b)) ∧
      ∀ W, (S.markedHistory 𝔇 β x n hn.le).density.toDensityExpansion.toTermExpansion.IsBoundedLoop
          W → ∀ i,
        ∑ᶠ q : {q // S.freshParent 𝔇 β x n hn q = i ∧ p ((S.markedFresh 𝔇 β x n hn).key q)},
            ∫ y, h ((S.markedFresh 𝔇 β x n hn).key q.1)
                ((S.markedFresh 𝔇 β x n hn).routeObsWith (S.freshPending 𝔇 β x n hn) q.1 y) *
              S.freshLoop 𝔇 β x n hn W q.1 y
              ∂((S.markedFresh 𝔇 β x n hn).density.term q.1).toExpansionTerm.weighted =
          ∫ y, g ((S.markedHistory 𝔇 β x n hn.le).key i)
              ((S.markedHistory 𝔇 β x n hn.le).routeObsWith
                (S.pendingReading 𝔇 β x n hn.le) i y) * W i y
            ∂((S.markedHistory 𝔇 β x n hn.le).density.term i).toExpansionTerm.weighted := by
  have hnumn := hnum n le_rfl
  have hnumlt : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j :=
    fun j hj ↦ hnum j hj.le
  obtain ⟨σ, -, hσ⟩ := Density.constructionStepData_eq_some
    (S.exists_isConstruction_historyDensity 𝔇 β x hR hn hnumn)
  have hmem : 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn = some σ := hσ
  have hLR : 27 < 8 * S.cubeSystem.L * S.cubeSystem.R (n + 1) :=
    hnumn.stepIdentityHyp.choose_spec.numbers.lt_eight_mul_L_mul_R
  refine ⟨σ.obsKernel hLR (historyCoeff β x n) p h, Density.StepData.isKeyTest_obsKernel hh,
    fun hab ↦ Density.StepData.obsKernel_congr hab, fun W hW i ↦ ?_⟩
  exact (𝔇.isConstruction_of_mem_stepData hmem).2.2.finsum_integral_stepOpt
    (s := S.markedHistory 𝔇 β x n hn.le)
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hmem) hLR (historyCoeff β x n)
    (S.isPositive_historyDensity 𝔇 β x n hn.le)
    (S.stateLocal_historyForm 𝔇 β x n hn.le i)
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le hnumlt i)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le hnumlt i)
    (S.backgroundHasData_historyDensity_of_lt 𝔇 β x hR hop hx hreg hn hnum i)
    (𝔇.hasAveragedData_run _ _ (Density.hasAveragedData_initial _ _) n hn.le i)
    (S.hasTrivialPending_historyDensity 𝔇 β x n hn.le)
    (S.measurable_pendingReading 𝔇 β x n hn.le i)
    (S.pendingLocal_pendingReading 𝔇 β x n hn.le i) (hW.1 i) (hW.2.imp fun _ hB ↦ hB i) p hh hmem

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
