module

public import CoreLean.WilsonLoop.Core.StepDensitySplit
public import CoreLean.WilsonLoop.Core.StepRegionSupport
public import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
public import CoreLean.WilsonLoop.Proof.CoreRunMass
public import CoreLean.WilsonLoop.Proof.HistoryRegularRun
public import CoreLean.WilsonLoop.Proof.RouteTransportTerms
public import CoreLean.WilsonLoop.Proof.StepLabelKernel
public import CoreLean.WilsonLoop.Proof.StepSettingIndependence
public import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun

/-!
# The step keeps equal laws of the retained states — Core `lem:step-term`, `thm:step-density`

A history and a run of Core `thm:inductive` with the same history numbers have densities whose terms
are compared key by key: a key is a label with the marks of a term. If the retained states
(`CoreTerm.retainedState`) of the two densities of order `n` have the same law, so have those of the
two fresh densities of order `n + 1`. One kernel for each label serves both densities.

The step of the Core states its identity for functions of the block field only. The comparison needs
it for functions of the retained state, which is the named hypothesis
`StepFrame.HasRetainedStepIdentity`.

## Main definitions

* `StepFrame.HasRetainedStepIdentity`: the identity of a step for functions of the retained state.
* `TermExpansion.IsSplitByKernel`: each term of an expansion splits into terms of a second one, and
  the integrals over the parts are integrals of a kernel over the term.

## Main statements

* `TermExpansion.SameKeyLaw.of_isSplitByKernel`: a common kernel carries equal laws to the parts.
* `CoreTerm.exists_setting_recordedStepTerm_eq`: the setting of a step for other density constants
  with the same history numbers and minimiser.
* `CoreTerm.integral_recordedStepTerm_eq_of_sites_eq`: the numbers of `lem:old-tests` and the number
  `ε̂` of the setting do not change the integrals of a new term.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.sameRetainedLaw_fresh`: the step of the induction.

## Implementation notes

* The identity is asked for each old term and each index `(Ω_{n+1}, 𝖱, Λ_{n+1})` at some setting
  of Core `thm:step-identity` with the supports of the construction, the coupling `g_n` and the
  threshold `K₁ ϑ_n`. The setting may have numbers `O` and `ε̂` other than those of the history.
* The change of `ε̂` needs the old data regular at the smaller of the two. Core `lem:old-tests`(i)
  gives this at order `0`, and the histories of the term at positive orders
  (`TubeSetting.HasRegularHistories`).
* The kernel is that of the step data of one density which has the terms of both densities, so that
  every label in question occurs in it (`Density.StepData.retainedKernel`).

## References

* Core `lem:step-term`, `thm:step-density`, `lem:step-gluing`, `lem:old-tests`, `thm:inductive`,
  `prop:history-regular`. [WL] `def:construction`, `eq:history-factor`, `thm:densities`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid HistoryTests

/-! ### The sum over the parts with a key -/

namespace TermExpansion

variable {V V' U U' κ κ₁ Ω Ω₁ : Type*} [MeasurableSpace V] [MeasurableSpace V'] [MeasurableSpace U]
  [MeasurableSpace U'] [MeasurableSpace Ω] [MeasurableSpace Ω₁]

/-- **The terms of `𝔉` are the parts of the terms of `𝔈`, by a kernel** (Core `lem:step-gluing`,
`thm:step-density`): every term of `𝔉` belongs to a term `i` of `𝔈` and an index `q` of a part,
which depends on the key of `i`; its key is `m (k i) q`; and the integral of a bounded Borel test of
its observables, summed over the terms of `𝔉` at `(i, q)`, is the integral of `T (k i) q` of the
test over the term `i`. -/
def IsSplitByKernel (𝔈 : TermExpansion V) (k : 𝔈.Index → κ) (obs : ∀ i, (𝔈.term i).Field → Ω)
    (𝔉 : TermExpansion U) (l : 𝔉.Index → κ₁) (o : ∀ i, (𝔉.term i).Field → Ω₁) {Q : κ → Type*}
    (m : ∀ j, Q j → κ₁) (T : ∀ j, Q j → (Ω₁ → ℂ) → Ω → ℂ) : Prop :=
  ∃ π : 𝔉.Index → Σ i, Q (k i), (∀ i', l i' = m _ (π i').2) ∧
    ∀ i q (g : Ω₁ → ℂ), Measurable g → (∃ B, ∀ ω, ‖g ω‖ ≤ B) →
      ∑ᶠ i' : {i' // π i' = ⟨i, q⟩}, ∫ y, g (o i'.1 y) ∂(𝔉.term i'.1).weighted =
        ∫ y, T (k i) q g (obs i y) ∂(𝔈.term i).weighted

variable {𝔈 : TermExpansion V} {k : 𝔈.Index → κ} {obs : ∀ i, (𝔈.term i).Field → Ω}
  {𝔈' : TermExpansion V'} {k' : 𝔈'.Index → κ} {obs' : ∀ i, (𝔈'.term i).Field → Ω}
  {𝔉 : TermExpansion U} {l : 𝔉.Index → κ₁} {o : ∀ i, (𝔉.term i).Field → Ω₁}
  {𝔉' : TermExpansion U'} {l' : 𝔉'.Index → κ₁} {o' : ∀ i, (𝔉'.term i).Field → Ω₁}
  {Q : κ → Type*} {m : ∀ j, Q j → κ₁} {T : ∀ j, Q j → (Ω₁ → ℂ) → Ω → ℂ}

open scoped Classical in
/-- The pullback of a test along the parts: the kernels of the test at the keys of the parts that
satisfy `p`, summed over the parts (Core `lem:step-gluing`). -/
def kernelPullback (m : ∀ j, Q j → κ₁) (T : ∀ j, Q j → (Ω₁ → ℂ) → Ω → ℂ) (p : κ₁ → Prop)
    (h : κ₁ → Ω₁ → ℂ) (j : κ) (ω : Ω) : ℂ :=
  ∑ᶠ q, if p (m j q) then T j q (h (m j q)) ω else 0

variable [∀ j, Finite (Q j)]

/-- The pullback of a test is a test, if the kernels are (Core `lem:step-gluing`). -/
theorem isKeyTest_kernelPullback
    (hT : ∀ j q g, Measurable g → (∃ B, ∀ ω, ‖g ω‖ ≤ B) →
      Measurable (T j q g) ∧ ∃ B, ∀ ω, ‖T j q g ω‖ ≤ B)
    (p : κ₁ → Prop) {h : κ₁ → Ω₁ → ℂ} (hh : IsKeyTest h) :
    IsKeyTest (kernelPullback m T p h) := by
  classical
  intro j
  have := Fintype.ofFinite (Q j)
  choose hm B hB using fun q ↦ hT j q _ (hh (m j q)).1 (hh (m j q)).2
  have he : kernelPullback m T p h j =
      fun ω ↦ ∑ q, if p (m j q) then T j q (h (m j q)) ω else 0 :=
    funext fun _ ↦ finsum_eq_sum_of_fintype _
  rw [he]
  refine ⟨Finset.measurable_fun_sum _ fun q _ ↦ ?_, ∑ q, |B q|, fun ω ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)⟩
  · by_cases hp : p (m j q)
    · simpa only [hp, ite_true] using hm q
    · simp only [hp, ite_false, measurable_const]
  · split_ifs
    · exact (hB q ω).trans (le_abs_self _)
    · simp

/-- **The sum over the parts with a key** (Core `lem:step-gluing`, `thm:step-density`): the tested
integrals over the parts are those of the pullback over the terms which are split. -/
theorem IsSplitByKernel.keyIntegral_eq (hs : 𝔈.IsSplitByKernel k obs 𝔉 l o m T)
    [Finite 𝔈.Index] [Finite 𝔉.Index] (hfin : 𝔈.totalMass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    (hT : ∀ j q g, Measurable g → (∃ B, ∀ ω, ‖g ω‖ ≤ B) →
      Measurable (T j q g) ∧ ∃ B, ∀ ω, ‖T j q g ω‖ ≤ B)
    (p : κ₁ → Prop) {h : κ₁ → Ω₁ → ℂ} (hh : IsKeyTest h) :
    𝔉.keyIntegral l o (fun _ _ ↦ 1) p h =
      𝔈.keyIntegral k obs (fun _ _ ↦ 1) (fun _ ↦ True) (kernelPullback m T p h) := by
  classical
  obtain ⟨π, hl, hπ⟩ := hs
  have := Fintype.ofFinite 𝔈.Index
  have := Fintype.ofFinite 𝔉.Index
  have (j : κ) := Fintype.ofFinite (Q j)
  have hfm (i) : IsFiniteMeasure (𝔈.term i).weighted :=
    ExpansionTerm.isFiniteMeasure_weighted _ (𝔈.mass_ne_top hfin i)
  let J (i' : 𝔉.Index) (g : Ω₁ → ℂ) : ℂ := ∫ y, g (o i' y) ∂(𝔉.term i').weighted
  have hterm (i q) : ∑ i' with π i' = ⟨i, q⟩, (if p (l i') then J i' (h (l i')) else 0) =
      ∫ y, (if p (m (k i) q) then T (k i) q (h (m (k i) q)) (obs i y) else 0)
        ∂(𝔈.term i).weighted := by
    have hkey (i') (hi' : π i' = ⟨i, q⟩) : l i' = m (k i) q := by rw [hl, hi']
    rw [Finset.sum_congr rfl (g := fun i' ↦ if p (m (k i) q) then J i' (h (m (k i) q)) else 0)
      fun i' hi' ↦ by rw [hkey i' (Finset.mem_filter.1 hi').2]]
    split_ifs
    · rw [← hπ i q _ (hh _).1 (hh _).2, finsum_eq_sum_of_fintype]
      exact Finset.sum_subtype _ (fun _ ↦ by simp) _
    · simp
  rw [keyIntegral_eq_finsum, keyIntegral_eq_finsum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  simp only [mul_one, ite_true]
  calc ∑ i', (if p (l i') then J i' (h (l i')) else 0)
      = ∑ s : Σ i, Q (k i), ∑ i' with π i' = s, (if p (l i') then J i' (h (l i')) else 0) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ i, ∑ q, ∫ y, (if p (m (k i) q) then T (k i) q (h (m (k i) q)) (obs i y) else 0)
          ∂(𝔈.term i).weighted := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm i q
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
        simp only [kernelPullback, finsum_eq_sum_of_fintype]
        refine (integral_finsetSum _ fun q _ ↦ ?_).symm
        obtain ⟨hm, B, hB⟩ := hT (k i) q _ (hh (m (k i) q)).1 (hh (m (k i) q)).2
        split_ifs
        · exact Integrable.of_bound (hm.comp (hobs i)).aestronglyMeasurable B
            (ae_of_all _ fun y ↦ hB _)
        · exact integrable_zero _ _ _

/-- **A common kernel carries equal laws to the parts** (Core `lem:step-gluing`,
`thm:step-density`): if the terms of two expansions with the same law are split by the same kernels
with the same keys, the parts have the same law. -/
theorem SameKeyLaw.of_isSplitByKernel
    (e : 𝔈.SameKeyLaw k obs (fun _ _ ↦ 1) 𝔈' k' obs' fun _ _ ↦ 1)
    (hs : 𝔈.IsSplitByKernel k obs 𝔉 l o m T) (hs' : 𝔈'.IsSplitByKernel k' obs' 𝔉' l' o' m T)
    [Finite 𝔈.Index] [Finite 𝔉.Index] [Finite 𝔈'.Index] [Finite 𝔉'.Index]
    (hfin : 𝔈.totalMass ≠ ∞) (hfin' : 𝔈'.totalMass ≠ ∞) (hobs : ∀ i, Measurable (obs i))
    (hobs' : ∀ i, Measurable (obs' i))
    (hT : ∀ j q g, Measurable g → (∃ B, ∀ ω, ‖g ω‖ ≤ B) →
      Measurable (T j q g) ∧ ∃ B, ∀ ω, ‖T j q g ω‖ ≤ B) :
    𝔉.SameKeyLaw l o (fun _ _ ↦ 1) 𝔉' l' o' fun _ _ ↦ 1 :=
  e.of_kernel (kernelPullback m T) (fun p _ hh ↦ isKeyTest_kernelPullback hT p hh)
    (fun p _ hh ↦ hs.keyIntegral_eq hfin hobs hT p hh)
    fun p _ hh ↦ hs'.keyIntegral_eq hfin' hobs' hT p hh

end TermExpansion

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {hk : n < C.k}

/-! ### Two settings of one old term -/

/-- The supports with which the Core forms the setting of a step (`Label.regionSupport`, in
`StepWorld.exists_splitSetting`) have the sites of those of a history (`Label.stepSupport`): `Ω₁^∼`
at order `0`, and `W⁺` at positive orders (Core `thm:step-identity`, `lem:step-term`). -/
theorem Label.regionSupport_sites_eq_stepSupport (ℓ : Label C n)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) {eM₁ R₂ : ℕ} (heM₁ : eM₁ ≤ C.mT + C.k) (h₁ : eM₁ ≤ C.eM)
    (h₂ : R₂ * C.L ^ eM₁ ≤ C.M) (Ω : ℓ.newRegions hk) :
    (ℓ.regionSupport hLR heM₁ h₁ h₂ Ω).sites = ℓ.stepSupport Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ℓ.regionSupport_sites_zero rfl, ℓ.stepSupport_zero]
  · rw [ℓ.regionSupport_sites_pos hn.ne', ℓ.stepSupport_of_one_le hn]

namespace CoreTerm

variable {t : CoreTerm C G n} {c d : DensityConstants C G} {f : t.ComponentForm}
  {O O' : OldTestsConstants}

/-- **The setting of a step for other density constants** (Core `thm:step-identity`, `def:history`,
`thm:minimiser`): a setting for the constants `c` is one for constants `d` with the same history
numbers and minimiser, with the same supports, coupling and number `ε̂`, the
hypotheses with which the step carries a factor pass to it, and the new terms are equal. -/
theorem exists_setting_recordedStepTerm_eq (hc : c.historyNumbers = d.historyNumbers)
    (hK : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨d.r, d.minimiser⟩)
    (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
    (hT : T.HasReferenceFamilies) :
    ∃ (T' : d.historyTests.StepIdentitySetting O d.minimiser d.hr d.hG d.eMc t.label hk)
      (hT' : T'.HasReferenceFamilies), (∀ U, (T'.W U).sites = (T.W U).sites) ∧ T'.g = T.g ∧
        T'.ε = T.ε ∧ (t.StepFactorHyp c T → t.StepFactorHyp d T') ∧
        ∀ (f : t.ComponentForm) (q : t.label.StepTermIndex hk) (t' : ℝ≥0∞),
          t.recordedStepTerm c f T hT q t' = t.recordedStepTerm d f T' hT' q t' := by
  have he : c.eMc = d.eMc := congrArg (fun H ↦ H.toHistoryTests.cubeTest.eMc) hc
  have ht : c.historyTests = d.historyTests := congrArg HistoryNumbers.toHistoryTests hc
  cases c
  cases d
  dsimp only at hK he
  cases hK
  subst_vars
  simp only [DensityConstants.historyTests, HistoryTests.mk.injEq] at ht
  obtain ⟨-, hκ, hε', hϑ, h𝔱⟩ := ht
  subst_vars
  exact ⟨T, hT, fun _ ↦ rfl, rfl, rfl,
    fun h ↦ ⟨h.bounded, h.boundaryChange, h.boundaryHull_subset, h.ϑ_le⟩, fun _ _ _ ↦ rfl⟩

/-- The integrand of a new term with the factor of a history is the integrand times a function of
the retained state (Core `thm:step-density`, [WL] `eq:history-factor`). -/
theorem integrand_mulFactor_recordedStepTerm
    {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    {hT : T.HasReferenceFamilies} {q : t.label.StepTermIndex hk} {t' : ℝ≥0∞} (a : ℝ)
    (y : (t.recordedStepTerm c f T hT q t').Field) :
    ((t.recordedStepTerm c f T hT q t').mulFactor a).integrand y =
      (t.recordedStepTerm c f T hT q t').integrand y *
        (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a
          ((t.recordedStepTerm c f T hT q t').retainedState y) := by
  rw [integrand_mulFactor, historyFactor_recordedStepTerm]

/-- The hypotheses with which the step carries a factor hold at the supports of the construction,
for numbers that satisfy those of `prop:boundary-change` (Core `lem:step-term`). -/
theorem stepFactorHyp_of_sites_eq_stepSupport
    {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    (hb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M) (hW : ∀ Ω, (T.W Ω).sites = t.label.stepSupport Ω)
    (hB : ∃ B : BoundaryChangeConstants,
      c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B ∧
        c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) :
    t.StepFactorHyp c T where
  bounded := hb
  boundaryChange := hB
  boundaryHull_subset Ω := by
    rw [T.containsBoundaryHull_iff, hW]
    exact t.label.boundaryHull_subset_stepSupport Ω
  ϑ_le := hϑ

/-- **The old data are regular where the tests of the step pass, at the numbers of the
construction** (Core `prop:history-regular`(i), `lem:old-tests`(i), `thm:step-identity`): on the
supports of the construction, for `ε̂ ≥ δ_n`. At order `0` the tests of the step give it, and at
positive orders the history of the data. -/
theorem IsDensityTerm.dataRegularAtStep {D : DensityCouplings N C} {Sp : DensitySpaces N C}
    (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal) {δ : ℕ → ℝ}
    (h : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
    (hW : ∀ Ω, (T.W Ω).sites = t.label.stepSupport Ω) (hε : δ n ≤ T.ε) :
    t.DataRegularAtStep c (fun U ↦ (T.W U).sites) (c.historyTests.newDataConstant T.ε) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · refine dataRegularAtStep_of_order_zero h0 T fun U ↦ ?_
    subst h0
    exact ((hW U).trans (t.label.stepSupport_zero U)).subset
  · have hp := T.oldTestsParams default
    exact ((ht.dataRegular hf h hn hδ).mono (hε.trans (c.historyTests.self_le_newDataConstant
      T.hyp.numbers.κs_pos.le (hp.pos T.hyp.numbers).le))).atStep fun Ω ↦
        (hW Ω).trans_subset (t.label.stepSupport_subset_supportPlus Ω)

section Settings

variable {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
  {T' : c.historyTests.StepIdentitySetting O' c.minimiser c.hr c.hG c.eMc t.label hk}
  (hT : T.HasReferenceFamilies) (hT' : T'.HasReferenceFamilies)

/-- **The numbers of `lem:old-tests` and the number `ε̂` do not change the integrals of a new term**
(Core `lem:step-term`, `lem:old-tests`): for two settings with the same supports and coupling, at
which the old data are regular where the tests of the step pass, the new terms with the factor of a
history have the same integrals against every function of the retained state. -/
theorem integral_recordedStepTerm_eq_of_sites_eq (h : t.StepFactorHyp c T)
    (h' : t.StepFactorHyp c T') (hW : ∀ U, (T.W U).sites = (T'.W U).sites) (hg : T.g = T'.g)
    {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    (hf : f.StateLocal)
    (hreg : t.DataRegularAtStep c (fun U ↦ (T.W U).sites) (c.historyTests.newDataConstant T.ε))
    (hreg' : t.DataRegularAtStep c (fun U ↦ (T'.W U).sites) (c.historyTests.newDataConstant T'.ε))
    (q : t.label.StepTermIndex hk) (t' : ℝ≥0∞) (a : ℝ) (g : RetainedSpace N C G (n + 1) → ℂ) :
    ∫ y, ((t.recordedStepTerm c f T hT q t').mulFactor a).integrand y *
        g ((t.recordedStepTerm c f T hT q t').retainedState y)
        ∂(t.recordedStepTerm c f T hT q t').measure =
      ∫ y, ((t.recordedStepTerm c f T' hT' q t').mulFactor a).integrand y *
        g ((t.recordedStepTerm c f T' hT' q t').retainedState y)
        ∂(t.recordedStepTerm c f T' hT' q t').measure := by
  have hW' : T.W = T'.W := funext fun U ↦ DomainSeq.Support.ext (hW U)
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  obtain ⟨B', hB', hN'⟩ := h'.boundaryChange
  have ho := (T.containsBoundaryHull_iff_stepOuter_subset q.region).1
    (h.boundaryHull_subset q.region)
  have key (y : t.stepTermField c f T q.region q.R q.newΛ) :
      (t.recordedStepTerm c f T hT q t').integrand y =
        (t.recordedStepTerm c f T' hT' q t').integrand y := by
    refine (integrand_newStepTerm_of_measurable (h.measurable hT q.region q.R q.newΛ) y).trans
      (Eq.trans ?_ (integrand_newStepTerm_of_measurable
        (h'.measurable hT' q.region q.R q.newΛ) y).symm)
    rcases le_total T.ε T'.ε with hε | hε
    · exact stepTermIntegrand_eq_of_oldTests_of_ε_le hT hT' hW' hg hB hB' hN hN' ho q.R_subset
        h.ϑ_le h'.ϑ_le hε ht hf hreg y
    · exact (stepTermIntegrand_eq_of_oldTests_of_ε_le hT' hT hW'.symm hg.symm hB' hB hN' hN
        (hW' ▸ ho) q.R_subset h'.ϑ_le h.ϑ_le hε ht hf hreg' y).symm
  have hst (y : t.stepTermField c f T q.region q.R q.newΛ) :
      (t.recordedStepTerm c f T hT q t').retainedState y =
        (t.recordedStepTerm c f T' hT' q t').retainedState y :=
    (retainedState_recordedStepTerm y).trans (retainedState_recordedStepTerm (T := T') y).symm
  have hμ : (t.recordedStepTerm c f T hT q t').measure =
      (t.recordedStepTerm c f T' hT' q t').measure := rfl
  rw [hμ]
  refine integral_congr_ae (ae_of_all _ fun y ↦ congrArg₂ (· * ·) ?_ (congrArg g (hst y)))
  have e := integrand_mulFactor_recordedStepTerm (hT := hT) (q := q) (t' := t') (f := f) a y
  have e' := integrand_mulFactor_recordedStepTerm (hT := hT') (q := q) (t' := t') (f := f) a y
  rw [e, key y, hst y]
  exact e'.symm

end Settings

end CoreTerm

/-! ### The identity of a step for the retained states -/

namespace IndexedDensity

/-- **The index of a new term determines the old term and the regions** (Core `lem:step-gluing`), if
there are step data for the density. -/
theorem injective_stepIndex (ϱ : IndexedDensity C G n hk.le) {c : DensityConstants C G}
    (σ : ϱ.density.StepData c hk) :
    Function.Injective fun p : Σ i, (ϱ.density.term i).label.StepTermIndex hk ↦
      ϱ.indexing.stepIndex Density.StepMarks.historyMark p.1 p.2 :=
  (ϱ.indexing.step Density.StepMarks.historyMark σ).injective_index

end IndexedDensity

namespace StepFrame

variable {Φ : StepFrame C G} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk}

/-- **The identity of a step for functions of the retained state** (Core `lem:step-term`,
`thm:step-density`, `lem:step-gluing`), a named hypothesis. For each old term `i` and each
`q = (Ω_{n+1}, 𝖱, Λ_{n+1})`, the new terms with the index of `(i, q)` and the single new term of
Core `thm:step-identity` with the factor of `a` have the same integrals against bounded Borel
functions of the retained state: the block field `V_{n+1}`, the live data and the outer variables
on the outer bonds. The new term of `thm:step-identity` is formed at some setting with the
conditions of `lem:step-term` (`IsSplitSetting`), the supports of the construction
(`Label.stepSupport`), the coupling `g_n` and the threshold `K₁ ϑ_n`. The numbers of
`lem:old-tests` and the number `ε̂` of this setting are not prescribed. The Core forms such a
setting for each term of a run (`StepWorld.exists_splitSetting`), on the supports
`Label.regionSupport` with the same sites (`Label.regionSupport_sites_eq_stepSupport`).

The step of the Core (`IsStepOf`) states the identity for functions of the block field `V_{n+1}`
only, and summed over `q`. The proof of `lem:step-term` changes the variables of each region with
the other fields fixed, so it gives the identity above for the cut-off `φ_{n+1} = Label.cutoff`,
which Core `def:density`(i) leaves free. For a run with another cut-off it can fail. Until the step
of the Core records it (issue 112, item 8), it is assumed here. -/
def HasRetainedStepIdentity (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k) (a : ℝ)
    (ϱ : IndexedDensity C G n hk.le) (ϱ' : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ i (q : (ϱ.density.term i).label.StepTermIndex hk),
    ∃ (O : OldTestsConstants) (B : BoundaryChangeConstants)
      (T : Φ.c.historyTests.StepIdentitySetting O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc
        (ϱ.density.term i).label hk)
      (hs : IsSplitSetting Φ.c ϱ.density.couplings (ϱ.form i) T B
        (ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))),
      (∀ Ω, (T.W Ω).sites = (ϱ.density.term i).label.stepSupport Ω) ∧ T.g = Φ.s.g n ∧
      ∀ g : RetainedSpace N C G (n + 1) → ℂ, Measurable g → (∃ b, ∀ ω, ‖g ω‖ ≤ b) →
        ∑ᶠ i' ∈ {i' | ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i q},
            ∫ y, (ϱ'.density.term i').integrand y * g ((ϱ'.density.term i').retainedState y)
              ∂(ϱ'.density.term i').measure =
          ∫ y, (((ϱ.density.term i).recordedStepTerm Φ.c (ϱ.form i) T hs.reference q
                (ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))).mulFactor a).integrand y *
              g (((ϱ.density.term i).recordedStepTerm Φ.c (ϱ.form i) T hs.reference q
                (ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))).retainedState y)
            ∂((ϱ.density.term i).recordedStepTerm Φ.c (ϱ.form i) T hs.reference q
                (ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))).measure

/-- **The new terms of a step at one index, by the kernel of a history** (Core `lem:step-term`,
`thm:step-density`; [WL] `def:construction`): under the identity of the step for the retained
states, the integrals of a test over the new terms with the index of `(i, q)` sum to the integral,
over the old term `i`, of the kernel of step data `σ` of the construction. The data `σ` belong to
constants `c` with the history numbers and the minimiser of the frame, and the label of `i`
occurs in their density. -/
theorem HasRetainedStepIdentity.finsum_integral_eq {a : ℝ}
    (hE : Φ.HasRetainedStepIdentity hk a ϱ ϱ') {w : ℕ} (hϱ : Φ.IsConstructed w ϱ)
    {c : DensityConstants C G} (hc : c.historyNumbers = Φ.c.historyNumbers)
    (hK : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨Φ.c.r, Φ.c.minimiser⟩)
    {ϱ₀ : Density C G n} {σ : ϱ₀.StepData c hk} {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ₀.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (hg₀ : ϱ₀.couplings.coupling n = Φ.s.g n)
    (hthr : σ.threshold = ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))
    (hB : ∃ B : BoundaryChangeConstants,
      c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B ∧
        c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hreg : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n) (i : ϱ.density.Index)
    (h : ∃ i₀, (ϱ₀.term i₀).label = (ϱ.density.term i).label)
    (q : (ϱ.density.term i).label.StepTermIndex hk) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∑ᶠ i' ∈ {i' | ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i q},
        ∫ y, (ϱ'.density.term i').integrand y * g ((ϱ'.density.term i').retainedState y)
          ∂(ϱ'.density.term i').measure =
      ∫ x, (ϱ.density.term i).integrand x * σ.retainedKernel (ϱ.density.term i).label q (fun ω ↦
        ((ϱ.density.term i).label.step q.choice (σ.labelSetting h).1.hLR).retainedHistoryFactor
          c.cubeTest c.historyTests.𝔱 a ω * g ω) ((ϱ.density.term i).retainedState x)
        ∂(ϱ.density.term i).measure := by
  have hH : c.historyTests = Φ.c.historyTests := congrArg HistoryNumbers.toHistoryTests hc
  have hd := hϱ.isStepDensity.isDensity
  have ht := hd.term i
  have hf := hϱ.stateLocal i
  have hχ (x) : (ϱ.density.term i).testFunction c x = (ϱ.density.term i).testFunction Φ.c x := by
    unfold CoreTerm.testFunction
    rw [hH]
  obtain ⟨hW, hgσ, hε⟩ := hσ.labelSetting_spec h
  -- the term carries a factor at the setting of the history
  have hF : (ϱ.density.term i).StepFactorHyp c (σ.labelSetting h).1 := by
    refine CoreTerm.stepFactorHyp_of_sites_eq_stepSupport ?_ hW (hε ▸ hB) hϑ
    obtain ⟨M, hM⟩ := hd.exists_norm_reducedIntegrand_le i
    refine ⟨M, fun x ↦ ?_⟩
    rw [CoreTerm.reducedIntegrand_apply, hχ, ← CoreTerm.reducedIntegrand_apply]
    exact hM x
  have hh : (ϱ.density.term i).HasHistorySupport c := fun x hx ↦ by
    rw [hχ]
    exact ht.hasHistorySupport x hx
  -- the setting of the history for the constants of the frame
  obtain ⟨T', hT', hW', hg', hε', hF', hT⟩ := CoreTerm.exists_setting_recordedStepTerm_eq
    (t := ϱ.density.term i) hc hK (σ.labelSetting h).1 (σ.labelSetting h).2
  obtain ⟨O, B, T, hs, hWT, hgT, hE⟩ := hE i q
  have hFT : (ϱ.density.term i).StepFactorHyp Φ.c T :=
    ⟨hd.exists_norm_reducedIntegrand_le i, ⟨B, hs.isBoundaryChange, hs.numbers⟩,
      hs.containsBoundaryHull, hs.threshold⟩
  have hreg' := ht.dataRegularAtStep hf (hc ▸ hreg) hδ T' (fun Ω ↦ (hW' Ω).trans (hW Ω))
    ((le_max_right _ _).trans_eq (hε'.trans hε).symm)
  rw [hE g hg hgb, CoreTerm.integral_recordedStepTerm_eq_of_sites_eq hs.reference hT' hFT (hF' hF)
    (fun Ω ↦ (hWT Ω).trans ((hW' Ω).trans (hW Ω)).symm)
    (hgT.trans (hg'.trans (hgσ.trans hg₀)).symm) ht hf hs.regular hreg', ← hT, ← hthr]
  exact σ.integral_recordedStepTerm_labelSetting h hF hf hh (hϱ.isStepDensity.integrable i) a q hg
    hgb

end StepFrame

/-! ### The step on the two densities of a history -/

namespace MarkedDensity

/-- **The key of a new term** (Core `def:label`, `def:local-density`): the label of the step and the
marks with those of the regions, from the key of the old term. -/
def stepKey (hLR : 27 < 8 * C.L * C.R (n + 1))
    (j : Label C n × (C.HistorySlot n hk.le → Density.HistoryMark)) (q : j.1.StepTermIndex hk) :
    Label C (n + 1) × (C.HistorySlot (n + 1) hk → Density.HistoryMark) :=
  (j.1.step q.choice hLR, q.index Density.StepMarks.historyMark j.2)

end MarkedDensity

namespace Density.StepData

variable {ϱ₀ : Density C G n} {c : DensityConstants C G} (σ : ϱ₀.StepData c hk)

/-- **The kernel of a step with the factor of a history** (Core `lem:step-term`,
`thm:step-density`; [WL] `eq:history-factor`): the kernel at a label and an index of the test times
the factor of `a` at the new label. -/
def factorKernel (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ) (ℓ : Label C n)
    (q : ℓ.StepTermIndex hk) (g : RetainedSpace N C G (n + 1) → ℂ) : RetainedSpace N C G n → ℂ :=
  σ.retainedKernel ℓ q fun ω ↦
    (ℓ.step q.choice hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a ω * g ω

/-- The kernel with the factor of a history is Borel and bounded for a bounded Borel test (Core,
implicit in `thm:step-density`). -/
theorem measurable_factorKernel_and_exists_norm_le (hLR : 27 < 8 * C.L * C.R (n + 1)) (a : ℝ)
    (ℓ : Label C n) (q : ℓ.StepTermIndex hk) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ B, ∀ ω, ‖g ω‖ ≤ B) :
    Measurable (σ.factorKernel hLR a ℓ q g) ∧ ∃ B, ∀ ω, ‖σ.factorKernel hLR a ℓ q g ω‖ ≤ B := by
  obtain ⟨M, hM⟩ := hgb
  obtain ⟨b, hb⟩ := σ.exists_norm_retainedKernel_le ℓ q
  obtain ⟨b', hb'⟩ := (ℓ.step q.choice hLR).exists_norm_retainedHistoryFactor_le c.cubeTest
    c.historyTests.𝔱 a
  refine ⟨σ.measurable_retainedKernel ℓ q ((Label.measurable_retainedHistoryFactor _ _ _ a).mul hg),
    b * (b' * M), hb _ _ fun ω ↦ ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hb' ω) (hM ω) (norm_nonneg _) ((norm_nonneg _).trans (hb' ω))

end Density.StepData

/-- **The terms of a step of a run are the parts of the old terms, by the kernel of a history**
(Core `lem:step-term`, `lem:step-gluing`, `thm:step-density`), under the identity of the step for
the retained states. -/
theorem StepFrame.HasRetainedStepIdentity.isSplitByKernel {Φ : StepFrame C G}
    {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {a : ℝ}
    (hE : Φ.HasRetainedStepIdentity hk a ϱ ϱ') {w w' : ℕ} (hϱ : Φ.IsConstructed w ϱ)
    (hϱ' : Φ.IsConstructed w' ϱ') {K : StepConsts G} {a' : ℝ} (hstep : Φ.IsStepOf hk K a' ϱ ϱ')
    {c : DensityConstants C G} (hc : c.historyNumbers = Φ.c.historyNumbers)
    (hK : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨Φ.c.r, Φ.c.minimiser⟩)
    {ϱ₀ : Density C G n} {σ : ϱ₀.StepData c hk} {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ₀.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (hg₀ : ϱ₀.couplings.coupling n = Φ.s.g n)
    (hthr : σ.threshold = ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n))
    (hB : ∃ B : BoundaryChangeConstants,
      c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B ∧
        c.historyTests.BoundaryChangeNumbers B σ.O n (max (c.ε n).toReal (δ n)))
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hreg : c.historyNumbers.HistoryRegular δ) (hδ : ∀ j ≤ n, δ j ≤ δ n)
    (h : ∀ i, ∃ i₀, (ϱ₀.term i₀).label = (ϱ.density.term i).label)
    (σ' : ϱ.density.StepData c hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    ϱ.density.toDensityExpansion.toTermExpansion.IsSplitByKernel ϱ.toMarkedDensity.key
      (fun i ↦ (ϱ.density.term i).retainedState) ϱ'.density.toDensityExpansion.toTermExpansion
      ϱ'.toMarkedDensity.key (fun i ↦ (ϱ'.density.term i).retainedState)
      (MarkedDensity.stepKey hLR) fun j q ↦ σ.factorKernel hLR a j.1 q := by
  have hidx := hstep.exists_index.choose_spec.2.1
  refine ⟨hstep.origin, fun i' ↦ Prod.ext (hstep.exists_label_eq i').choose_spec (hidx i'),
    fun i q g hg hgb ↦ ?_⟩
  have hset : {i' | hstep.origin i' = ⟨i, q⟩} =
      {i' | ϱ'.index i' = ϱ.indexing.stepIndex Density.StepMarks.historyMark i q} := by
    ext i'
    rw [Set.mem_ofPred, Set.mem_ofPred, hidx i']
    exact ((ϱ.injective_stepIndex σ').eq_iff (a := hstep.origin i') (b := ⟨i, q⟩)).symm
  refine (finsum_subtype_eq_finsum_cond (f := fun i' ↦ ∫ y, g ((ϱ'.density.term i').retainedState y)
    ∂(ϱ'.density.term i').weighted) (fun i' ↦ i' ∈ {i' | hstep.origin i' = ⟨i, q⟩})).trans ?_
  rw [hset]
  refine (finsum_congr fun i' ↦ finsum_congr fun _ ↦ ?_).trans
    ((hE.finsum_integral_eq hϱ hc hK hσ hg₀ hthr hB hϑ hreg hδ i (h i) q hg hgb).trans ?_)
  · exact ((hϱ'.isPositive i').integral_weighted_eq_integral_mul _).trans
      (integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _))
  · refine Eq.trans ?_ ((hϱ.isPositive i).integral_weighted_eq_integral_mul _).symm
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}

/-- **The fresh terms of a history are the parts of its terms, by a kernel** (Core `lem:step-term`,
`thm:step-density`; [WL] `def:construction`): the kernel may be that of any step data `σ` of the
construction with the numbers and the coupling of the history, if the labels of the history occur in
their density. -/
theorem isSplitByKernel_markedFresh (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {ϱ₀ : Density S.cubeSystem G n} {σ : ϱ₀.StepData 𝔇.c hn}
    {form : ∀ i, (ϱ₀.term i).ComponentForm} (hσ : σ.IsConstruction 𝔇.δ form) (hO : σ.O = 𝔇.O)
    (hKm : σ.Km = 𝔇.Km) (hg₀ : ϱ₀.couplings.coupling n = (S.parameterSystem x).coupling n)
    (h : ∀ i, ∃ i₀, (ϱ₀.term i₀).label = ((S.historyDensity 𝔇 β x n hn.le).term i).label)
    (hLR : 27 < 8 * S.cubeSystem.L * S.cubeSystem.R (n + 1)) :
    (S.historyDensity 𝔇 β x n hn.le).toDensityExpansion.toTermExpansion.IsSplitByKernel
      (S.markedHistory 𝔇 β x n hn.le).key
      (fun i ↦ ((S.historyDensity 𝔇 β x n hn.le).term i).retainedState)
      (S.markedFresh 𝔇 β x n hn).density.toDensityExpansion.toTermExpansion
      (S.markedFresh 𝔇 β x n hn).key
      (fun i ↦ ((S.markedFresh 𝔇 β x n hn).density.term i).retainedState)
      (MarkedDensity.stepKey hLR)
      fun j q ↦ σ.factorKernel hLR (historyCoeff β x n) j.1 q := by
  obtain ⟨σ₀, -, hσ₀⟩ := Density.constructionStepData_eq_some
    (S.exists_isConstruction_historyDensity 𝔇 β x hR hn (hnum n le_rfl))
  have hmem : 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn = some σ₀ := hσ₀
  obtain ⟨hO₀, hKm₀, hc₀⟩ := 𝔇.isConstruction_of_mem_stepData hmem
  have hpos := S.isPositive_historyDensity 𝔇 β x n hn.le
  have hpos' := 𝔇.isPositive_fresh (f := S.historyForm 𝔇 β x n hn.le) hpos hn (historyCoeff β x n)
  unfold markedFresh
  dsimp only [RunData.fresh, RunData.freshMarks] at hpos' ⊢
  rw [hmem] at hpos' ⊢
  refine ⟨id, fun _ ↦ rfl, fun i q g hg hgb ↦ ?_⟩
  have key := hc₀.integral_recordedStepTerm_retainedKernel_of_eq hσ (hO₀.trans hO.symm)
    (hKm₀.trans hKm.symm) ((congrFun (S.coupling_historyDensity 𝔇 β x n hn.le) n).trans hg₀.symm)
    i (h i) (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ₀ hmem i)
    (S.stateLocal_historyForm 𝔇 β x n hn.le i)
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i)
    (historyCoeff β x n) q hg hgb
  refine (finsum_eq_single _ ⟨⟨i, q⟩, rfl⟩ fun p hp ↦ absurd (Subtype.ext p.2) hp).trans ?_
  refine ((hpos' ⟨i, q⟩).integral_weighted_eq_integral_mul _).trans (Eq.trans ?_ (key.trans ?_))
  · exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  · refine Eq.trans ?_ ((hpos i).integral_weighted_eq_integral_mul _).symm
    exact integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)

/-- The second threshold of the regions of a run is that of the history (Core
`def:step-regions`(vi)): `K₁ ϑ_n = ϑ_n / K_m`. -/
theorem HistoryRun.HasNumbersOf.div_Km_eq {R : S.HistoryRun G} {K : DensityConstructionConstants}
    {O : ROperationConstants} (hN : R.HasNumbersOf 𝔇) (hW : R.IsWL x K O) {n : ℕ} (hn : n ≤ S.k) :
    𝔇.c.historyTests.ϑ n / 𝔇.Km = ENNReal.ofReal (R.Φ.K₁ * R.Φ.s.ϑ n) := by
  have hϑ : 𝔇.c.historyTests.ϑ n = R.Φ.c.ϑ n :=
    congrFun (congrArg (fun u : HistoryNumbers S.cubeSystem G ↦ u.ϑ) hN.historyNumbers_eq) n |>.symm
  have hK₁ : 0 ≤ R.Φ.K₁ := le_of_lt <| ENNReal.ofReal_pos.1 <| pos_iff_ne_zero.2 fun h ↦ by
    simpa [h] using hN.ofReal_K₁_mul_Km
  rw [hϑ, hW.isFor.ϑ_eq n hn, hW.isFor.s_eq, ENNReal.ofReal_mul hK₁,
    ENNReal.eq_inv_of_mul_eq_one_left hN.ofReal_K₁_mul_Km, mul_comm, div_eq_mul_inv]

/-- **The step keeps the law of the retained states** (Core `lem:step-term`, `thm:step-density`,
`lem:step-gluing`; the induction in the proof of `thm:inductive`; [WL] `thm:densities`): if the
retained states of a history and of a run of the Core with the same numbers have the same law at
the order `n`, at each label and marks, so have those of the two fresh densities of the order
`n + 1`.

The identity of the step of the run for functions of the retained state is assumed
(`StepFrame.HasRetainedStepIdentity`). The other hypotheses concern the numbers of the history and
the agreement of the run with them; none concerns the densities. -/
theorem HistoryRun.IsWL.sameRetainedLaw_fresh {R : S.HistoryRun G}
    {K : DensityConstructionConstants} {O : ROperationConstants} {n : ℕ} {hn : n < S.k}
    (hW : R.IsWL x K O) (hN : R.HasNumbersOf 𝔇) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hE : R.Φ.HasRetainedStepIdentity hn (R.Φ.stepFactor (R.run.fresh n hn)) (R.density n hn.le)
      (R.run.fresh n hn))
    (hlaw : (S.markedHistory 𝔇 β x n hn.le).SameRetainedLaw (R.density n hn.le).toMarkedDensity)
    (hreg : S.HasRegularHistories 𝔇) (hβ : R.β n + R.βc n = β n x) :
    (S.markedFresh 𝔇 β x n hn).SameRetainedLaw (R.run.fresh n hn).toMarkedDensity := by
  have hnumn := hnum n le_rfl
  have hc := R.isConstructed n hn.le
  have hcoup : (S.parameterSystem x).coupling n = R.Φ.s.g n := by
    rw [hW.isFor.s_eq, ParameterSystem.stepNumbers_g]
  have ha : R.Φ.stepFactor (R.run.fresh n hn) = historyCoeff β x n := by
    rw [hW.stepFactor_fresh hn (hx.pos hn.le).le (hx.pos hn).le, HistoryRun.coeff, historyCoeff,
      historyCoeff, hβ]
  rw [ha] at hE
  -- one kernel for the labels of both densities
  let ϱ₀ : Density S.cubeSystem G n :=
    { Index := (S.historyDensity 𝔇 β x n hn.le).Index ⊕ (R.density n hn.le).density.Index
      term := Sum.elim (S.historyDensity 𝔇 β x n hn.le).term (R.density n hn.le).density.term
      couplings := (S.historyDensity 𝔇 β x n hn.le).couplings }
  have hg₀ : ϱ₀.couplings.coupling n = (S.parameterSystem x).coupling n :=
    congrFun (S.coupling_historyDensity 𝔇 β x n hn.le) n
  obtain ⟨σ, hO, hKm, hσ⟩ := hnumn.exists_isConstruction hR.isOldTestsConstants hR.one_le_Km hn hg₀
    (Sum.rec (S.historyForm 𝔇 β x n hn.le) (R.density n hn.le).form)
  obtain ⟨σ', -⟩ := hnumn.exists_isConstruction hR.isOldTestsConstants hR.one_le_Km hn
    (hW.coupling_eq n hn.le n hn.le) (R.density n hn.le).form
  have hLR : 27 < 8 * S.cubeSystem.L * S.cubeSystem.R (n + 1) :=
    hnumn.stepIdentityHyp.choose_spec.numbers.lt_eight_mul_L_mul_R
  have hthr : σ.threshold = ENNReal.ofReal (R.Φ.K₁ * R.Φ.s.ϑ n) :=
    (congrArg (𝔇.c.historyTests.ϑ n / ·) hKm).trans (hN.div_Km_eq hW hn.le)
  have hraw := isSplitByKernel_markedFresh (β := β) hR hop hx hn hnum hσ hO hKm hg₀
    (fun i ↦ ⟨.inl i, rfl⟩) hLR
  have hrun := hE.isSplitByKernel hc (R.run.fresh_isConstructed n hn) (R.run.isStepOf n hn)
    hN.historyNumbers_eq.symm hN.minimiser_eq.symm hσ (hg₀.trans hcoup) hthr
    (hO ▸ hnumn.boundaryChange) (hO ▸ hnumn.ϑ_le) (hreg.historyRegular hR)
    (fun _ hj ↦ hreg.δ_le hR hj) (fun i ↦ ⟨.inr i, rfl⟩) σ' hLR
  exact TermExpansion.SameKeyLaw.of_isSplitByKernel hlaw hraw hrun
    (S.totalMass_historyDensity_ne_top 𝔇 β x hR hop hx hn.le fun j hj ↦ hnum j hj.le)
    hc.totalMass_ne_top (fun _ ↦ CoreTerm.measurable_retainedState _)
    (fun _ ↦ CoreTerm.measurable_retainedState _)
    fun j q _ hg hgb ↦ σ.measurable_factorKernel_and_exists_norm_le hLR _ j.1 q hg hgb

/-- The same with the arguments in another order. -/
@[deprecated "Use `HistoryRun.IsWL.sameRetainedLaw_fresh`, with the arguments in its order."
  (since := "2027-01-02")]
theorem HistoryRun.sameRetainedLaw_fresh (R : S.HistoryRun G) {K : DensityConstructionConstants}
    {O : ROperationConstants} (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hreg : S.HasRegularHistories 𝔇) (hx : S.tube.IsHistory S.K S.k x) (hW : R.IsWL x K O)
    (hN : R.HasNumbersOf 𝔇) {n : ℕ} (hn : n < S.k) (hβ : R.β n + R.βc n = β n x)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hE : R.Φ.HasRetainedStepIdentity hn (R.Φ.stepFactor (R.run.fresh n hn)) (R.density n hn.le)
      (R.run.fresh n hn))
    (hlaw : (S.markedHistory 𝔇 β x n hn.le).SameRetainedLaw (R.density n hn.le).toMarkedDensity) :
    (S.markedFresh 𝔇 β x n hn).SameRetainedLaw (R.run.fresh n hn).toMarkedDensity :=
  hW.sameRetainedLaw_fresh hN hR hop hx hnum hE hlaw hreg hβ

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
