module

public import CoreLean.WilsonLoop.Proof.StepLabelKernel

/-!
# The step carries a loop by the kernel of the label — Core `lem:step-term`, [WL] `eq:carried-step`

`Proof/RetainedStepKernel.lean` tests one new term of a step against its retained state and obtains
a kernel at the retained state of the old term. This file adds what the joint law of a loop needs:
a bounded factor `W` on the old term, which the step carries, and a reading `E` of the old field in
the test. The reading is constant on the fibres of the component form. The record and the pending
family of the old term are meant to be read in this way. For the step data of the construction the
kernel is the one at the label (`Density.StepData.retainedKernel`), so one test serves all the old
terms with one label.

## Main statements

* `CoreTerm.StepFactorHyp.integral_recordedStepTerm_retained_reading`: the kernel identity of one
  new term, for tests which also read `E`.
* `CoreTerm.StepFactorHyp.integral_stepCarried_retained_reading`: the same with the factor which
  the step carries and the factor of a history.
* `Density.StepData.IsConstruction.integral_stepFactor_retainedKernel`: the same for a term of a
  density, with the kernel at the label.
* `HistoryTests.StepIdentitySetting.measurable_stepRetainedKernel_prod` and
  `Density.StepData.measurable_retainedKernel_prod`: the kernels are Borel jointly in the retained
  state and a parameter of the test.

## Implementation notes

* The step integrates over one fibre of the component form at a time. At a new field `y` the
  reading has one value `e`, and the identity without a reading applies to the test `g (·, e)`.
* The retained state of a new term does not read the integrand of the old term. This is proved
  through `retainedState_recordedStepTerm`
  (`CoreTerm.retainedState_recordedStepTerm_mulIntegrand`), since unfolding both sides is slow.

## References

* Core `lem:step-term`, `thm:step-identity`, `thm:step-density`. [WL] `prop:step-identity`,
  `eq:carried-step`, `eq:history-factor`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N]

/-! ### The kernel of a setting -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  (hT : T.HasReferenceFamilies) (q : ℓ.StepTermIndex hk) {Ξ : Type*} [MeasurableSpace Ξ]

/-- The kernel of a Borel test of the new state and a parameter is Borel jointly in the old state
and the parameter (Core, implicit in `lem:step-term`). -/
theorem measurable_stepRetainedKernel_prod (t' : ℝ≥0∞)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g) :
    Measurable fun p : RetainedSpace N C G n × Ξ ↦
      T.stepRetainedKernel hT q t' (fun ω ↦ g (ω, p.2)) p.1 := by
  have hw := (T.measurable_stepRetainedKernel hT q t' (g := fun _ ↦ 1) measurable_const)
  have he (p : RetainedSpace N C G n × Ξ) : T.stepRetainedKernel hT q t' (fun ω ↦ g (ω, p.2)) p.1 =
      T.stepRetainedKernel hT q t' (fun _ ↦ 1) p.1 * g (T.stepRetainedState hT q p.1, p.2) := by
    simp only [stepRetainedKernel, mul_one]
  simp only [he]
  exact (hw.comp measurable_fst).mul (hg.comp
    (((T.measurable_stepRetainedState hT q).comp measurable_fst).prodMk measurable_snd))

/-- The kernel of a new term reads the setting of Core `thm:step-identity` through the supports, the
coupling and the number `ε̂` (Core `lem:step-term`), as the new term does
(`CoreTerm.recordedStepTerm_eq_of_sites_eq`). -/
theorem stepRetainedKernel_eq_of_sites_eq {T T' : H.StepIdentitySetting O K hr hG eMc ℓ hk}
    (hT : T.HasReferenceFamilies) (hT' : T'.HasReferenceFamilies)
    (hW : ∀ Ω, (T.W Ω).sites = (T'.W Ω).sites) (hε : T.ε = T'.ε) (hg : T.g = T'.g)
    (q : ℓ.StepTermIndex hk) (t' : ℝ≥0∞) (g : RetainedSpace N C G (n + 1) → ℂ) :
    T.stepRetainedKernel hT q t' g = T'.stepRetainedKernel hT' q t' g := by
  have hw : T.W = T'.W := funext fun Ω ↦ DomainSeq.Support.ext (hW Ω)
  cases T'
  dsimp only at hg hε hw
  subst_vars
  rfl

end HistoryTests.StepIdentitySetting

/-! ### One new term -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests HistoryTests.StepIdentitySetting

variable {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ}
  {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies}
  {q : t.label.StepTermIndex hk} {t' : ℝ≥0∞} {Ξ : Type*} [MeasurableSpace Ξ]

/-- At a new field the integrand of a new term reads a factor of the old term only on the fibre of
this field (Core `lem:step-term`, "The change of variables"). -/
theorem stepTermIntegrand_mulIntegrand_congr {W W' : t.Field → ℂ} (hW : Measurable W)
    (hW' : Measurable W') (y : t.stepTermField c f T q.region q.R q.newΛ)
    (h : ∀ x, (f.split x).2 = stepTermFibre y → W x = W' x) :
    (t.mulIntegrand W hW).stepTermIntegrand c (f.mulIntegrand W hW) T hT q.region q.R t' q.newΛ y =
      (t.mulIntegrand W' hW').stepTermIntegrand c (f.mulIntegrand W' hW') T hT q.region q.R t'
        q.newΛ y := by
  refine congrArg (fun Ψ ↦ (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand q.region q.R
    t' q.newΛ Ψ (stepTermW y) (stepTermVout y) (stepTermAout y)) (funext fun V ↦ ?_)
  rw [fibreReducedIntegrand_mulIntegrand, fibreReducedIntegrand_mulIntegrand, h _ (by simp)]

variable (hT)

/-- The retained state of a new term does not read a factor of the integrand of the old term (Core
`lem:step-term`). -/
theorem retainedState_recordedStepTerm_mulIntegrand {W : t.Field → ℂ} (hW : Measurable W)
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    ((t.mulIntegrand W hW).recordedStepTerm c (f.mulIntegrand W hW) T hT q t').retainedState y =
      (t.recordedStepTerm c f T hT q t').retainedState y :=
  (retainedState_recordedStepTerm (t := t.mulIntegrand W hW) (f := f.mulIntegrand W hW) (T := T)
    (hT := hT) (q := q) (t' := t') y).trans (retainedState_recordedStepTerm (hT := hT) y).symm

/-- The test of the retained state of a new term and of a reading `E` of the old field moves into
the integrand of the old term (Core `lem:step-term`, "The change of variables"), if `E` is constant
on the fibres of the component form. This is `StepFactorHyp.mul_stepTermIntegrand_retained` with a
reading. -/
theorem StepFactorHyp.mul_stepTermIntegrand_retained_reading (h : t.StepFactorHyp c T)
    (hs : f.StateLocal) {E : t.Field → Ξ}
    (hEf : ∀ x y, (f.split x).2 = (f.split y).2 → E x = E y)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g)
    (hW : Measurable fun x ↦ g (T.stepRetainedState hT q (t.retainedState x), E x))
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    g ((t.recordedStepTerm c f T hT q t').retainedState y,
          E (t.stepTermBase c f T q.region q.R q.newΛ y)) *
        t.stepTermIntegrand c f T hT q.region q.R t' q.newΛ y =
      (t.mulIntegrand _ hW).stepTermIntegrand c (f.mulIntegrand _ hW) T hT q.region q.R t' q.newΛ
        y := by
  set e := E (t.stepTermBase c f T q.region q.R q.newΛ y)
  have hWe : Measurable fun x ↦ g (T.stepRetainedState hT q (t.retainedState x), e) :=
    hg.comp (((T.measurable_stepRetainedState hT q).comp t.measurable_retainedState).prodMk
      measurable_const)
  refine (h.mul_stepTermIntegrand_retained (g := fun ω ↦ g (ω, e)) hT hs hWe y).trans
    (stepTermIntegrand_mulIntegrand_congr hWe hW y fun x hx ↦ ?_)
  have he : e = E x := hEf _ _ (by rw [hx]; simp [stepTermBase])
  rw [he]

/-- **The kernel identity of one new term, for tests which also read the old field** (Core
`lem:step-term`, "The change of variables"; [WL] `prop:step-identity`): the test reads the retained
state of the new term and a reading `E` of the old field at the base point. If `E` is constant on
the fibres of the component form, the integral is that of the kernel of `g (·, E x)` at the retained
state of the old term. `StepFactorHyp.integral_recordedStepTerm_retained` is the case without a
reading. -/
theorem StepFactorHyp.integral_recordedStepTerm_retained_reading (h : t.StepFactorHyp c T)
    (hs : f.StateLocal) (hh : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (ht' : t' ≤ c.historyTests.ϑ n) {E : t.Field → Ξ} (hE : Measurable E)
    (hEf : ∀ x y, (f.split x).2 = (f.split y).2 → E x = E y)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, (t.recordedStepTerm c f T hT q t').integrand y *
        g ((t.recordedStepTerm c f T hT q t').retainedState y,
          E (t.stepTermBase c f T q.region q.R q.newΛ y))
        ∂(t.recordedStepTerm c f T hT q t').measure =
      ∫ x, t.integrand x * T.stepRetainedKernel hT q t' (fun ω ↦ g (ω, E x)) (t.retainedState x)
        ∂t.measure := by
  have hst : Measurable fun x ↦ T.stepRetainedState hT q (t.retainedState x) :=
    (T.measurable_stepRetainedState hT q).comp t.measurable_retainedState
  have hW : Measurable fun x ↦ g (T.stepRetainedState hT q (t.retainedState x), E x) :=
    hg.comp (hst.prodMk hE)
  obtain ⟨b, hb⟩ := hgb
  have hWb : ∃ b, ∀ x, ‖g (T.stepRetainedState hT q (t.retainedState x), E x)‖ ≤ b :=
    ⟨b, fun _ ↦ hb _⟩
  have hintW : Integrable (t.mulIntegrand _ hW).integrand t.measure :=
    hint.mul_bdd hW.aestronglyMeasurable (ae_of_all _ fun _ ↦ hb _)
  have key := (h.mulIntegrand hW hWb).integral_mul_stepTermIntegrand (f := f.mulIntegrand _ hW) hT
    (hh.mulIntegrand _ hW) hintW ht' q.region q.R_subset q.newΛ (g := fun _ ↦ 1) measurable_const
    ⟨1, fun _ ↦ norm_one.le⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) (key.trans
    (integral_congr_ae (ae_of_all _ fun x ↦ ?_)))
  · refine (mul_comm _ _).trans (Eq.trans ?_ (one_mul _).symm)
    refine Eq.trans (congrArg (_ * ·) ?_)
      (h.mul_stepTermIntegrand_retained_reading hT hs hEf hg hW y)
    exact integrand_newStepTerm_of_measurable (h.measurable hT q.region q.R q.newΛ) y
  · have hw := stepPreimageWeight_componentFibre (f := f) hT hs x q.region q.R t' q.newΛ
    refine Eq.trans (b := ((_ : ℝ) : ℂ) * 1 * (t.integrand x * _))
      (congrArg (fun u : ℝ ↦ (u : ℂ) * 1 * (t.integrand x * g (T.stepRetainedState hT q
        (t.retainedState x), E x))) hw) ?_
    rw [mul_one, mul_left_comm]
    rfl

/-- The integrand of a new term times the factor which the step carries is the integrand of the new
term of the old term with the factor `W` ([WL] `eq:carried-step`), for a positive old term and a
bounded factor. -/
theorem StepFactorHyp.integrand_mul_divIntegrand_newStepTerm (h : t.StepFactorHyp c T)
    (ht : t.IsPositive) {W : t.Field → ℂ} (hW : Measurable W) (hWb : ∃ b, ∀ x, ‖W x‖ ≤ b)
    (y : t.stepTermField c f T q.region q.R q.newΛ) :
    (t.newStepTerm c f T hT q.region q.R t' q.newΛ).integrand y *
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).divIntegrand
          (t.newStepIntegrandMul c f T hT q.region q.R t' q.newΛ W) y =
      ((t.mulIntegrand W hW).recordedStepTerm c (f.mulIntegrand W hW) T hT q t').integrand y :=
  (ExpansionTerm.integrand_mul_divIntegrand_eq (fun _ hy ↦
      h.newStepIntegrandMul_eq_zero hT ht hWb q.region q.R q.newΛ hy) y).trans
    (t.integrand_newStepTerm_mulIntegrand c f T hT q.region q.R t' q.newΛ W hW y).symm

/-- **The step carries a loop by the kernel** ([WL] `eq:carried-step`, `eq:history-factor`; Core
`lem:step-term`, `thm:step-density`): the new term with the factor of a history, tested against its
retained state, a reading `E` of the old field and the factor which the step carries for `W`,
integrates to `W` times the kernel on the old term. The factor of the history goes into the test. -/
theorem StepFactorHyp.integral_stepCarried_retained_reading (h : t.StepFactorHyp c T)
    (ht : t.IsPositive) (hnew : (t.newStepTerm c f T hT q.region q.R t' q.newΛ).IsPositive)
    (hs : f.StateLocal) (hh : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (ht' : t' ≤ c.historyTests.ϑ n) (a : ℝ) {W : t.Field → ℂ} (hW : Measurable W)
    (hWb : ∃ b, ∀ x, ‖W x‖ ≤ b) {E : t.Field → Ξ} (hE : Measurable E)
    (hEf : ∀ x y, (f.split x).2 = (f.split y).2 → E x = E y)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, g ((t.recordedStepTerm c f T hT q t').retainedState y,
          E (t.stepTermBase c f T q.region q.R q.newΛ y)) *
        (t.newStepTerm c f T hT q.region q.R t' q.newΛ).divIntegrand
          (t.newStepIntegrandMul c f T hT q.region q.R t' q.newΛ W) y
        ∂((t.recordedStepTerm c f T hT q t').mulFactor a).weighted =
      ∫ x, T.stepRetainedKernel hT q t' (fun ω ↦
        (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a ω *
          g (ω, E x)) (t.retainedState x) * W x ∂t.weighted := by
  -- The products are rearranged for variables, since `ring` is slow on the integrands.
  have alg : ∀ u u' v w I J : ℂ, I * w = J → u = u' → u * (v * w) * I = J * (u' * v) := by
    rintro _ _ _ _ _ _ rfl rfl
    ring
  have alg₂ : ∀ u v w : ℂ, u * v * w = w * v * u := fun _ _ _ ↦ by ring
  have hgm : Measurable fun p : RetainedSpace N C G (n + 1) × Ξ ↦
      (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a p.1 * g p :=
    ((Label.measurable_retainedHistoryFactor _ _ _ a).comp measurable_fst).mul hg
  have hgmb : ∃ b, ∀ p : RetainedSpace N C G (n + 1) × Ξ,
      ‖(t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest c.historyTests.𝔱 a p.1 *
        g p‖ ≤ b := by
    obtain ⟨b, hb⟩ := hgb
    obtain ⟨b', hb'⟩ := (t.label.step q.choice T.hLR).exists_norm_retainedHistoryFactor_le
      c.cubeTest c.historyTests.𝔱 a
    refine ⟨b' * b, fun p ↦ ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hb' _) (hb p) (norm_nonneg _) ((norm_nonneg _).trans (hb' p.1))
  have hintW : Integrable (t.mulIntegrand W hW).integrand t.measure := by
    obtain ⟨b, hb⟩ := hWb
    exact hint.mul_bdd hW.aestronglyMeasurable (ae_of_all _ hb)
  have key := (h.mulIntegrand hW hWb).integral_recordedStepTerm_retained_reading
    (f := f.mulIntegrand W hW) (q := q) hT (hs.mulIntegrand W hW) (hh.mulIntegrand W hW) hintW ht'
    hE hEf hgm hgmb
  refine ((integral_weighted_mulFactor (t := t.recordedStepTerm c f T hT q t') hnew a _).trans
    (hnew.integral_weighted_eq_integral_mul _)).trans
    (Eq.trans (integral_congr_ae (ae_of_all _ fun y ↦ ?_)) (key.trans ?_))
  · have e₁ := h.integrand_mul_divIntegrand_newStepTerm (t' := t') hT ht hW hWb y
    have e₂ := historyFactor_recordedStepTerm (hT := hT) (q := q) (t' := t') (f := f) a y
    have e₃ := retainedState_recordedStepTerm_mulIntegrand (t' := t') hT (f := f) (q := q) hW y
    refine (alg _ _ _ _ _ _ e₁ e₂).trans ?_
    refine congrArg (_ * ·) ?_
    exact congrArg (fun ω ↦ (t.label.step q.choice T.hLR).retainedHistoryFactor c.cubeTest
      c.historyTests.𝔱 a ω * g (ω, E (t.stepTermBase c f T q.region q.R q.newΛ y))) e₃.symm
  · refine Eq.trans ?_ (ht.integral_weighted_eq_integral_mul _).symm
    exact integral_congr_ae (ae_of_all _ fun x ↦ alg₂ _ _ _)

end CoreTerm

/-! ### The kernel of the label -/

namespace Density.StepData

open CoreTerm

variable {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k} (σ : ϱ.StepData c hk)
  {Ξ : Type*} [MeasurableSpace Ξ]

/-- The kernel at a label of a Borel test of the new state and a parameter is Borel jointly in the
old state and the parameter (Core, implicit in `lem:step-term`). -/
theorem measurable_retainedKernel_prod (ℓ : Label C n) (q : ℓ.StepTermIndex hk)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g) :
    Measurable fun p : RetainedSpace N C G n × Ξ ↦
      σ.retainedKernel ℓ q (fun ω ↦ g (ω, p.2)) p.1 := by
  unfold retainedKernel
  split_ifs
  · exact HistoryTests.StepIdentitySetting.measurable_stepRetainedKernel_prod _ _ q _ hg
  · exact measurable_const

variable {σ}

/-- For the step data of the construction the kernel of the setting of a term is the kernel at the
label of the term (Core `lem:step-term`, [WL] `def:construction`). -/
theorem IsConstruction.stepRetainedKernel_setting {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form) (i : ϱ.Index)
    (q : (ϱ.term i).label.StepTermIndex hk) (g : RetainedSpace N C G (n + 1) → ℂ) :
    (σ.setting i).stepRetainedKernel (σ.hasReferenceFamilies i) q σ.threshold g =
      σ.retainedKernel (ϱ.term i).label q g := by
  obtain ⟨hW, hc, hε⟩ := hσ.labelSetting_spec ⟨i, rfl⟩
  rw [σ.retainedKernel_eq ⟨i, rfl⟩]
  exact HistoryTests.StepIdentitySetting.stepRetainedKernel_eq_of_sites_eq _ _
    (fun Ω ↦ (hσ.support_eq i Ω).trans (hW Ω).symm) ((hσ.ε_eq i).trans hε.symm)
    ((hσ.coupling_eq i).trans hc.symm) q _ g

/-- **The step carries a loop by the kernel of the label** ([WL] `eq:carried-step`,
`eq:history-factor`; Core `lem:step-term`, `thm:step-density`): for the step data of the
construction, a new term with the factor of a history, tested against its retained state, a reading
`E` of the old field and the carried loop `stepFactor W σ`, integrates to `W i` times the kernel at
the label of the old term. The kernel depends on the old term only through its label, so the test
on the right is the same for all the old terms with one label and one reading. -/
theorem IsConstruction.integral_stepFactor_retainedKernel {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form) (hF : σ.FactorHyp)
    (hpos : ϱ.toDensityExpansion.IsPositive) (i : ϱ.Index) (hs : (form i).StateLocal)
    (hh : (ϱ.term i).HasHistorySupport c)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (q : (ϱ.term i).label.StepTermIndex hk) {W : ∀ i, (ϱ.term i).Field → ℂ}
    (hW : Measurable (W i)) (hWb : ∃ b, ∀ x, ‖W i x‖ ≤ b) {E : (ϱ.term i).Field → Ξ}
    (hE : Measurable E) (hEf : ∀ x y, ((form i).split x).2 = ((form i).split y).2 → E x = E y)
    {g : RetainedSpace N C G (n + 1) × Ξ → ℂ} (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, g ((((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).retainedState y,
          E ((ϱ.term i).stepTermBase c (σ.componentForm i) (σ.setting i) q.region q.R q.newΛ y)) *
        stepFactor W σ ⟨i, q⟩ y
        ∂(((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).weighted =
      ∫ x, σ.retainedKernel (ϱ.term i).label q (fun ω ↦
        ((ϱ.term i).label.step q.choice (σ.setting i).hLR).retainedHistoryFactor c.cubeTest
          c.historyTests.𝔱 a ω * g (ω, E x)) ((ϱ.term i).retainedState x) * W i x
        ∂(ϱ.term i).weighted := by
  simp only [← hσ.stepRetainedKernel_setting]
  exact (hF i).integral_stepCarried_retained_reading (σ.hasReferenceFamilies i) (hpos i)
    (Density.isPositive_step σ hpos ⟨i, q⟩) (hσ.componentForm_eq i ▸ hs) hh hint σ.threshold_le a hW
    hWb hE (hσ.componentForm_eq i ▸ hEf) hg hgb

end Density.StepData

end CoreLean.WilsonLoop
