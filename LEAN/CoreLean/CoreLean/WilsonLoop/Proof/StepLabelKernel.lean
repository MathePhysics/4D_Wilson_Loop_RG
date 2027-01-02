module

public import CoreLean.WilsonLoop.Proof.RetainedStepKernel

/-!
# One kernel of the step for each label — Core `lem:step-term`, [WL] `def:construction`

The kernel of `Proof/RetainedStepKernel.lean` belongs to a setting of Core `thm:step-identity`, and
the step data of a density choose a setting for each term. A new term reads its setting only through
the supports, the coupling and the number `ε̂`. In the construction these depend only on the label
and the order, so one kernel serves all the terms with one label.

## Main definitions

* `Density.StepData.labelSetting`: a setting for each label of the density.
* `Density.StepData.retainedKernel`: the kernel at a label.

## Main statements

* `CoreTerm.recordedStepTerm_eq_of_sites_eq`: two settings with the same supports, coupling and
  number `ε̂` give the same new term.
* `Density.term_stepOptWithFluct`: the terms of the step are the recorded new terms.
* `Density.StepData.integral_recordedStepTerm_labelSetting`: the kernel identity for a term of any
  density whose label occurs.
* `Density.StepData.IsConstruction.integral_recordedStepTerm_retainedKernel`: the kernel identity,
  with the kernel at the label of the old term.
* `ParameterConstants.TubeSetting.integral_recordedStepTerm_retainedKernel_historyDensity`: the
  same along the run of a history.

## Implementation notes

* The kernels of two settings with one label are not compared: the new terms are equal, and each
  kernel computes the same integral.

## References

* Core `lem:step-term`, `thm:step-density`, `thm:step-identity`. [WL] `def:construction`,
  `eq:history-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier]

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ}
  {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {q : t.label.StepTermIndex hk} {t' : ℝ≥0∞}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies}

/-! ### Two settings of one term -/

variable {T' : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  (hT' : T'.HasReferenceFamilies) (hW : ∀ Ω, (T.W Ω).sites = (T'.W Ω).sites) (hε : T.ε = T'.ε)
include hW hε

/-- The new term reads the setting of Core `thm:step-identity` through the supports, the coupling
and the number `ε̂`: the number `a_8`, the Dirichlet domains and the data and fixed field of the
setting do not enter. -/
theorem recordedStepTerm_eq_of_sites_eq (hg : T.g = T'.g) :
    t.recordedStepTerm c f T hT q t' = t.recordedStepTerm c f T' hT' q t' := by
  have hw : T.W = T'.W := by
    funext Ω
    have h := hW Ω
    generalize T.W Ω = s, T'.W Ω = s' at h ⊢
    cases s
    cases s'
    congr 1
  cases T'
  dsimp only at hg hε hw
  subst_vars
  rfl

/-- The hypotheses with which the step carries a factor read the setting through the supports and
the number `ε̂` (Core `lem:step-term`, `prop:boundary-change`). -/
theorem StepFactorHyp.congr_setting (h : t.StepFactorHyp c T) : t.StepFactorHyp c T' where
  bounded := h.bounded
  boundaryChange := hε ▸ h.boundaryChange
  boundaryHull_subset Ω := by
    rw [T'.containsBoundaryHull_iff, ← hW Ω]
    exact h.boundaryHull_subset Ω
  ϑ_le := h.ϑ_le

end CoreTerm

/-! ### One kernel for each label -/

namespace Density

open CoreTerm

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- The terms of the step which records the outer variable are the recorded new terms (Core
`lem:step-term`). The fresh density of a run is this density with the factor of the history
(`RunData.fresh_of_stepData_eq_some`). -/
theorem term_stepOptWithFluct (σ : ϱ.StepData c hk) (i : ϱ.Index)
    (q : (ϱ.term i).label.StepTermIndex hk) :
    (ϱ.stepOptWithFluct (some σ)).term ⟨i, q⟩ = (ϱ.term i).recordedStepTerm c (σ.componentForm i)
      (σ.setting i) (σ.hasReferenceFamilies i) q σ.threshold := rfl

namespace StepData

variable (σ : ϱ.StepData c hk)

/-- A setting of the step for each label which occurs in the density, chosen among the settings of
the terms with this label (Core `thm:step-identity`). -/
def labelSetting {ℓ : Label C n} (h : ∃ i, (ϱ.term i).label = ℓ) :
    {T : c.historyTests.StepIdentitySetting σ.O c.minimiser c.hr c.hG c.eMc ℓ hk //
      T.HasReferenceFamilies} :=
  h.choose_spec ▸ ⟨σ.setting h.choose, σ.hasReferenceFamilies h.choose⟩

variable {σ} in
/-- For the step data of the construction the setting of a label has the supports, the coupling and
the number `ε̂` of the construction (Core `lem:step-term`, [WL] `def:construction`). -/
theorem IsConstruction.labelSetting_spec {δ : ℕ → ℝ} {form : ∀ i, (ϱ.term i).ComponentForm}
    (hσ : σ.IsConstruction δ form) {ℓ : Label C n} (h : ∃ i, (ϱ.term i).label = ℓ) :
    (∀ Ω, ((σ.labelSetting h).1.W Ω).sites = ℓ.stepSupport Ω) ∧
      (σ.labelSetting h).1.g = ϱ.couplings.coupling n ∧
      (σ.labelSetting h).1.ε = max (c.ε n).toReal (δ n) := by
  have key (i) (e : (ϱ.term i).label = ℓ) :
      (fun T : {T : c.historyTests.StepIdentitySetting σ.O c.minimiser c.hr c.hG c.eMc ℓ hk //
          T.HasReferenceFamilies} ↦
        (∀ Ω, (T.1.W Ω).sites = ℓ.stepSupport Ω) ∧ T.1.g = ϱ.couplings.coupling n ∧
          T.1.ε = max (c.ε n).toReal (δ n)) (e ▸ ⟨σ.setting i, σ.hasReferenceFamilies i⟩) := by
    subst e
    exact ⟨hσ.support_eq i, hσ.coupling_eq i, hσ.ε_eq i⟩
  exact key h.choose h.choose_spec

open scoped Classical in
/-- The kernel of the step at a label and an index `(Ω_{n+1}, 𝖱, Λ_{n+1})` (Core `lem:step-term`):
one function of the label and the retained state for all the terms of the density. It is `0` at the
labels which do not occur. -/
def retainedKernel (ℓ : Label C n) (q : ℓ.StepTermIndex hk)
    (g : RetainedSpace N C G (n + 1) → ℂ) : RetainedSpace N C G n → ℂ :=
  if h : ∃ i, (ϱ.term i).label = ℓ then
    (σ.labelSetting h).1.stepRetainedKernel (σ.labelSetting h).2 q σ.threshold g
  else 0

/-- The kernel of a Borel test at a label is Borel (Core, implicit in `lem:step-term`). -/
theorem measurable_retainedKernel (ℓ : Label C n) (q : ℓ.StepTermIndex hk)
    {g : RetainedSpace N C G (n + 1) → ℂ} (hg : Measurable g) :
    Measurable (σ.retainedKernel ℓ q g) := by
  unfold retainedKernel
  split_ifs
  · exact HistoryTests.StepIdentitySetting.measurable_stepRetainedKernel _ _ q _ hg
  · exact measurable_const

/-- One number bounds the kernels at a label by the bounds of the tests (Core `lem:step-term`). -/
theorem exists_norm_retainedKernel_le (ℓ : Label C n) (q : ℓ.StepTermIndex hk) :
    ∃ b : ℝ, ∀ (g : RetainedSpace N C G (n + 1) → ℂ) (M : ℝ), (∀ ω, ‖g ω‖ ≤ M) →
      ∀ ω, ‖σ.retainedKernel ℓ q g ω‖ ≤ b * M := by
  unfold retainedKernel
  split_ifs with h
  · obtain ⟨b, hb⟩ :=
      (σ.labelSetting h).1.exists_norm_stepRetainedKernel_le (σ.labelSetting h).2 q
    exact ⟨b, hb _⟩
  · exact ⟨0, fun g M _ ω ↦ by simp⟩

/-- The kernel at a label which occurs is the kernel of the setting of the label (Core
`lem:step-term`). -/
theorem retainedKernel_eq {ℓ : Label C n} (h : ∃ i, (ϱ.term i).label = ℓ)
    (q : ℓ.StepTermIndex hk) (g : RetainedSpace N C G (n + 1) → ℂ) :
    σ.retainedKernel ℓ q g =
      (σ.labelSetting h).1.stepRetainedKernel (σ.labelSetting h).2 q σ.threshold g :=
  dite_eq_left h

/-- The kernel identity for a term of any density whose label occurs in `ϱ` (Core `lem:step-term`,
`thm:step-density`): its new term at the setting of the label, with the factor of a history,
integrates to the kernel at the label. The term need not belong to `ϱ`, so one kernel serves two
densities. -/
theorem integral_recordedStepTerm_labelSetting {t : CoreTerm C G n} {f : t.ComponentForm}
    (h : ∃ i, (ϱ.term i).label = t.label) (hF : t.StepFactorHyp c (σ.labelSetting h).1)
    (hs : f.StateLocal) (hh : t.HasHistorySupport c) (hint : Integrable t.integrand t.measure)
    (a : ℝ) (q : t.label.StepTermIndex hk) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, ((t.recordedStepTerm c f (σ.labelSetting h).1 (σ.labelSetting h).2 q
          σ.threshold).mulFactor a).integrand y *
        g ((t.recordedStepTerm c f (σ.labelSetting h).1 (σ.labelSetting h).2 q
          σ.threshold).retainedState y)
        ∂(t.recordedStepTerm c f (σ.labelSetting h).1 (σ.labelSetting h).2 q σ.threshold).measure =
      ∫ x, t.integrand x * σ.retainedKernel t.label q (fun ω ↦
        (t.label.step q.choice (σ.labelSetting h).1.hLR).retainedHistoryFactor c.cubeTest
          c.historyTests.𝔱 a ω * g ω) (t.retainedState x) ∂t.measure := by
  rw [σ.retainedKernel_eq h]
  exact hF.integral_recordedStepTerm_mulFactor_retained _ hs hh hint σ.threshold_le a hg hgb

variable {σ} in
/-- **The kernel identity with the kernel of other step data** (Core `lem:step-term`,
`thm:step-density`; [WL] `def:construction`): the step data `σ` and `σ₀` of the construction, on two
densities with the same coupling `g_n` and with the same numbers `O` and `K_m`, give the same new
terms, so the kernel of `σ₀` serves each term of `ϱ` whose label occurs in `ϱ₀`. -/
theorem IsConstruction.integral_recordedStepTerm_retainedKernel_of_eq {ϱ₀ : Density C G n}
    {σ₀ : ϱ₀.StepData c hk} {δ : ℕ → ℝ} {form : ∀ i, (ϱ.term i).ComponentForm}
    {form₀ : ∀ i, (ϱ₀.term i).ComponentForm} (hσ : σ.IsConstruction δ form)
    (hσ₀ : σ₀.IsConstruction δ form₀) (hO : σ.O = σ₀.O) (hKm : σ.Km = σ₀.Km)
    (hg₀ : ϱ.couplings.coupling n = ϱ₀.couplings.coupling n) (i : ϱ.Index)
    (h : ∃ j, (ϱ₀.term j).label = (ϱ.term i).label)
    (hF : (ϱ.term i).StepFactorHyp c (σ.setting i)) (hs : (form i).StateLocal)
    (hh : (ϱ.term i).HasHistorySupport c)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (q : (ϱ.term i).label.StepTermIndex hk) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, (((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).integrand y *
        g ((((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).retainedState y)
        ∂(((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).measure =
      ∫ x, (ϱ.term i).integrand x * σ₀.retainedKernel (ϱ.term i).label q (fun ω ↦
        ((ϱ.term i).label.step q.choice (σ.setting i).hLR).retainedHistoryFactor c.cubeTest
          c.historyTests.𝔱 a ω * g ω) ((ϱ.term i).retainedState x) ∂(ϱ.term i).measure := by
  obtain ⟨hW, hc, hε⟩ := hσ₀.labelSetting_spec h
  have hW' (Ω) := (hσ.support_eq i Ω).trans (hW Ω).symm
  have hε' := (hσ.ε_eq i).trans hε.symm
  have hc' := ((hσ.coupling_eq i).trans hg₀).trans hc.symm
  have hs' : (σ.componentForm i).StateLocal := hσ.componentForm_eq i ▸ hs
  clear hσ hs
  obtain ⟨O, Km, hKm₁, form', T, hT⟩ := σ
  dsimp only at hO hKm
  subst hO hKm
  have key := σ₀.integral_recordedStepTerm_labelSetting h (hF.congr_setting hW' hε') hs' hh hint a q
    hg hgb
  rw [← recordedStepTerm_eq_of_sites_eq (hT := hT i) (σ₀.labelSetting h).2 hW' hε' hc'] at key
  exact key

variable {σ} in
/-- **The kernel identity with one kernel for each label** (Core `lem:step-term`,
`thm:step-density`; [WL] `def:construction`): for the step data of the construction, each new term
with the factor of a history and its outer variable recorded, tested against its retained state,
integrates to the kernel at the label of the old term, which is the same for all the old terms with
this label. -/
theorem IsConstruction.integral_recordedStepTerm_retainedKernel {δ : ℕ → ℝ}
    {form : ∀ i, (ϱ.term i).ComponentForm} (hσ : σ.IsConstruction δ form) (i : ϱ.Index)
    (hF : (ϱ.term i).StepFactorHyp c (σ.setting i)) (hs : (form i).StateLocal)
    (hh : (ϱ.term i).HasHistorySupport c)
    (hint : Integrable (ϱ.term i).integrand (ϱ.term i).measure) (a : ℝ)
    (q : (ϱ.term i).label.StepTermIndex hk) {g : RetainedSpace N C G (n + 1) → ℂ}
    (hg : Measurable g) (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, (((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).integrand y *
        g ((((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).retainedState y)
        ∂(((ϱ.stepOptWithFluct (some σ)).mulFactor a).term ⟨i, q⟩).measure =
      ∫ x, (ϱ.term i).integrand x * σ.retainedKernel (ϱ.term i).label q (fun ω ↦
        ((ϱ.term i).label.step q.choice (σ.setting i).hLR).retainedHistoryFactor c.cubeTest
          c.historyTests.𝔱 a ω * g ω) ((ϱ.term i).retainedState x) ∂(ϱ.term i).measure :=
  hσ.integral_recordedStepTerm_retainedKernel_of_eq hσ rfl rfl rfl i ⟨i, rfl⟩ hF hs hh hint a q hg
    hgb

end StepData

end Density

/-! ### The run of a history -/

namespace ParameterConstants.TubeSetting

variable [NeZero N] {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
  (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The step as a kernel on the retained states along the run of a history** (Core
`thm:step-density`, `lem:step-term`; [WL] `def:construction`): a term of `F_{n+1} T ϱ^h_n`, tested
against its retained state, integrates to the kernel at the label of the old term, if the numbers
of the steps up to `n` satisfy the hypotheses of the Core. -/
theorem integral_recordedStepTerm_retainedKernel_historyDensity (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    {σ : (S.historyDensity 𝔇 β x n hn.le).StepData 𝔇.c hn}
    (hσ : σ ∈ 𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn)
    (i : (S.historyDensity 𝔇 β x n hn.le).Index) (a : ℝ)
    (q : ((S.historyDensity 𝔇 β x n hn.le).term i).label.StepTermIndex hn)
    {g : RetainedSpace N S.cubeSystem G (n + 1) → ℂ} (hg : Measurable g)
    (hgb : ∃ b, ∀ ω, ‖g ω‖ ≤ b) :
    ∫ y, ((((S.historyDensity 𝔇 β x n hn.le).stepOptWithFluct (some σ)).mulFactor a).term
          ⟨i, q⟩).integrand y *
        g (((((S.historyDensity 𝔇 β x n hn.le).stepOptWithFluct (some σ)).mulFactor a).term
          ⟨i, q⟩).retainedState y)
        ∂((((S.historyDensity 𝔇 β x n hn.le).stepOptWithFluct (some σ)).mulFactor a).term
          ⟨i, q⟩).measure =
      ∫ y, ((S.historyDensity 𝔇 β x n hn.le).term i).integrand y *
        σ.retainedKernel ((S.historyDensity 𝔇 β x n hn.le).term i).label q (fun ω ↦
          (((S.historyDensity 𝔇 β x n hn.le).term i).label.step q.choice
            (σ.setting i).hLR).retainedHistoryFactor 𝔇.c.cubeTest 𝔇.c.historyTests.𝔱 a ω * g ω)
          (((S.historyDensity 𝔇 β x n hn.le).term i).retainedState y)
        ∂((S.historyDensity 𝔇 β x n hn.le).term i).measure :=
  (𝔇.isConstruction_of_mem_stepData hσ).2.2.integral_recordedStepTerm_retainedKernel i
    (S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum σ hσ i)
    (S.stateLocal_historyForm 𝔇 β x n hn.le i)
    (S.hasHistorySupport_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i)
    (S.integrable_historyDensity 𝔇 β x hR hop hx hn.le (fun j hj ↦ hnum j hj.le) i) a q hg hgb

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
