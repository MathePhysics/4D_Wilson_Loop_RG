module

public import CoreLean.WilsonLoop.Core.StepTermWeight
public import CoreLean.WilsonLoop.Core.StepHistory
public import CoreLean.WilsonLoop.Core.StepState

@[expose] public section

/-!
# The history set and the integrand of the new term

Core, `def:density`(iv), `eq:density`, and the proof of `thm:step-density` ("The history"): the measure of the new term carries the weights of the components of
`Z_{n+1}` (`StepComponentForm`), so its integrand is the function under the operation of the step divided by these weights. Its history set consists of the
fields at which this function does not vanish and which lie in a set `Q` of almost every field, up to a null set which makes it Borel. On `Q` the function is
`χ_{n+1}(Ω_{n+1})` times the weights times `e^A`, so that the integrand is `χ_{n+1}(Ω_{n+1}) e^A` on the history set.

* `Label.densityTestRegion_step`, `CoreTerm.testFunction_stepNewTerm`: the test function of the new term is `χ_{n+1}(Ω_{n+1})`.
* `CoreTerm.stepNewHistory`, `CoreTerm.stepNewIntegrand`: the set and the integrand.
* `CoreTerm.stepNewIntegrand_eq`: `eq:density`; `CoreTerm.ae_mem_stepNewHistory`: almost every field with `χ_{n+1}(Ω_{n+1}) ≠ 0` lies in the set;
  `CoreTerm.hasHistory_of_mem_stepNewHistory`: its data have a history.
* `CoreTerm.complexIntegral_stepNewTerm`: the integral of the new term is that of the function under the operation.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

/-- A step forms no relic region, so the test region of the new label is `Ω_{n+1}`. -/
theorem Label.densityTestRegion_step {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) :
    (ℓ.step σ hLR).densityTestRegion = (C.r (n + 1) hk).unionSites σ.region := by
  rw [Label.densityTestRegion_eq_Ω _ (Finset.eq_empty_of_forall_notMem fun r hr => ?_), Label.step_Ω_succ]
  obtain ⟨h1, h2⟩ := Label.mem_relicsAt.1 hr
  have h3 : r.1 ≤ n := (ℓ.relic_scale r h1).2
  omega

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} (hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ)
  (w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)) (hT : T.HasReferenceFamilies) (t' : ℝ≥0∞) (Q : Set (t.stepTermField c f T Ω R Λ))

variable (D) in
/-- **The history set of the new term**: the fields of `Q` at which the function under the operation of the step does not vanish, up to a null set. -/
def stepNewHistory : Set (t.stepTermField c f T Ω R Λ) :=
  {y | t.stepTermIntegrand c D f T hT Ω R t' Λ y ≠ 0} ∩ (toMeasurable (t.stepTermMeasure c f T Ω R Λ) Qᶜ)ᶜ

variable (D) in
/-- **The integrand of the new term**: the function under the operation of the step divided by the weights of the components, on the history set. -/
def stepNewIntegrand : t.stepTermField c f T Ω R Λ → ℂ :=
  (stepNewHistory D hT t' Q).indicator fun y => t.stepTermIntegrand c D f T hT Ω R t' Λ y / ((w.total hΛ y : ℝ≥0) : ℂ)

variable {hT t' Q}

theorem mem_of_mem_stepNewHistory {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ stepNewHistory D hT t' Q) :
    t.stepTermIntegrand c D f T hT Ω R t' Λ y ≠ 0 ∧ y ∈ Q :=
  ⟨hy.1, by_contra fun h => hy.2 (subset_toMeasurable _ _ h)⟩

theorem measurableSet_stepNewHistory (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ)) : MeasurableSet (stepNewHistory D hT t' Q) :=
  (hm (measurableSet_singleton 0).compl).inter (measurableSet_toMeasurable _ _).compl

theorem measurable_stepNewIntegrand (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ)) : Measurable (stepNewIntegrand D hΛ w hT t' Q) :=
  (hm.div (Complex.measurable_ofReal.comp (measurable_coe_nnreal_real.comp (w.measurable_total hΛ)))).indicator (measurableSet_stepNewHistory hm)

/-- Almost every field at which the function under the operation does not vanish lies in the history set. -/
theorem ae_mem_stepNewHistory_of_ne_zero (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q) :
    ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, t.stepTermIntegrand c D f T hT Ω R t' Λ y ≠ 0 → y ∈ stepNewHistory D hT t' Q := by
  have h : (t.stepTermMeasure c f T Ω R Λ) (toMeasurable (t.stepTermMeasure c f T Ω R Λ) Qᶜ) = 0 := (measure_toMeasurable _).trans hQ
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with y hy h0
  exact ⟨h0, hy⟩

/-- The test function of the new term is `χ_{n+1}(Ω_{n+1})`. -/
theorem testFunction_stepNewTerm {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F} {𝒜 : TermAction N C t.Pending}
    {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} (y : t.stepTermField c f T Ω R Λ) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).testFunction c y =
      c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) :=
  congrArg (fun X => c.historyTests.regionTest (n + 1) hk X (t.stepTermToBlock c f T Ω R Λ y)) (t.label.densityTestRegion_step (.ofCascade Ω R Λ) T.hLR)

/-- **`eq:density` for the new term**: if on `Q` the function under the operation is `χ_{n+1}(Ω_{n+1})` times the weights times `e^A`, the integrand is
`χ_{n+1}(Ω_{n+1}) e^A` on the history set and zero elsewhere. -/
theorem stepNewIntegrand_eq {A : t.stepTermField c f T Ω R Λ → ℂ}
    (hA : ∀ y ∈ Q, t.stepTermIntegrand c D f T hT Ω R t' Λ y =
      (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) * ((w.total hΛ y : ℝ≥0) : ℝ)) • Complex.exp (A y))
    (y : t.stepTermField c f T Ω R Λ) :
    stepNewIntegrand D hΛ w hT t' Q y = (stepNewHistory D hT t' Q).indicator
      (fun y => coreIntegrand (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y)) (A y)) y := by
  unfold stepNewIntegrand
  by_cases hy : y ∈ stepNewHistory D hT t' Q
  · obtain ⟨h0, hyQ⟩ := mem_of_mem_stepNewHistory hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    have h1 := hA y hyQ
    have hw : (((w.total hΛ y : ℝ≥0) : ℝ) : ℂ) ≠ 0 := fun h => h0 (by
      rw [h1, Complex.ofReal_eq_zero.1 h, mul_zero, zero_smul])
    rw [h1, coreIntegrand, Complex.real_smul, Complex.ofReal_mul]
    exact (congrArg (fun z : ℂ => z / _) (mul_right_comm _ _ _)).trans (mul_div_cancel_right₀ _ hw)
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]

/-- **Almost every field of the new term at which `χ_{n+1}(Ω_{n+1})` does not vanish lies in the history set**, for the measure with the weights. -/
theorem ae_mem_stepNewHistory (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q) {A : t.stepTermField c f T Ω R Λ → ℂ}
    (hA : ∀ y ∈ Q, t.stepTermIntegrand c D f T hT Ω R t' Λ y =
      (c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) * ((w.total hΛ y : ℝ≥0) : ℝ)) • Complex.exp (A y)) :
    ∀ᵐ y ∂(t.stepTermMeasure c f T Ω R Λ).withDensity fun y => (w.total hΛ y : ℝ≥0∞),
      c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 → y ∈ stepNewHistory D hT t' Q := by
  refine (ae_withDensity_iff (w.measurable_total hΛ).coe_nnreal_ennreal).2 ?_
  filter_upwards [ae_mem_stepNewHistory_of_ne_zero (D := D) (hT := hT) (t' := t') hQ, hQ] with y h1 h2 hw hχ
  refine h1 ?_
  rw [hA y h2]
  exact smul_ne_zero (mul_ne_zero hχ (NNReal.coe_ne_zero.2 (ENNReal.coe_ne_zero.1 hw))) (Complex.exp_ne_zero _)

/-- **The data of the new term have a history at the fields of the history set.** -/
theorem hasHistory_of_mem_stepNewHistory {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hf : f.StateLocal) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ stepNewHistory D hT t' Q) :
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).HasHistory c.historyTests (t.stepTermData c f T Ω R Λ y) :=
  hasHistory_stepTermData ht hf hB hN hΛn hR hϑ (exists_old_field hB hN hΛn hR hϑ hy.1)

/-- **The integral of the new term is that of the function under the operation of the step**, against every function of the block field. -/
theorem complexIntegral_stepNewTerm (hm : Measurable (t.stepTermIntegrand c D f T hT Ω R t' Λ)) (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c D f T hT Ω R t' Λ y = 0) {𝒜 : TermAction N C t.Pending}
    {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S} (g : GField G (C.cellNum (n + 1)) → ℂ) :
    (stepNewTerm hΛ w (stepNewIntegrand D hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm) 𝒜 S hS).complexIntegral g =
      ∫ y, t.stepTermIntegrand c D f T hT Ω R t' Λ y • g (t.stepTermToBlock c f T Ω R Λ y) ∂t.stepTermMeasure c f T Ω R Λ := by
  refine (integral_withDensity_eq_integral_smul (w.measurable_total hΛ) _).trans (integral_congr_ae ?_)
  filter_upwards [ae_mem_stepNewHistory_of_ne_zero (D := D) (hT := hT) (t' := t') hQ, hQ] with y h1 h2
  change w.total hΛ y • (stepNewIntegrand D hΛ w hT t' Q y • g (t.stepTermToBlock c f T Ω R Λ y)) = _
  unfold stepNewIntegrand
  by_cases h0 : t.stepTermIntegrand c D f T hT Ω R t' Λ y = 0
  · rw [Set.indicator_of_notMem (fun h : y ∈ stepNewHistory D hT t' Q => h.1 h0), h0, zero_smul, smul_zero]
  · have h3 : ((w.total hΛ y : ℝ≥0) : ℂ) ≠ 0 := fun h => h0 (hw y h2 (NNReal.coe_eq_zero.1 (Complex.ofReal_eq_zero.1 h)))
    rw [Set.indicator_of_mem (h1 h0), NNReal.smul_def, ← smul_assoc, Complex.real_smul]
    exact congrArg (· • _) (mul_div_cancel₀ _ h3)

end CoreTerm

end WilsonLoop

end CoreLean

end
