module

public import CoreLean.WilsonLoop.Core.CarriedFactor

/-!
# The new terms of a step have their history sets — `def:density`(iv), `lem:step-term`

The new term of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`) carries
the history set `CoreTerm.stepTermHistory`: the fields at which `W ∈ 𝒲` and the inner fields `A^in`
which give the data a history of the kind `def:history`(ii) have positive measure.  This file proves
the two properties which the next step and the operation `𝐑` read off it (Core, the proof of
`lem:step-term`, "The history"): the data have a history at its points, and the integrand vanishes
off it and where `χ_{n+1}(Ω_{n+1})` does, if the old term has these properties.

## Main statements

* `CoreTerm.HasHistories.newStepTerm`: the data of a new term have a history at the points of
  its history set (the clause `IsDensityTerm.hasHistories`).
* `CoreTerm.HasHistorySupport.newStepTerm`: a new term is carried by its history set and the support
  of `χ_{n+1}(Ω_{n+1})`, under the hypotheses with which the step carries a factor.
* `Density.hasHistories_term_step`, `Density.hasHistorySupport_term_step`: the same for the
  terms of the step on a density; `Density.hasHistories_term_stepOpt`,
  `Density.hasHistorySupport_term_stepOpt`: with optional step data.

## Implementation notes

* **Where the Core says almost everywhere.**  The Core shows that almost every field of the new term
  at which its integrand does not vanish has a history.  Here the integrand does not vanish only at
  fields of the history set, at every field: the integrand is an integral over `A^in`, and an
  integral which does not vanish has an integrand which does not vanish on a set of positive measure
  (`HistoryTests.StepIdentitySetting.volume_historyInnerFields_ne_zero`).
* **The clause `IsDensityTerm.ae_history` is not proved.**  It asks that almost every field at which
  the weight and `χ_{n+1}(Ω_{n+1})` do not vanish lies in the history set.  In the Core the tests of
  the step are factors of the measures `τ_X`, so that the fields at which they fail are null.  Here
  the weight of the new term carries the tests which read the new fields only
  (`CoreTerm.stepTermWeight`), but the factors `ζ(Ω^c_{n+1})` and `χ_n(Ω_n \ Ω^∼_{n+1})` of the
  operation are read inside the integral over the inner variable, and the old term's weight is
  read there too (ledger).

## References

* Core, `def:history`(ii), `def:density`(iv), `lem:step-term` and its proof, `thm:step-density`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {hk : n < C.k}

/-- **Where the function under the operation of a new term does not vanish, the inner fields with a
history have positive measure** (Core, the proof of `lem:step-term`, "The history"), at a fibre and
for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`: `W ∈ 𝒲`, `χ_{n+1}(Ω_{n+1}) ≠ 0`, and
`historyInnerFields` for the support of `Φ` has positive measure
(`volume_historyInnerFields_ne_zero`; the hypotheses of `prop:boundary-change` hold at the step of
the fibre, as the plaquette tests do not vanish at its reference field). -/
theorem HistoryTests.StepIdentitySetting.volume_ne_zero_of_stepTermIntegrand_ne_zero
    {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ℓ : Label C n}
    {T : H.StepIdentitySetting O K hr hG eMc ℓ hk} {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : ℓ.newRegions hk} (hΛn : T.ContainsBoundaryHull Ω)
    {R : Finset (C.s (n + 1) hk).Idx} (hR : R ⊆ ℓ.regionInnerCubes Ω) {t' : ℝ≥0∞}
    {Λ : Finset (C.r (n + 1) hk).Idx} {Φ : GField G (C.cellNum n) → E}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
    (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) :
    w ∈ T.regularSet Ω Vout ∧
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0 ∧
      volume (T.historyInnerFields (.ofCascade Ω R Λ) Λ (Function.support Φ) w Vout Aout) ≠ 0 := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · exact absurd (stepTermIntegrand_of_notMem_regularSet hw) h
  by_cases hAout : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · exact absurd (stepTermIntegrand_of_notMem_outerPreDomain hAout) h
  have hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion Ω)
      (T.fibreField Ω w (T.outField Ω Vout)) ≠ 0 :=
    fun hP ↦ h (stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero hP)
  have hΛ : Λ ⊆ C.cascadeStart hk Ω R := by
    by_contra hΛ
    exact h (stepTermIntegrand_eq_zero_of_notMem_cascadeRegions
      (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ))
  rw [stepTermIntegrand_of_mem hw hAout] at h
  obtain ⟨hc, hI⟩ := smul_ne_zero_iff.1 h
  have hχ := regionTest_ne_zero_of_stepOuterWeight_ne_zero (left_ne_zero_of_mul hc)
  exact ⟨hw, hχ, volume_historyInnerFields_ne_zero (σ := .ofCascade Ω R Λ) hB hw
    (T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ) (T.boundaryChangeParams hN _ hΛn) hw hP) hχ hϑ
    (Label.StepChoice.ofCascade_R_of_subset hR) hΛ hAout (right_ne_zero_of_mul hc) hI⟩

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}

/-- **The data of the new term have a history at the points of its history set** (Core,
`def:history`(ii), the proof of `lem:step-term`, "The history"): a set of positive measure is not
empty, and at one of its inner fields the field `V_n(A^in + A^out)` is the gauge field which
`def:history`(ii) asks for (`StepIdentitySetting.hasHistory_stepNewData_of_mem`).  The data of the
old term with this field are those of the old term at a field of its history set, by
`StateLocal`. -/
theorem hasHistory_of_mem_stepTermHistory (hf : f.StateLocal) (ht : t.HasHistories c)
    {y : t.stepTermField c f T Ω R Λ} (hy : y ∈ t.stepTermHistory c f T hT Ω R Λ) :
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).HasHistory c.historyNumbers
      (t.stepTermData c f T Ω R Λ y) := by
  obtain ⟨hw, hv⟩ := hy
  obtain ⟨Ain, hAin⟩ := nonempty_of_measure_ne_zero hv
  exact (T.componentFibre hT f (stepTermFibre y)).hasHistory_stepNewData_of_mem
    (N₀ := c.historyNumbers) (.ofCascade Ω R Λ)
    (fun V hV hVF ↦ hf.data_fibrePoint_restrict _ hVF ▸ ht _ hV) hw hAin

/-- **The data of the new term have a history at the points of its history set**: the clause
`IsDensityTerm.hasHistories` for `newStepTerm` (`hasHistory_of_mem_stepTermHistory`). -/
theorem HasHistories.newStepTerm (ht : t.HasHistories c) (hf : f.StateLocal) :
    (t.newStepTerm c f T hT Ω R t' Λ).HasHistories c :=
  fun _ hy ↦ hasHistory_of_mem_stepTermHistory hf ht hy

/-- **Where the integrand of the new term does not vanish, the field lies in its history set and
`χ_{n+1}(Ω_{n+1})` does not vanish** (Core, the proof of `lem:step-term`, "The history"), for a set
`𝖱` of cubes of `Ω^{∼-1}_{n+1}` and an old term with this property: the reduced integrand `Φ` does
not vanish only at fields of the history set of the old term
(`HasHistorySupport.mem_history_of_reducedIntegrand_ne_zero`), and the inner fields at which it does
not vanish and the tests pass have positive measure
(`StepIdentitySetting.volume_historyInnerFields_ne_zero`). -/
theorem HasHistorySupport.mem_stepTermHistory (hs : t.HasHistorySupport c)
    (h : t.StepFactorHyp c T) (hR : R ⊆ t.label.regionInnerCubes Ω)
    {y : t.stepTermField c f T Ω R Λ} (hy : t.stepTermIntegrand c f T hT Ω R t' Λ y ≠ 0) :
    y ∈ t.stepTermHistory c f T hT Ω R Λ ∧
      c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 := by
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  obtain ⟨hw, hχ, hv⟩ := StepIdentitySetting.volume_ne_zero_of_stepTermIntegrand_ne_zero
    (T := T.componentFibre hT f (stepTermFibre y)) hB hN h.ϑ_le (h.boundaryHull_subset Ω) hR hy
  have hsub : Function.support (f.fibreReducedIntegrand c (stepTermFibre y)) ⊆
      {V | f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V) ∈ t.history} :=
    fun V hV ↦ (hs.mem_history_of_reducedIntegrand_ne_zero (right_ne_zero_of_smul hV)).1
  exact ⟨⟨hw, fun h0 ↦ hv (measure_mono_null ((T.componentFibre hT f
    (stepTermFibre y)).historyInnerFields_mono (.ofCascade Ω R Λ) Λ _ _ _ hsub) h0)⟩, hχ⟩

/-- **A new term is carried by its history set and the support of `χ_{n+1}(Ω_{n+1})`** (Core,
`def:density`(iv), the proof of `lem:step-term`, "The history"), if the old term is carried by its
history set and the support of `χ_n(Ω_n)`, under the hypotheses with which the step carries a factor
and for a set `𝖱` of cubes of `Ω^{∼-1}_{n+1}`. -/
theorem HasHistorySupport.newStepTerm (hs : t.HasHistorySupport c) (h : t.StepFactorHyp c T)
    (hR : R ⊆ t.label.regionInnerCubes Ω) :
    (t.newStepTerm c f T hT Ω R t' Λ).HasHistorySupport c := by
  intro y hy
  rw [integrand_newStepTerm_of_measurable (h.measurable hT Ω R Λ)] at hy
  have h' := hs.mem_stepTermHistory h hR hy
  refine ⟨h'.1, ?_⟩
  rw [testFunction, labelTest, label_newStepTerm, Label.densityTestRegion_step]
  exact h'.2

end CoreTerm

/-! ### The step on a density -/

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {σ : ϱ.StepData c hk}

/-- **The data of the terms of `T ϱ_n` have a history at the points of their history sets** (Core,
`def:density`(iv) for `thm:step-density`), if those of the terms of `ϱ_n` have and their state off
the Haar block reads the fields of the components. -/
theorem hasHistories_term_step (hf : ∀ i, (σ.componentForm i).StateLocal)
    (hϱ : ∀ i, (ϱ.term i).HasHistories c) (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).HasHistories c :=
  (hϱ p.1).newStepTerm (hf p.1)

/-- **The terms of `T ϱ_n` are carried by their history sets and the supports of their test
functions** (Core, `def:density`(iv) for `thm:step-density`), if those of `ϱ_n` are, under the
hypotheses with which the step carries a factor. -/
theorem hasHistorySupport_term_step (hf : ∀ i, (ϱ.term i).StepFactorHyp c (σ.setting i))
    (hs : ∀ i, (ϱ.term i).HasHistorySupport c) (p : (ϱ.step σ).Index) :
    ((ϱ.step σ).term p).HasHistorySupport c :=
  (hs p.1).newStepTerm (hf p.1) p.2.R_subset

/-- **The data of the terms of `T ϱ` have a history at the points of their history sets** (Core,
`def:density`(iv), `lem:step-term`), if those of the terms of `ϱ` have and the forms of the step
data are local (`hasHistories_term_step`); without step data `T ϱ` has no terms. -/
theorem hasHistories_term_stepOpt {o : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ ∈ o, ∀ i, (σ.componentForm i).StateLocal) (h : ∀ i, (ϱ.term i).HasHistories c) :
    ∀ p, ((ϱ.stepOpt o).term p).HasHistories c :=
  forall_term_stepOpt (p := (·.HasHistories c)) fun σ hσ' ↦ hasHistories_term_step (hσ σ hσ') h

/-- **The terms of `T ϱ` are carried by their history sets** (Core `lem:step-term`,
`def:density`(iv)) and the supports of their test functions, if those of `ϱ` are and the step data
carry bounded factors (`hasHistorySupport_term_step`); without step data `T ϱ` has no terms. -/
theorem hasHistorySupport_term_stepOpt {o : Option (ϱ.StepData c hk)}
    (hσ : ∀ σ ∈ o, σ.FactorHyp) (h : ∀ i, (ϱ.term i).HasHistorySupport c) :
    ∀ p, ((ϱ.stepOpt o).term p).HasHistorySupport c :=
  forall_term_stepOpt (p := (·.HasHistorySupport c)) fun σ hσ' ↦
    hasHistorySupport_term_step (hσ σ hσ') h

end Density

end WilsonLoop

end CoreLean
