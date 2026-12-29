module

public import CoreLean.WilsonLoop.Core.StepState
public import CoreLean.WilsonLoop.Core.StepTermIntegrable

@[expose] public section

/-!
# The history of the data after a step

The history of the new data (Core, the proof of `thm:step-density`, "The history"): where the function under the operation of the new term, formed with the
integral over the inner variable (`CoreTerm.stepTermIntegrand`), does not vanish, there is an inner variable at which the integrand does not vanish. At the
field `V_n` of this inner variable the old data have a history, `χ_n(Ω_n)` does not vanish, the tests of the step pass, and `M(V_n)` is the new field; so the
new data have a history.

* `HistoryTests.StepIdentitySetting.exists_field_of_stepTermIntegrand_ne_zero`: the inner variable.
* `CoreTerm.HasOldField`: there is a field of the old term over a field of the new term.
* `CoreTerm.exists_old_field`: the field of the old term.
* `CoreTerm.hasHistory_stepTermData`: the history of the new data.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk) {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Where the integral over the inner variable does not vanish there is a fluctuation at which the integrand does not vanish**, at a choice `σ`, a field
`W ∈ 𝒲`, and an outer variable at which the outer factor does not vanish: a fluctuation in the domain, at whose field `V_n` the tests of the step pass,
`χ_n(Ω_n) ≠ 0`, and `Φ ≠ 0`. -/
theorem exists_field_of_regionInnerIntegral_ne_zero {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B) {σ : ℓ.StepChoice hk}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier} {Vout : ℓ.stepOutBonds σ.region → G.carrier} (hw : w ∈ T.regularSet σ.region Vout)
    (hS : (T.fibreStep σ w Vout).Hyp B O)
    (hχ : H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites σ.region) (H.stepNewField ℓ T.hLR σ.region w (T.outField σ.region Vout)) ≠ 0)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) (hR : σ.R = R) {Aout : σ.outerBonds Λ → LieSpace H.cubeTest.hG}
    (hAo : Aout ∈ (T.fibreStep σ w Vout).outerPreDomain Λ)
    (h0 : (T.fibreStep σ w Vout).regionOuterFactor Λ (H.ϑ n) t' (ℓ.stepInnerCubes σ \ R) R (H.stepRadius O n) Aout ≠ 0) {Φ : GField G (C.cellNum n) → E}
    (h2 : (T.fibreStep σ w Vout).regionInnerIntegral Λ (H.ϑ n)
      ((fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)) Aout ≠ 0) :
    ∃ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      H.StepTestsPass ℓ σ (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) ∧
        H.labelTest ℓ (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) ≠ 0 ∧
          Φ (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout)) ≠ 0 := by
  subst hR
  have hΛ : Λ ⊆ C.cascadeStart hk σ.region σ.R :=
    by_contra fun hΛ =>
        h0 ((T.fibreStep σ w Vout).regionOuterFactor_eq_zero_of_notMem_cascadeRegions
      (CubeSystem.notMem_cascadeRegions_of_not_subset hΛ) _ _ _ _ _)
  obtain ⟨Ain, hAin⟩ := exists_ne_zero_of_integral_ne_zero h2
  obtain ⟨hχΛ, hf⟩ := smul_ne_zero_iff.1 hAin
  have hX : refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ ⊆ ℓ.stepInnerCubes σ \ σ.R := CubeSystem.refine_subset_innerCubes_sdiff hΛ
  have hne := ne_of_eq_of_ne ((T.fibreStep σ w Vout).regionChangeIntegrand_innerOuterFluct hΛ Ain Aout hϑ t' hX σ.R fun _ ↦ (1 : ℝ))
    (smul_ne_zero h0 (smul_ne_zero hχΛ one_ne_zero))
  obtain ⟨-, hrest⟩ := smul_ne_zero_iff.1 hne
  obtain ⟨hrcw, hind⟩ := smul_ne_zero_iff.1 hrest
  have hAdom := Set.mem_of_indicator_ne_zero hind
  have hAinD : Ain ∈ boundaryDomain T.g :=
    hS.fluctDomain_subset_boundaryDomain (CubeSystem.mem_fluctDomain_of_fluctPassProduct_ne_zero hϑ hχΛ)
  have hmem := (Set.ext_iff.1 ((T.fibreStep σ w Vout).innerOuterEquiv_preimage_preDomain hΛ) (Aout, Ain)).2 ⟨hAo, hAinD⟩
  have hA' : σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout ∈ (T.fibreStep σ w Vout).preDomain :=
    (congrArg (· ∈ (T.fibreStep σ w Vout).preDomain) (Label.StepChoice.innerOuterEquiv_apply _ (Aout, Ain))).mp hmem
  have hch := (T.fibreStep σ w Vout).change_innerOuterFluct hΛ Ain Aout
  have hfF := Set.mem_of_indicator_ne_zero hf
  have hf' : T.fluctFactor σ.region Φ (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain ((T.fibreStep σ w Vout).outerField Λ Aout)) w
      (T.outField σ.region Vout) ≠ 0 := ne_of_eq_of_ne
    (Set.indicator_of_mem hfF fun A ↦ T.fluctFactor σ.region Φ A w (T.outField σ.region Vout)).symm hf
  obtain ⟨hW, hΦ⟩ := smul_ne_zero_iff.1 hf'
  have hz : T.zetaTestWeight σ w Vout ((T.fibreStep σ w Vout).change (σ.innerOuterFluct (T.fibreStep σ w Vout).P.hG Λ Ain Aout)) ≠ 0 := by
    rw [hch]
    unfold zetaTestWeight
    rw [T.stepField_fibreStep hw]
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hW)
  have hT := T.stepTestsPass_stepField_change hB hw hS hχ hA' hAdom hrcw hz
  rw [hch, T.stepField_fibreStep hw] at hT
  exact ⟨_, hfF, hT.1, hT.2, hΦ⟩

/-- **Where the function under the operation of the new term does not vanish**, `W ∈ 𝒲`, `χ_{n+1}(Ω_{n+1})` does not vanish, and there is a fluctuation in the
domain at whose field `V_n` the tests of the step pass, `χ_n(Ω_n) ≠ 0`, and `Φ ≠ 0`. -/
theorem exists_field_of_stepTermIntegrand_ne_zero {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : H.BoundaryChangeNumbers B O n T.ε) (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ ℓ.regionInnerCubes Ω)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → E} (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) :
    w ∈ T.regularSet Ω Vout ∧
      H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≠ 0 ∧
      ∃ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
        H.StepTestsPass ℓ (.ofCascade Ω R Λ) (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ∧
          H.labelTest ℓ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ≠ 0 ∧
            Φ (H.stepField ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)) ≠ 0 := by
  have hw : w ∈ T.regularSet Ω Vout := by_contra fun hw => h (stepTermIntegrand_of_notMem_regularSet hw)
  have hAo := by_contra fun hA => h (stepTermIntegrand_of_notMem_outerPreDomain (T := T) (Ω := Ω) (R := R) (t' := t') (Φ := Φ) (w := w) hA)
  have hP := mt (stepTermIntegrand_eq_zero_of_plaquetteTestProduct_eq_zero (T := T) (R := R) (t' := t') (Λ := Λ) (Φ := Φ) (Aout := Aout)) h
  rw [stepTermIntegrand_of_mem hw hAo] at h
  obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 h
  obtain ⟨h3, h0⟩ := mul_ne_zero_iff.1 h1
  have hχ := left_ne_zero_of_mul (left_ne_zero_of_mul h3)
  exact ⟨hw, hχ, T.exists_field_of_regionInnerIntegral_ne_zero hB (σ := .ofCascade Ω R Λ) hw
    (T.hyp_toBoundaryChangeStep (.ofCascade Ω R Λ)
      (T.boundaryChangeParams hN _ ((T.containsBoundaryHull_iff_stepOuter_subset _).2 hΛn)) hw hP)
          hχ hϑ (Label.StepChoice.ofCascade_R_of_subset hR) hAo h0 h2⟩

end HistoryTests.StepIdentitySetting

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C} {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

variable (hT) in
/-- **There is a field of the old term** (Core, the proof of `thm:step-density`, "The history") over the same fields of the components: a field of its history set with `χ_n(Ω_n) ≠ 0`, at whose
block field `V_n`, the field `eq:step-field`, the tests of the step pass. -/
def HasOldField (y : t.stepTermField c f T Ω R Λ) : Prop :=
    stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) ∧
    c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock c f T Ω R Λ y) ≠ 0 ∧
    ∃ A ∈ fluctDomain c.historyTests.cubeTest.hG T.g (c.historyTests.stepRadius O n), ∃ V : GField G (C.cellNum n),
      V = c.historyTests.stepField t.label T.hLR Ω (T.W Ω).sites (f.fibreData (stepTermFibre y)) T.g A (stepTermW y) (stepTermOutField y) ∧
      V ∈ GField.extensions t.haarBonds (f.rest (stepTermFibre y)) ∧ c.historyTests.StepTestsPass t.label (.ofCascade Ω R Λ) V ∧
      f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V) ∈ t.history ∧
      t.testFunction c (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V)) ≠ 0

/-- **Where the function under the operation of the new term does not vanish there is a field of the old term** (Core, the proof of `thm:step-density`, "The
history": "for almost every value of the fields of the new label the old data with `V_n` has a history for almost every such inner field, and we take one"): a
field `x` of the history set of the old term over the same fields of the components, with `χ_n(Ω_n) ≠ 0`, at whose block field `V_n`, the field `eq:step-field`,
the tests of the step pass. -/
theorem exists_old_field {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε) (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {y : t.stepTermField c f T Ω R Λ}
    (h : t.stepTermIntegrand c f T hT Ω R t' Λ y ≠ 0) :
    HasOldField hT y := by
  unfold HasOldField
  obtain ⟨hw, hχ, A, hA, hTP, -, hΦ⟩ := (T.componentFibre hT f (stepTermFibre y)).exists_field_of_stepTermIntegrand_ne_zero hB hN hΛn hR hϑ h
  refine ⟨hw, hχ, A, hA, _, rfl, ?_, hTP, ?_⟩
  · have h1 := (T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep_mem_extensions (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) A
    rwa [(T.componentFibre hT f (stepTermFibre y)).stepField_fibreStep (σ := .ofCascade Ω R Λ) hw A] at h1
  · have h1 := (smul_ne_zero_iff.1 hΦ).2
    rw [ht.reducedIntegrand_eq] at h1
    exact ⟨by_contra fun h2 => h1 (expExponent_of_notMem h2), fun h2 => h1 (expExponent_of_testFunction_eq_zero h2)⟩

/-- **The new data have a history** where there is a field of the old term (Core, the proof of `thm:step-density`, "The
history", and `def:history`(ii)). -/
theorem hasHistory_stepTermData {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S) (hf : f.StateLocal) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B) (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {y : t.stepTermField c f T Ω R Λ}
    (h : HasOldField hT y) :
    (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).HasHistory c.historyNumbers
        (t.stepTermData c f T Ω R Λ y) := by
  obtain ⟨hw, -, A, hA, V, hV, hext, hTP, hx, hχ⟩ := h
  refine (Label.Formation.hasHistory_step _ _ _ _ _).2 ⟨V, fun b hb => ?_, fun b hb => ?_, ?_, ?_, hTP⟩
  · -- the field is `V^{out}_n` off the bonds of the step
    rw [stepTermData_self, hV]
    refine c.historyTests.stepField_apply_of_notMem fun hs => ?_
    obtain ⟨-, h1, h2⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hΩ := (Label.step_Ω_succ (.ofCascade Ω R Λ) T.hLR).symm.subset
    rcases C.mem_stepBonds.1 hs with h3 | h3
    exacts [h1 (hΩ h3), h2 (hΩ h3)]
  · -- the average of the field is the new field
    have hp := (T.componentFibre hT f (stepTermFibre y)).isStepCoordinatePoint_stepRadius hw
    have hA' := (T.componentFibre hT f (stepTermFibre y)).norm_lieForm_stepScaledFluct_le Ω hA
    have hM := c.historyTests.stepAverage_stepField hp hA'
    rw [hV]
    exact congrFun (congrFun (hM.trans (Data.withStep_succ ..).symm) b.1) b.2
  · refine (Label.Formation.hasHistory_congr _ fun j hj b hb => ?_).1 (ht.hasHistories _ hx)
    rw [hf.data_fibrePoint_restrict _ hext]
    rcases lt_trichotomy j n with hjn | rfl | hjn
    · rw [Function.update_of_ne hjn.ne, Function.update_of_ne hjn.ne, stepTermData_of_lt y hjn]
    · rw [Function.update_self, Function.update_self]
    · rw [t.label.layerBonds_of_lt hj hjn] at hb
      exact absurd hb (notMem_empty _)
  · have h1 : t.toBlock (f.fibrePoint (stepTermFibre y) (GField.restrict t.haarBonds V)) = V := by
      rw [toBlock_fibrePoint, GField.glue_restrict_of_mem_extensions hext]
    rw [← h1]
    exact hχ

end CoreTerm

end WilsonLoop

end CoreLean

end
