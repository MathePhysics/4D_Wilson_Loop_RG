module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw

/-!
# Independence of the auxiliary choices in a step

For a fixed old term and marks `(Ω, R, Λ)` (Core `lem:step-gluing`), compare the terms in
`lem:step-term` before the operation of `thm:r-operation`. Changing the numbers of
`lem:old-tests` preserves the integrand. The regularity threshold may also change when the
old data are regular at the smaller threshold. The step reads the density constants only
through the history numbers and the minimiser. With no large components, even the choice of
component form leaves the joint law unchanged.

These comparisons concern one summand of `thm:step-density`. They allow the runs in [WL]
`thm:densities` to use different auxiliary choices without comparing expansions of
`eq:step-exponent`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal NNReal
noncomputable section
namespace CoreLean.WilsonLoop
open Cubes CubeGrid DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {n : ℕ} {hk : n < C.k} {O : OldTestsConstants}

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

/-! ## The regularity threshold -/

section Regularity

variable {O' : OldTestsConstants}
  {T₁ : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
  {T₂ : c.historyTests.StepIdentitySetting O' c.minimiser c.hr c.hG c.eMc t.label hk}
  (hT₁ : T₁.HasReferenceFamilies) (hT₂ : T₂.HasReferenceFamilies)
  (hW : T₁.W = T₂.W) (hε : T₁.ε ≤ T₂.ε)

/-- Core `lem:old-tests` (ii) applied at the first threshold to the old field supplied by
the second setting. -/
private theorem mem_regularSet_of_hasOldField (hf : f.StateLocal)
    (hreg : t.DataRegularAtStep c (fun U ↦ (T₁.W U).sites) (c.historyTests.newDataConstant T₁.ε))
    {y : t.stepTermField c f T₂ Ω R Λ} (h : HasOldField hT₂ y) :
    stepTermW y ∈ (T₁.componentFibre hT₁ f (stepTermFibre y)).regularSet Ω (stepTermVout y) := by
  obtain ⟨hw, -, A, hA, V, hV, hext, hTP, hx, hχ⟩ := h
  have h₁ := hreg _ hx hχ (.ofCascade Ω R Λ) (by
    rw [hf.data_fibrePoint_restrict _ hext, Function.update_self]
    exact hTP)
  rw [hf.data_fibrePoint_restrict _ hext] at h₁
  have hVo : V ∈ GField.extensions (C.stepBonds hk Ω) (stepTermOutField y) :=
    hV ▸ stepField_mem_extensions _ A
  have hnear := (T₁.componentFibre hT₁ f (stepTermFibre y)).isNearReference
    (.ofCascade Ω R Λ) (Vout := stepTermVout y) hVo hTP h₁
  have hav := hnear.mem_regularSet
  have hp := (T₂.componentFibre hT₂ f (stepTermFibre y)).isStepCoordinatePoint_stepRadius hw
  have hA' := (T₂.componentFibre hT₂ f (stepTermFibre y)).norm_lieForm_stepScaledFluct_le Ω hA
  have hM : stepAverage C.toScales c.historyTests.cubeTest.hr n hk V =
      c.historyTests.stepNewField t.label T₂.hLR Ω (stepTermW y) (stepTermOutField y) := by
    rw [hV]
    exact c.historyTests.stepAverage_stepField hp hA'
  change GField.restrict (t.label.stepCoordinateSets T₂.hLR Ω).coarse
    (stepAverage C.toScales c.historyTests.cubeTest.hr n hk V) ∈ _ at hav
  rw [hM, stepNewField, GField.restrict_glue] at hav
  exact hav

include hW hε in
/-- The regular sets in Core `lem:step-term` grow with the regularity threshold. -/
private theorem mem_regularSet_mono {y : t.stepTermField c f T₂ Ω R Λ}
    (hw : stepTermW y ∈
      (T₁.componentFibre hT₁ f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    stepTermW y ∈ (T₂.componentFibre hT₂ f (stepTermFibre y)).regularSet Ω (stepTermVout y) := by
  change IsRegularData _ (t.label.stepSeq T₁.hLR Ω) (T₁.W Ω).sites _ _ at hw
  rw [show (T₁.W Ω).sites = (T₂.W Ω).sites from congrArg (fun W ↦ (W Ω).sites) hW] at hw
  exact hw.mono (c.historyTests.newDataConstant_mono (add_pos one_pos T₁.hyp.numbers.κs_pos) hε)

end Regularity

/-- On the smaller regular set the formulas in Core `lem:step-term` coincide. -/
private theorem stepTermIntegrand_eq_on_regularSet
    {T₁ T₂ : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    (hT₁ : T₁.HasReferenceFamilies) (hT₂ : T₂.HasReferenceFamilies)
    (hW : T₁.W = T₂.W) (hg : T₁.g = T₂.g) (hε : T₁.ε ≤ T₂.ε)
    (y : t.stepTermField c f T₂ Ω R Λ)
    (h₁ : stepTermW y ∈
      (T₁.componentFibre hT₁ f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    t.stepTermIntegrand c f T₁ hT₁ Ω R t' Λ y = t.stepTermIntegrand c f T₂ hT₂ Ω R t' Λ y := by
  have h₂ := mem_regularSet_mono hT₁ hT₂ hW hε (y := y) h₁
  cases T₂
  dsimp only at hg hW
  subst_vars
  unfold CoreTerm.stepTermIntegrand
  let S := T₁.componentFibre hT₁ f (stepTermFibre y)
  by_cases hA : stepTermAout y ∈
      (S.fibreStep (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y)).outerPreDomain Λ
  · rw [StepIdentitySetting.stepTermIntegrand_of_mem h₁ hA]
    exact (StepIdentitySetting.stepTermIntegrand_of_mem h₂ hA).symm
  · exact (StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain hA).trans
      (StepIdentitySetting.stepTermIntegrand_of_notMem_outerPreDomain
        (T := StepIdentitySetting.componentFibre _ hT₂ f (stepTermFibre y)) hA).symm

/-- In Core `lem:step-term`, enlarging the regularity threshold does not change the integrand
if the old data are regular at the smaller threshold. -/
theorem stepTermIntegrand_eq_of_ε_le {D : DensityCouplings N C} {Sp : DensitySpaces N C}
    (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal)
    {T₁ T₂ : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    (hT₁ : T₁.HasReferenceFamilies) (hT₂ : T₂.HasReferenceFamilies)
    (hW : T₁.W = T₂.W) (hg : T₁.g = T₂.g) (hε : T₁.ε ≤ T₂.ε)
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T₂.ε)
    {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
    (hΛn : t.label.stepOuter Ω ⊆ (T₂.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hreg : t.DataRegularAtStep c (fun Ω ↦ (T₁.W Ω).sites) (c.historyTests.newDataConstant T₁.ε))
    (y : t.stepTermField c f T₂ Ω R Λ) :
    t.stepTermIntegrand c f T₁ hT₁ Ω R t' Λ y = t.stepTermIntegrand c f T₂ hT₂ Ω R t' Λ y := by
  by_cases hw : stepTermW y ∈
      (T₁.componentFibre hT₁ f (stepTermFibre y)).regularSet Ω (stepTermVout y)
  · exact stepTermIntegrand_eq_on_regularSet hT₁ hT₂ hW hg hε y hw
  · refine (StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet hw).trans (by_contra ?_)
    intro h
    exact hw (mem_regularSet_of_hasOldField hT₁ hT₂ hf hreg
      (exists_old_field ht hB hN hΛn hR hϑ (Ne.symm h)))

/-- The support condition in Core `lem:old-tests` (i) suffices at order zero since the
regularity constant of the step is at least twice the old plaquette threshold. -/
theorem dataRegularAtStep_of_order_zero (h0 : n = 0)
    (T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk)
    (hW : ∀ U, (T.W U).sites ⊆ (C.r (n + 1) hk).unionSites (enlarge (U : Finset _))) :
    t.DataRegularAtStep c (fun U ↦ (T.W U).sites) (c.historyTests.newDataConstant T.ε) := by
  refine dataRegularAtStep_zero T.minimiserSetting T.isOldTestsConstants
    T.usesMeanTransports.usesAxialOrMeanTransports h0 T.hyp.numbers hW ?_
  have hp := T.oldTestsParams default
  have hε := ENNReal.toReal_le_of_le_ofReal (hp.pos T.hyp.numbers).le hp.ε_le
  have hκ := T.hyp.numbers.κs_pos
  have hL : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  unfold HistoryTests.newDataConstant
  calc
    _ ≤ 2 * 1 * (1 + 0) * T.ε := by simpa using mul_le_mul_of_nonneg_left hε zero_le_two
    _ ≤ _ := by
      have := hp.pos T.hyp.numbers
      gcongr

/-- At order zero, Core `lem:old-tests` supplies the required regularity for `lem:step-term`
on the enlarged first region. -/
theorem stepTermIntegrand_eq_of_order_zero (h0 : n = 0) {D : DensityCouplings N C}
    {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal)
    {T₁ T₂ : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    (hT₁ : T₁.HasReferenceFamilies) (hT₂ : T₂.HasReferenceFamilies)
    (hW : T₁.W = T₂.W) (hg : T₁.g = T₂.g) (hε : T₁.ε ≤ T₂.ε)
    (hW₀ : ∀ Ω, (T₁.W Ω).sites ⊆ (C.r (n + 1) hk).unionSites (enlarge (Ω : Finset _)))
    {B : BoundaryChangeConstants} (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T₂.ε)
    {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
    {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
    (hΛn : t.label.stepOuter Ω ⊆ (T₂.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (y : t.stepTermField c f T₂ Ω R Λ) :
    t.stepTermIntegrand c f T₁ hT₁ Ω R t' Λ y = t.stepTermIntegrand c f T₂ hT₂ Ω R t' Λ y := by
  refine stepTermIntegrand_eq_of_ε_le ht hf hT₁ hT₂ hW hg hε hB hN hΛn hR hϑ
    (dataRegularAtStep_of_order_zero h0 T₁ hW₀) y

end CoreTerm

/-! ## The radius of the fluctuation domain -/

namespace HistoryTests.StepIdentitySetting

open GaugeGroup
open scoped Matrix.Norms.L2Operator

variable {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ℓ : Label C n}
  {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}

/-- Core `lem:old-tests` (ii) bounds a fluctuation in any valid coordinate chart once the
new data are regular and the tests pass. The chart radius need not be the test radius. -/
private theorem mem_fluctDomain_of_stepTestsPass {σ : ℓ.StepChoice hk}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier} {a : ℝ}
    (hp : H.IsStepCoordinatePoint ℓ T.hLR σ.region (T.W σ.region).sites T.V T.ε a w
      (T.outField σ.region Vout))
    {A : ℓ.regionUnitBonds σ.region → LieSpace H.cubeTest.hG}
    (hA : ‖lieForm H.cubeTest.hG _ (H.stepScaledFluct ℓ T.hLR σ.region T.g A)‖ ≤ a)
    (hpass : H.StepTestsPass ℓ σ
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout))) :
    A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) := by
  have hnew : H.OldTestsNewRegular O ℓ σ T.hLR
      (H.stepField ℓ T.hLR σ.region (T.W σ.region).sites T.V T.g A w (T.outField σ.region Vout))
      T.V (T.support σ) T.ε :=
    { T.oldTestsParams σ with
      isRegularData := by
        rw [support_sites, Label.toDomainSeq_step]
        exact H.isRegularData_afterStep_stepField hp hA }
  have hM : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc := by
    rw [T.minimiserSetting.cubeTest_eq]
    exact (Nat.le_mul_of_pos_left _ K.R₂_pos).trans T.minimiserSetting.R₂_mul_M₁_le
  have hm := T.minimiserSetting.minimiserHyp T.minimiserSetting.eMc_le_eM _ (T.support σ)
  have hold := T.holds.oldTestsRegular_of_new T.hyp.numbers hpass hnew hM hm.a₀v_nonneg hm.a₀v_le
  exact (T.isNearReference σ (Vout := Vout) (stepField_mem_extensions _ A) hpass
    hold.isRegularData).mem_fluctDomain hp hA

variable {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : GField G (C.cellNum n) → E}

/-- At a nonzero contribution to Core `lem:step-term`, an inner field with a history puts
the outer field in both domains of `lem:old-tests`. -/
private theorem stepTermIntegrand_eq_of_ne_zero {O' : OldTestsConstants}
    {S : H.StepIdentitySetting O' K hr hG eMc ℓ hk}
    (hW : T.W = S.W) (hg : T.g = S.g) (hV : T.V = S.V) (hF : T.F = S.F)
    {B : BoundaryChangeConstants} (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : H.BoundaryChangeNumbers B O n T.ε)
    (hΛn : ℓ.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ ℓ.regionInnerCubes Ω)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n))
    (hϑ' : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O' n))
    (hw' : w ∈ S.regularSet Ω Vout)
    (h : T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout ≠ 0) :
    T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout = S.stepTermIntegrand Ω R t' Λ Φ w Vout Aout := by
  obtain ⟨hw, -, hv⟩ := volume_ne_zero_of_stepTermIntegrand_ne_zero hB hN hϑ
    ((T.containsBoundaryHull_iff_stepOuter_subset _).2 hΛn) hR h
  obtain ⟨Ain, hA, -, -, hpass⟩ := nonempty_of_measure_ne_zero hv
  have hAo : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ :=
    by_contra fun ho ↦ h (stepTermIntegrand_of_notMem_outerPreDomain ho)
  have hA' : T.innerFluct (.ofCascade Ω R Λ) Λ w Vout Aout Ain ∈
      fluctDomain H.cubeTest.hG T.g (H.stepRadius O' n) := by
    have hp : H.IsStepCoordinatePoint ℓ S.hLR Ω (S.W Ω).sites S.V S.ε (H.stepRadius O n)
        w (S.outField Ω Vout) :=
      ⟨S.isStepReferenceFamily Ω Vout, hw', (T.isStepCoordinatePoint_stepRadius hw).a₈_le⟩
    have bound := mem_fluctDomain_of_stepTestsPass (T := S) (σ := .ofCascade Ω R Λ)
      (w := w) (Vout := Vout) (A := T.innerFluct (.ofCascade Ω R Λ) Λ w Vout Aout Ain) hp
    cases S
    dsimp only at hg hW hV hF
    subst_vars
    exact bound (T.norm_lieForm_stepScaledFluct_le Ω hA) hpass
  have hdom := ((Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff
    (Λ := Λ)).mp hA
  have hdom' := ((Label.StepChoice.ofCascade (ℓ := ℓ) Ω R Λ).innerOuterFluct_mem_fluctDomain_iff
    (Λ := Λ)).mp hA'
  have hfac :
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
        (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n) Aout =
      (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionOuterFactor Λ (H.ϑ n) t'
        (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O' n) Aout := by
    unfold BoundaryChangeStep.regionOuterFactor
    congr 1
    exact (Set.indicator_of_mem hdom.2 _).trans (Set.indicator_of_mem hdom'.2 _).symm
  rw [stepTermIntegrand_eq_indicator hw hϑ, stepTermIntegrand_eq_indicator hw' hϑ',
    Set.indicator_of_mem hAo, hfac]
  refine Eq.trans ?_ (Set.indicator_of_mem ?_ _).symm
  all_goals
    cases S
    dsimp only at hg hW hV hF
    subst_vars
  · rfl
  · exact hAo

end HistoryTests.StepIdentitySetting

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}

section OldTests

variable {O' : OldTestsConstants}
  {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
  {T' : c.historyTests.StepIdentitySetting O' c.minimiser c.hr c.hG c.eMc t.label hk}
  (hT : T.HasReferenceFamilies) (hT' : T'.HasReferenceFamilies)
  (hW : T.W = T'.W) (hg : T.g = T'.g)
  {B B' : BoundaryChangeConstants}
  (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O B)
  (hB' : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc O' B')
  (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
  (hN' : c.historyTests.BoundaryChangeNumbers B' O' n T'.ε)
  (hΛn : t.label.stepOuter Ω ⊆ (T.W Ω).sites) (hR : R ⊆ t.label.regionInnerCubes Ω)
  (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
  (hϑ' : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O' n))

include hW hg hB hB' hN hN' hΛn hR hϑ hϑ'

/-- Compare the two radii in Core `lem:step-term` when every nonzero contribution at the
larger threshold already lies in the smaller regular set. -/
private theorem stepTermIntegrand_eq_of_mem_regularSet (hε : T.ε ≤ T'.ε)
    (y : t.stepTermField c f T Ω R Λ)
    (hreg : t.stepTermIntegrand c f T' hT' Ω R t' Λ y ≠ 0 →
      stepTermW y ∈ (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = t.stepTermIntegrand c f T' hT' Ω R t' Λ y := by
  by_cases h : t.stepTermIntegrand c f T hT Ω R t' Λ y = 0
  · by_cases h' : t.stepTermIntegrand c f T' hT' Ω R t' Λ y = 0
    · exact h.trans h'.symm
    exact (StepIdentitySetting.stepTermIntegrand_eq_of_ne_zero
      (T := T'.componentFibre hT' f (stepTermFibre y))
      (S := T.componentFibre hT f (stepTermFibre y)) hW.symm hg.symm rfl rfl
      hB' hN' (hW ▸ hΛn) hR hϑ' hϑ (hreg h') h').symm
  have hw : stepTermW y ∈
      (T.componentFibre hT f (stepTermFibre y)).regularSet Ω (stepTermVout y) :=
    by_contra fun hw ↦ h (StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet hw)
  exact StepIdentitySetting.stepTermIntegrand_eq_of_ne_zero
    (T := T.componentFibre hT f (stepTermFibre y))
    (S := T'.componentFibre hT' f (stepTermFibre y)) hW hg rfl rfl hB hN hΛn hR hϑ hϑ'
    (mem_regularSet_mono hT hT' hW hε (y := y) hw) h

/-- The cutoffs with either set of numbers of Core `lem:old-tests` give the same function
under the operation in `lem:step-term` at fixed support, coupling and regularity threshold. -/
theorem stepTermIntegrand_eq_of_oldTests (hε : T.ε = T'.ε)
    (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = t.stepTermIntegrand c f T' hT' Ω R t' Λ y := by
  refine stepTermIntegrand_eq_of_mem_regularSet hT hT' hW hg hB hB' hN hN' hΛn hR hϑ hϑ'
    hε.le y fun h ↦ ?_
  refine mem_regularSet_mono hT' hT hW.symm hε.ge (y := y) ?_
  exact by_contra fun hw ↦ h (StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet hw)

/-- Change both the numbers of Core `lem:old-tests` and the regularity threshold in
`lem:step-term`, assuming regularity of the old data at the smaller threshold. -/
theorem stepTermIntegrand_eq_of_oldTests_of_ε_le (hε : T.ε ≤ T'.ε)
    {D : DensityCouplings N C} {Sp : DensitySpaces N C}
    (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal)
    (hreg : t.DataRegularAtStep c (fun U ↦ (T.W U).sites) (c.historyTests.newDataConstant T.ε))
    (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = t.stepTermIntegrand c f T' hT' Ω R t' Λ y := by
  refine stepTermIntegrand_eq_of_mem_regularSet hT hT' hW hg hB hB' hN hN' hΛn hR hϑ hϑ'
    hε y fun h ↦ ?_
  exact mem_regularSet_of_hasOldField hT hT' hf hreg
    (exists_old_field ht hB' hN' (hW ▸ hΛn) hR hϑ' h)

/-- On the first step of Core `lem:step-term`, both the numbers of `lem:old-tests` and
the regularity threshold can change without a separate regularity hypothesis. -/
theorem stepTermIntegrand_eq_of_oldTests_of_order_zero (h0 : n = 0) (hε : T.ε ≤ T'.ε)
    {D : DensityCouplings N C} {Sp : DensitySpaces N C}
    (ht : t.IsDensityTerm c D Sp) (hf : f.StateLocal)
    (hW₀ : ∀ U, (T.W U).sites ⊆ (C.r (n + 1) hk).unionSites (enlarge (U : Finset _)))
    (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y = t.stepTermIntegrand c f T' hT' Ω R t' Λ y := by
  exact stepTermIntegrand_eq_of_oldTests_of_ε_le hT hT' hW hg hB hB' hN hN' hΛn hR hϑ hϑ'
    hε ht hf (dataRegularAtStep_of_order_zero h0 T hW₀) y

end OldTests

/-! ## The density constants -/

/-- For fixed step parameters and marks, changing the density constants while retaining the
history numbers and minimiser preserves the whole term of Core `lem:step-term`. -/
theorem newStepTerm_eq_of_historyNumbers_eq {d : DensityConstants C G}
    (hc : c.historyNumbers = d.historyNumbers)
    (hK : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨d.r, d.minimiser⟩)
    {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    {T' : d.historyTests.StepIdentitySetting O d.minimiser d.hr d.hG d.eMc t.label hk}
    (hT : T.HasReferenceFamilies) (hT' : T'.HasReferenceFamilies)
    (hW : ∀ U, (T.W U).sites = (T'.W U).sites) (hg : T.g = T'.g) (hε : T.ε = T'.ε)
    (f : t.ComponentForm) (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
    (t' : ℝ≥0∞) (Λ : Finset (C.r (n + 1) hk).Idx) :
    t.newStepTerm c f T hT Ω R t' Λ = t.newStepTerm d f T' hT' Ω R t' Λ := by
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
  have hw : T.W = T'.W := by
    funext U
    have h := hW U
    generalize T.W U = s, T'.W U = s' at h ⊢
    cases s
    cases s'
    congr 1
  cases T'
  dsimp only at hg hε hw
  subst_vars
  rfl

/-! ## Labels without large components -/

section Forms

variable {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
  (hT : T.HasReferenceFamilies) {f' : t.ComponentForm}

/-- In Core `lem:step-term` the continuation of the exterior field into the new region is
irrelevant. Only the exterior bonds are read. -/
private theorem stepTermIntegrand_withData_congr {V V' : Data G C.toScales}
    (hV : V = V')
    {F F' : GField G (C.cellNum n)} {v : t.label.stepOutBonds Ω → G.carrier}
    (he : GField.glue _ v F ∈ GField.extensions (C.stepBonds hk Ω) (GField.glue _ v F'))
    (Φ : GField G (C.cellNum n) → ℂ)
    (w : (t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ →
      GaugeGroup.LieSpace c.historyTests.cubeTest.hG) :
    (T.withData V F (hT _ _)).stepTermIntegrand Ω R t' Λ Φ w v Aout =
      (T.withData V' F' (hT _ _)).stepTermIntegrand Ω R t' Λ Φ w v Aout := by
  subst V'
  have hw : w ∈ (T.withData V F (hT _ _)).regularSet Ω v ↔
      w ∈ (T.withData V F' (hT _ _)).regularSet Ω v :=
    c.historyTests.isRegularData_stepNewData_iff he
  have hS : (T.withData V F (hT _ _)).fibreStep (.ofCascade Ω R Λ) w v =
      (T.withData V F' (hT _ _)).fibreStep (.ofCascade Ω R Λ) w v := by
    unfold StepIdentitySetting.fibreStep
    apply congrArg ((T.withData V F (hT _ _)).toBoundaryChangeStep (.ofCascade Ω R Λ))
    exact stepField_congr (T.W Ω) c.minimiser.R₂_pos he _ _
  have ho : c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites V T.g w
      (GField.glue _ v F) = c.historyTests.stepOuterWeight t.label T.hLR Ω (T.W Ω).sites
        V T.g w (GField.glue _ v F') :=
    stepOuterWeight_congr (T.W Ω) c.minimiser.R₂_pos he _
  have hi : (fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω (T.W Ω).sites V T.g Φ A w
      (GField.glue _ v F)) = fun A ↦ c.historyTests.stepFluctFactor t.label T.hLR Ω
        (T.W Ω).sites V T.g Φ A w (GField.glue _ v F') := by
    funext A
    unfold stepFluctFactor
    rw [stepField_congr (T.W Ω) c.minimiser.R₂_pos he, c.historyTests.stepNewField_congr he,
      stepJacobianRatio_congr (T.W Ω) c.minimiser.R₂_pos he]
  unfold StepIdentitySetting.stepTermIntegrand
  split_ifs with h h'
  · rw [hS]
    dsimp only [StepIdentitySetting.fluctFactor, StepIdentitySetting.outField,
      StepIdentitySetting.withData_V, StepIdentitySetting.withData_W,
      StepIdentitySetting.withData_g, StepIdentitySetting.withData_F]
    rw [ho]
    exact congrArg (fun p ↦ (_ : ℝ) •
      ((T.withData V F' (hT _ _)).fibreStep (.ofCascade Ω R Λ) w v).regionInnerIntegral Λ
        (c.historyTests.ϑ n) ((fluctDomain _ T.g (c.historyTests.stepRadius O n)).indicator p)
        Aout) hi
  · exact absurd ⟨hw.mp h.1, hS ▸ h.2⟩ h'
  · rename_i h'
    exact absurd ⟨hw.mpr h'.1, hS.symm ▸ h'.2⟩ h
  · rfl

omit [NeZero N] in
/-- At a label with no components the field of a fibre at the values `1` of the block is the same
for all component forms (Core `lem:step-term`). -/
theorem fibrePoint_eq_of_Z_eq_empty (hz : t.label.Z n = ∅) (φ : f.Fields) (φ' : f'.Fields) :
    f.fibrePoint φ 1 = f'.fibrePoint φ' 1 := by
  have hb := Label.haarBonds_eq_univ_of_Z_eq_empty hz
  have hinj := (t.blockEquiv hz ⟨f⟩).injective
  rw [DensityTerm.coe_blockEquiv] at hinj
  apply hinj
  rw [toBlock_fibrePoint, toBlock_fibrePoint]
  exact GField.glue_congr_right _ fun _ _ h ↦
    absurd (show _ ∈ t.label.haarBonds from hb ▸ mem_univ _) h

omit [NeZero N] in
/-- At a label with no components, the fibre data and the continuation off the step bonds
agree for all component forms (Core `lem:step-term`). -/
theorem fibreData_eq_and_mem_extensions (hz : t.label.Z n = ∅)
    (φ : f.Fields) (φ' : f'.Fields) (v : t.label.stepOutBonds Ω → G.carrier) :
    f.fibreData φ = f'.fibreData φ' ∧
      GField.glue _ v (f.rest φ) ∈
        GField.extensions (C.stepBonds hk Ω) (GField.glue _ v (f'.rest φ')) := by
  have hb := Label.haarBonds_eq_univ_of_Z_eq_empty hz
  refine ⟨congrArg t.data (fibrePoint_eq_of_Z_eq_empty hz φ φ'), fun b h ↦ ?_⟩
  have hm := (t.label.mem_stepOutBonds (Ω := Ω)).2 ⟨hb ▸ mem_univ b, h⟩
  rw [GField.glue_of_mem hm, GField.glue_of_mem hm]

/-- Changing a form with no components preserves both the integrand and the observable in
Core `lem:step-term`. The two continuations of the old field can differ inside the region. -/
private theorem stepTermIntegrand_and_blockBackground_eq_of_Z_eq_empty (hz : t.label.Z n = ∅)
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (hm' : Measurable (t.stepTermIntegrand c f' T hT Ω R t' Λ))
    (y : t.stepTermField c f T Ω R Λ) (φ' : f'.Fields) :
    t.stepTermIntegrand c f T hT Ω R t' Λ y =
        t.stepTermIntegrand c f' T hT Ω R t' Λ (φ', y.2) ∧
      (t.stepTerm c f T hT Ω R t' Λ hm).blockBackground y =
        (t.stepTerm c f' T hT Ω R t' Λ hm').blockBackground (φ', y.2) := by
  obtain ⟨hV, he⟩ := fibreData_eq_and_mem_extensions (Ω := Ω) hz y.1 φ' y.2.1
  constructor
  · unfold CoreTerm.stepTermIntegrand
    dsimp only [StepIdentitySetting.componentFibre, stepTermFibre, stepTermW, stepTermVout,
      stepTermAout]
    rw [fibreReducedIntegrand_of_Z_eq_empty f c hz, fibreReducedIntegrand_of_Z_eq_empty f' c hz]
    exact stepTermIntegrand_withData_congr (R := R) (Λ := Λ) (t' := t') hT hV he _ _ _
  · unfold blockBackground
    rw [Prod.mk.injEq]
    constructor
    · exact c.historyTests.stepNewField_congr (ℓ := t.label) (hLR := T.hLR) (Ω := Ω)
        (w := stepTermW y) he
    · refine Label.backgroundField_congr (ℓ := t.label.step (.ofCascade Ω R Λ) T.hLR)
        c.cubeTest c.historyTests.𝔱 (V := t.stepTermData c f T Ω R Λ y)
        (V' := t.stepTermData c f' T Ω R Λ (φ', y.2)) ?_
      have hs := (t.label.step (.ofCascade Ω R Λ) T.hLR).containsΩOneBonds_supportPlus
      rw [Label.toDomainSeq_step] at hs ⊢
      unfold stepTermData
      dsimp only [stepTermFibre]
      rw [hV]
      exact c.historyTests.stepNewData_eqOnProblem he hs

end Forms

/-- With no components the joint law of the new block field and background in Core
`lem:step-term` is independent of the component form, including after multiplication by
the factor of `thm:step-density`. No locality assumption on the forms is needed. -/
theorem map_blockBackground_stepTerm_eq_of_largeComponents_eq_empty
    (h : t.label.largeComponents = ∅) {f' : t.ComponentForm}
    {T : c.historyTests.StepIdentitySetting O c.minimiser c.hr c.hG c.eMc t.label hk}
    (hT : T.HasReferenceFamilies)
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (hm' : Measurable (t.stepTermIntegrand c f' T hT Ω R t' Λ)) (a : ℝ) :
    ((t.stepTerm c f T hT Ω R t' Λ hm).mulFactor a).toExpansionTerm.weighted.map
        (t.stepTerm c f T hT Ω R t' Λ hm).blockBackground =
      ((t.stepTerm c f' T hT Ω R t' Λ hm').mulFactor a).toExpansionTerm.weighted.map
        (t.stepTerm c f' T hT Ω R t' Λ hm').blockBackground := by
  classical
  have hz := (t.label.largeComponents_eq_empty_iff).mp h
  have := Label.isEmpty_largeComponents_of_Z_eq_empty hz
  let φ : f.Fields := isEmptyElim
  let φ' : f'.Fields := isEmptyElim
  let u := t.stepTerm c f T hT Ω R t' Λ hm
  let u' := t.stepTerm c f' T hT Ω R t' Λ hm'
  change (u.mulFactor a).weighted.map (u.mulFactor a).blockBackground =
    (u'.mulFactor a).weighted.map (u'.mulFactor a).blockBackground
  ext s hs
  rw [Measure.map_apply (u.mulFactor a).measurable_blockBackground hs,
    Measure.map_apply (u'.mulFactor a).measurable_blockBackground hs, ExpansionTerm.weighted,
    ExpansionTerm.weighted, withDensity_apply _ ((u.mulFactor a).measurable_blockBackground hs),
    withDensity_apply _ ((u'.mulFactor a).measurable_blockBackground hs),
    ← lintegral_indicator ((u.mulFactor a).measurable_blockBackground hs),
    ← lintegral_indicator ((u'.mulFactor a).measurable_blockBackground hs)]
  have hμ : (u.mulFactor a).measure = t.stepTermMeasure c f T Ω R Λ := rfl
  have hμ' : (u'.mulFactor a).measure = t.stepTermMeasure c f' T Ω R Λ := rfl
  -- The empty product is a point mass. Both integrals now use the same remaining coordinates.
  rw [hμ, hμ', stepTermMeasure, stepTermMeasure, componentMeasure, componentMeasure,
    Measure.pi_of_empty _ φ, Measure.pi_of_empty _ φ', Measure.dirac_prod, Measure.dirac_prod]
  erw [lintegral_map ((u.mulFactor a).measurable_posPart.coe_nnreal_ennreal.indicator
      ((u.mulFactor a).measurable_blockBackground hs)) measurable_prodMk_left,
    lintegral_map ((u'.mulFactor a).measurable_posPart.coe_nnreal_ennreal.indicator
      ((u'.mulFactor a).measurable_blockBackground hs)) measurable_prodMk_left]
  refine lintegral_congr fun z ↦ ?_
  obtain ⟨hi, ho⟩ :=
    stepTermIntegrand_and_blockBackground_eq_of_Z_eq_empty hT hz hm hm' (φ, z) φ'
  have hf : u.historyFactor a (φ, z) = u'.historyFactor a (φ', z) := by
    have hb : u.backgroundField (φ, z) = u'.backgroundField (φ', z) := congrArg Prod.snd ho
    exact congrArg (fun U : GField G C.size ↦
      Complex.exp (a * weightedAction (u.action.cutoff (n + 1)) U.toConfig)) hb
  have hp : (u.mulFactor a).posPart (φ, z) = (u'.mulFactor a).posPart (φ', z) :=
    congrArg (fun x : ℂ ↦ x.re.toNNReal) (congrArg₂ (· * ·) hi hf)
  simp only [Set.indicator, hp]
  exact if_congr (iff_of_eq (congrArg (· ∈ s) ho)) rfl rfl

end CoreTerm
end CoreLean.WilsonLoop
