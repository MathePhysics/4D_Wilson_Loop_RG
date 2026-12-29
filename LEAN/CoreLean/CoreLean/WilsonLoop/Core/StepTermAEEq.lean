module

public import CoreLean.WilsonLoop.Core.CarriedStep
public import CoreLean.WilsonLoop.Core.StepTermLintegral
public import CoreLean.WilsonLoop.Core.StepTermMonotone

/-!
# A new term reads the integrand of the old term up to null sets

The new terms of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`) are
functions of the integrand of the old term.  The density of the old term with respect to the measure
of its fields (`def:density`(iv)) determines that integrand only almost everywhere, while a new term
at one field integrates it over a fibre, which is a null set.  This file shows that the choice does
not matter: if two integrands agree almost everywhere, so do the integrands of each of their new
terms.  A property of a representative of the old integrand, such as its continuity on a region, is
so carried to a representative of the new one.

The function under the operation of a new term is additive in the function `Φ` of the old term
(`HistoryTests.StepIdentitySetting.stepTermIntegrand_sub`), and the lower integral of its norm is at
most a multiple of that of `Φ` at almost every fibre
(`StepIdentitySetting.lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight`), so that
the new term of the difference vanishes almost everywhere.

## Main statements

* `HistoryTests.StepIdentitySetting.stepTermIntegrand_sub`: the function under the operation of a
  new term is additive in `Φ`, for bounded Borel functions.
* `CoreTerm.StepFactorHyp.withIntegrand`: the hypotheses with which the step carries a factor hold
  for the term with another integrand whose quotient by `χ_n(Ω_n)` is bounded.
* `CoreTerm.integrand_newStepTerm_withIntegrand_ae_eq`: the new terms of almost everywhere equal
  integrands are almost everywhere equal.

## References

* Core `def:density`(iv), `def:step-operation`, `lem:step-term`, `thm:step-identity`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Additivity in `Φ` -/

namespace HistoryTests

/-- **The integral over the inner variable is additive** on the bounded strongly measurable
functions, at every outer variable (`integrable_regionInnerIntegrand`). -/
theorem BoundaryChangeStep.regionInnerIntegral_sub {H : HistoryTests C G} {eM₁ R₂ n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
    {Λ : Finset (C.r (n + 1) hk).Idx} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hg : 0 < S.g) {t : ℝ≥0∞} {r : ℝ} (htr : t ≤ ENNReal.ofReal r)
    {f₁ f₂ : (S.unitBonds → LieSpace S.P.hG) → E} (hf₁ : StronglyMeasurable f₁)
    (hf₁b : ∃ c, ∀ A, ‖f₁ A‖ ≤ c) (hf₂ : StronglyMeasurable f₂) (hf₂b : ∃ c, ∀ A, ‖f₂ A‖ ≤ c)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) :
    S.regionInnerIntegral Λ t (fun A ↦ f₁ A - f₂ A) Aout =
      S.regionInnerIntegral Λ t f₁ Aout - S.regionInnerIntegral Λ t f₂ Aout := by
  simp only [regionInnerIntegral, smul_sub]
  exact integral_sub (S.integrable_regionInnerIntegrand hg htr hf₁ hf₁b Aout)
    (S.integrable_regionInnerIntegrand hg htr hf₂ hf₂b Aout)

namespace StepIdentitySetting

variable [NeZero N] {H : HistoryTests C G} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}
  {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG}

/-- **The integrand of a new term is additive in `Φ`** on the bounded Borel functions, for a
threshold `ϑ_n ≤ (π/2) C₁₂ ε_n` (`BoundaryChangeStep.regionInnerIntegral_sub`; the function under
the integral is bounded, `exists_norm_fluctFactor_le`, and Borel,
`stronglyMeasurable_indicator_fluctFactor`). -/
theorem stepTermIntegrand_sub (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ₁ Φ₂ : GField G (C.cellNum n) → E}
    (hΦ₁ : StronglyMeasurable Φ₁) (hΦ₁b : ∃ c, ∀ V, ‖Φ₁ V‖ ≤ c) (hΦ₂ : StronglyMeasurable Φ₂)
    (hΦ₂b : ∃ c, ∀ V, ‖Φ₂ V‖ ≤ c) :
    T.stepTermIntegrand Ω R t' Λ (fun V ↦ Φ₁ V - Φ₂ V) w Vout Aout =
      T.stepTermIntegrand Ω R t' Λ Φ₁ w Vout Aout -
        T.stepTermIntegrand Ω R t' Λ Φ₂ w Vout Aout := by
  by_cases hw : w ∈ T.regularSet Ω Vout
  swap
  · simp only [stepTermIntegrand_of_notMem_regularSet hw, sub_zero]
  by_cases hA : Aout ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).outerPreDomain Λ
  swap
  · simp only [stepTermIntegrand_of_notMem_outerPreDomain hA, sub_zero]
  have hb {Φ : GField G (C.cellNum n) → E} (hΦ : ∃ c, ∀ V, ‖Φ V‖ ≤ c) :
      ∃ c, ∀ A, ‖(fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
        (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A‖ ≤ c := by
    obtain ⟨c, hc⟩ := T.exists_norm_fluctFactor_le hΦ Ω
    refine ⟨max c 0, fun A ↦ ?_⟩
    by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
    · rw [Set.indicator_of_mem hA]
      exact (hc _ _ hw _ hA).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hA, norm_zero]
      exact le_max_right _ _
  have key := (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral_sub T.hyp.g_pos hϑ
    (T.stronglyMeasurable_indicator_fluctFactor hΦ₁ Ω Vout hw) (hb hΦ₁b)
    (T.stronglyMeasurable_indicator_fluctFactor hΦ₂ Ω Vout hw) (hb hΦ₂b) Aout
  have hind : (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
      (fun A ↦ T.fluctFactor Ω (fun V ↦ Φ₁ V - Φ₂ V) A w (T.outField Ω Vout)) = fun A ↦
        (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
          (fun A ↦ T.fluctFactor Ω Φ₁ A w (T.outField Ω Vout)) A -
        (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
          (fun A ↦ T.fluctFactor Ω Φ₂ A w (T.outField Ω Vout)) A := by
    funext A
    by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
    · simp only [Set.indicator_of_mem hA, fluctFactor, stepFluctFactor, smul_sub]
    · simp only [Set.indicator_of_notMem hA, sub_zero]
  rw [stepTermIntegrand_of_mem hw hA, stepTermIntegrand_of_mem hw hA,
    stepTermIntegrand_of_mem hw hA, ← smul_sub]
  exact congrArg _ ((congrArg (fun f ↦ (T.fibreStep (.ofCascade Ω R Λ) w Vout).regionInnerIntegral
    Λ (H.ϑ n) f Aout) hind).trans key)

end StepIdentitySetting

end HistoryTests

/-! ### The term with another integrand -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {F : t.Field → ℂ} (hF : Measurable F)

/-- **The hypotheses with which the step carries a factor hold for the term with another
integrand** (`StepFactorHyp`), if the quotient of this integrand by `χ_n(Ω_n)` is bounded: the
others are conditions on the numbers and the label. -/
theorem StepFactorHyp.withIntegrand (h : t.StepFactorHyp c T)
    (hb : ∃ M, ∀ x, ‖F x / t.testFunction c x‖ ≤ M) :
    (t.withIntegrand F hF).StepFactorHyp c T :=
  ⟨hb, h.boundaryChange, h.boundaryHull_subset, h.ϑ_le⟩

/-- **The new terms of almost everywhere equal integrands are almost everywhere equal** (Core,
`def:density`(iv), `lem:step-term`; not stated there): if `F` is almost everywhere equal to the
integrand of a term, or at least so after division by `χ_n(Ω_n)`, then for every choice
`(Ω_{n+1}, 𝖱, Λ_{n+1})` with `𝖱 ⊆ Ω^{∼-1}_{n+1}` and a threshold `t' ≤ ϑ_n` the integrand of the
new term of the term with the integrand `F` is almost everywhere equal to that of the new term,
under the hypotheses with which the step carries a factor for both integrands.

The difference of the two new integrands is the new integrand of the difference
(`StepIdentitySetting.stepTermIntegrand_sub`).  The lower integral of its norm is at most the
iterated lower integral over the fields of the components of the norm of the reduced weight times
the difference (`lintegral_enorm_stepTermIntegrand_le_lintegral_fibre`,
`StepIdentitySetting.lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight`), which is
`0`. -/
theorem integrand_newStepTerm_withIntegrand_ae_eq (h : t.StepFactorHyp c T)
    (h' : (t.withIntegrand F hF).StepFactorHyp c T) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) {R : Finset (C.s (n + 1) hk).Idx}
    (hR : R ⊆ t.label.regionInnerCubes Ω) {t' : ℝ≥0∞} (ht' : t' ≤ c.historyTests.ϑ n)
    (Λ : Finset (C.r (n + 1) hk).Idx)
    (hae : (t.withIntegrand F hF).reducedIntegrand c =ᵐ[t.measure] t.reducedIntegrand c) :
    ((t.withIntegrand F hF).newStepTerm c (f.withIntegrand hF) T hT Ω R t' Λ).integrand
      =ᵐ[(t.newStepTerm c f T hT Ω R t' Λ).measure]
        (t.newStepTerm c f T hT Ω R t' Λ).integrand := by
  obtain ⟨M, hM⟩ := h.bounded
  obtain ⟨M', hM'⟩ := h'.bounded
  obtain ⟨B, hB, hN⟩ := h.boundaryChange
  -- the term with the difference as integrand
  have hDm : Measurable fun x ↦ F x - t.integrand x := hF.sub t.measurable_integrand
  set u : CoreTerm C G n := t.withIntegrand (fun x ↦ F x - t.integrand x) hDm
  set fu : u.ComponentForm := f.withIntegrand hDm
  have hred (x : t.Field) : u.reducedIntegrand c x =
      (t.withIntegrand F hF).reducedIntegrand c x - t.reducedIntegrand c x := sub_div _ _ _
  have hu : u.StepFactorHyp c T := h.withIntegrand hDm ⟨M' + M, fun x ↦ by
    have := (norm_sub_le _ _).trans (add_le_add (hM' x) (hM x))
    rwa [← hred] at this⟩
  -- the new integrand of the difference is the difference of the new integrands
  have hsub (y : t.stepTermField c f T Ω R Λ) : u.stepTermIntegrand c fu T hT Ω R t' Λ y =
      (t.withIntegrand F hF).stepTermIntegrand c (f.withIntegrand hF) T hT Ω R t' Λ y -
        t.stepTermIntegrand c f T hT Ω R t' Λ y := by
    refine Eq.trans ?_ (StepIdentitySetting.stepTermIntegrand_sub
      (T := T.componentFibre hT f (stepTermFibre y)) h.ϑ_le
      ((f.withIntegrand hF).measurable_fibreReducedIntegrand_right c
        (stepTermFibre y)).stronglyMeasurable
      ((f.withIntegrand hF).exists_norm_fibreReducedIntegrand_le ⟨M', hM'⟩ _)
      (f.measurable_fibreReducedIntegrand_right c (stepTermFibre y)).stronglyMeasurable
      (f.exists_norm_fibreReducedIntegrand_le ⟨M, hM⟩ _))
    exact congrArg (fun Φ ↦ (T.componentFibre hT f (stepTermFibre y)).stepTermIntegrand Ω R t' Λ Φ
      (stepTermW y) (stepTermVout y) (stepTermAout y)) (funext fun _ ↦ by
        simp only [DensityTerm.ComponentForm.fibreReducedIntegrand]
        exact (congrArg (_ • ·) (hred _)).trans (smul_sub _ _ _))
  -- it vanishes almost everywhere
  have hzero : ∫⁻ y, ‖u.stepTermIntegrand c fu T hT Ω R t' Λ y‖ₑ
      ∂(t.stepTermMeasure c f T Ω R Λ) = 0 := by
    have hrm : Measurable fun x : t.Field ↦ u.reducedIntegrand c x :=
      u.measurable_reducedIntegrand c
    have hwm : Measurable fun p : f.Fields × (t.haarBonds → G.carrier) ↦
        (f.totalWeight p.1 (GField.glue t.haarBonds p.2 (f.rest p.1)) : ℝ≥0∞) *
          ‖u.reducedIntegrand c (f.fibrePoint p.1 p.2)‖ₑ :=
      (f.measurable_totalWeight.comp (measurable_fst.prodMk ((GField.measurable_glue _).comp
        (measurable_snd.prodMk (f.measurable_rest.comp measurable_fst))))).coe_nnreal_ennreal.mul
        (hrm.eNorm.comp f.measurable_fibrePoint)
    have h0 : ∫⁻ φ, ∫⁻ Vj, (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) : ℝ≥0∞) *
        ‖u.reducedIntegrand c (f.fibrePoint φ Vj)‖ₑ
        ∂(Measure.pi fun _ ↦ haar G) ∂f.componentMeasure = 0 := by
      refine (f.lintegral_eq_lintegral_fibrePoint (F := fun x ↦ ‖u.reducedIntegrand c x‖ₑ)
        hrm.eNorm.aemeasurable).symm.trans ?_
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hae] with x hx
      rw [hred, hx, sub_self, eNorm_zero]
    refine le_antisymm (le_trans (lintegral_enorm_stepTermIntegrand_le_lintegral_fibre (t := u)
      (f := fu) (T := T) (hT := hT)) ?_) zero_le
    have hm : Measurable fun φ : f.Fields ↦ ∫⁻ Vj,
        (f.totalWeight φ (GField.glue t.haarBonds Vj (f.rest φ)) : ℝ≥0∞) *
          ‖u.reducedIntegrand c (f.fibrePoint φ Vj)‖ₑ ∂(Measure.pi fun _ ↦ haar G) :=
      hwm.lintegral_prod_right'
    refine (lintegral_congr_ae ?_).trans_le (lintegral_zero (μ := f.componentMeasure)).le
    filter_upwards [(lintegral_eq_zero_iff hm).1 h0] with φ hφ
    have hφ' := (lintegral_eq_zero_iff (hwm.comp measurable_prodMk_left)).1 hφ
    refine le_antisymm (((T.componentFibre hT f φ)
      |>.lintegral_enorm_stepTermIntegrand_le_lintegral_stepReducedWeight hB hN
        (h.boundaryHull_subset Ω) hR ht' Λ h.ϑ_le
        (fu.measurable_fibreReducedIntegrand_right c φ).stronglyMeasurable
        (fu.exists_norm_fibreReducedIntegrand_le hu.bounded φ)).trans ?_) zero_le
    refine (lintegral_congr_ae ?_).trans_le (lintegral_zero).le
    filter_upwards [hφ'] with Vj hVj
    have hV : fu.fibreReducedIntegrand c φ (GField.glue t.haarBonds Vj (f.rest φ)) = 0 := by
      refine eNorm_eq_zero.1 ?_
      refine (congrArg (‖·‖ₑ)
        (fibreReducedIntegrand_glue (f := fu) (c := c) φ Vj (f.rest φ))).trans ?_
      rw [NNReal.smul_def, eNorm_smul, Real.eNorm_eq_ofReal (NNReal.coe_nonneg _),
          ENNReal.ofReal_coe_nnreal]
      exact hVj
    exact (congrArg (fun z ↦ ‖_ • z‖ₑ) hV).trans (by rw [smul_zero, eNorm_zero])
  have hum : Measurable (u.stepTermIntegrand c fu T hT Ω R t' Λ) := hu.measurable hT Ω R Λ
  have hae' := (lintegral_eq_zero_iff hum.eNorm).1 hzero
  have e' (y : t.stepTermField c f T Ω R Λ) :
      ((t.withIntegrand F hF).newStepTerm c (f.withIntegrand hF) T hT Ω R t' Λ).integrand y =
        (t.withIntegrand F hF).stepTermIntegrand c (f.withIntegrand hF) T hT Ω R t' Λ y :=
    integrand_newStepTerm_of_measurable (f := f.withIntegrand hF) (t' := t')
      (h'.measurable hT Ω R Λ) y
  have e (y : t.stepTermField c f T Ω R Λ) : (t.newStepTerm c f T hT Ω R t' Λ).integrand y =
      t.stepTermIntegrand c f T hT Ω R t' Λ y :=
    integrand_newStepTerm_of_measurable (h.measurable hT Ω R Λ) y
  exact Filter.Eventually.mono hae' fun y hy ↦ (e' y).trans
    ((sub_eq_zero.1 ((hsub y).symm.trans (eNorm_eq_zero.1 hy))).trans (e y).symm)

end CoreTerm

end WilsonLoop

end CoreLean
