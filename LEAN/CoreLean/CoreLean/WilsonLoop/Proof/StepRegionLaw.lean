module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw

/-!
# The law of the fields in one region of a step

For one old term and one triple `(Ω, R, Λ)` of Core `lem:step-term`, compare the term
`CoreTerm.stepTerm` of the raw run with `CoreTerm.stepNewTerm` of Core `thm:step-density`.
The comparison uses the same step setting and component form on both sides.

## Main statements

* `CoreTerm.integral_stepNewTerm` compares integrals against any function of the fields.
* `CoreTerm.label_stepNewTerm_eq` and `CoreTerm.blockBackground_stepNewTerm_eq` identify
  the label and the pair of fields `(V, U)` for the index of Core `lem:step-gluing`.
* `RegionPolymers.weighted_newTerm_eq` identifies the weighted measures after multiplication by
  the factor of a history, for the choice `Label.cutoff` at the new scale.

## Implementation notes

The Core puts the component weights into the measure and divides the integrand by their
product on the history set. The product cancels almost everywhere if its zeros on a set
of full measure are zeros of the raw integrand. This follows for the Core's weights from
`RegionPolymers.ae_mem` and the factorisation `RegionPolymers.value` in the proof of Core
`lem:step-term` and `eq:step-exponent`. Measurability of the raw integrand is assumed here
as in `CoreTerm.stepTerm` and is proved by `CoreTerm.measurable_stepTermIntegrand` under
the hypotheses of the boundary change.

This comparison for [WL] `thm:densities` takes place before Core `thm:r-operation`.
It does not identify the actions or the fluctuation fields of the two terms.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace CoreTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

/-- The measure of a term multiplied by the factor of Core `thm:step-density` uses the
positive part of the real part of the product, even for a complex integrand. -/
theorem weighted_mulFactor (t : CoreTerm C G n) (a : ℝ) :
    (t.mulFactor a).toExpansionTerm.weighted =
      t.measure.withDensity fun y ↦ ENNReal.ofReal (t.integrand y * t.historyFactor a y).re := rfl

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {hT : T.HasReferenceFamilies}
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ}
  {w : StepWeights (f := f) T (Ω := Ω) (R := R) (Λ := Λ)}
  {Q : Set (t.stepTermField c f T Ω R Λ)}

/-! ### Moving the component weights into the measure -/

/-- In Core `lem:step-term`, multiplying the new integrand by the component weights recovers
the raw integrand almost everywhere. The zero condition is assumed here, as implied by the
factorisation in Core `eq:step-exponent` on a set `Q` of full measure. -/
theorem mul_stepNewIntegrand_ae
    (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0) :
    (fun y ↦ ((w.total hΛ y : ℝ≥0) : ℂ) * stepNewIntegrand hΛ w hT t' Q y)
      =ᵐ[t.stepTermMeasure c f T Ω R Λ] t.stepTermIntegrand c f T hT Ω R t' Λ := by
  filter_upwards [ae_mem_stepNewHistory_of_ne_zero (hT := hT) (t' := t') hQ] with y hy
  unfold stepNewIntegrand
  by_cases h : y ∈ stepNewHistory hT t' Q
  · obtain ⟨hne, hyQ⟩ := mem_of_mem_stepNewHistory h
    have hw' : ((w.total hΛ y : ℝ≥0) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr fun h0 ↦ hne (hw y hyQ h0))
    rw [Set.indicator_of_mem h, mul_div_cancel₀ _ hw']
  · rw [Set.indicator_of_notMem h, mul_zero, not_ne_iff.mp (mt hy h)]

variable (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
  {𝒜 : TermAction N C t.Pending} {S : Set (t.stepTermField c f T Ω R Λ)} {hS : MeasurableSet S}

/-- The two integrals for one region of Core `lem:step-term` agree against every complex
function of all the fields, under the full measure and zero conditions of
`mul_stepNewIntegrand_ae`. -/
theorem integral_stepNewTerm
    (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0)
    (g : t.stepTermField c f T Ω R Λ → ℂ) :
    ∫ y, (stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm)
        𝒜 S hS).integrand y * g y ∂(stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q)
          (measurable_stepNewIntegrand hΛ w hm) 𝒜 S hS).measure =
      ∫ y, (t.stepTerm c f T hT Ω R t' Λ hm).integrand y * g y
        ∂(t.stepTerm c f T hT Ω R t' Λ hm).measure := by
  refine (integral_withDensity_eq_integral_smul (w.measurable_total hΛ) _).trans
    (integral_congr_ae ?_)
  filter_upwards [mul_stepNewIntegrand_ae hQ hw] with y hy
  change w.total hΛ y • (stepNewIntegrand hΛ w hT t' Q y * g y) =
    t.stepTermIntegrand c f T hT Ω R t' Λ y * g y
  rw [NNReal.smul_def, Complex.real_smul, ← mul_assoc, hy]

include hm in
/-- In Core `lem:step-term`, moving the component weights preserves the measure with density
`(Re (I * g))⁺` for the respective integrands `I` and any common measurable factor `g`,
under the conditions of `mul_stepNewIntegrand_ae`. -/
theorem withDensity_stepNewIntegrand
    (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0)
    {g : t.stepTermField c f T Ω R Λ → ℂ} (hg : Measurable g) :
    ((t.stepTermMeasure c f T Ω R Λ).withDensity fun y ↦ (w.total hΛ y : ℝ≥0∞)).withDensity
      (fun y ↦ ENNReal.ofReal (stepNewIntegrand hΛ w hT t' Q y * g y).re) =
      (t.stepTermMeasure c f T Ω R Λ).withDensity fun y ↦
        ENNReal.ofReal (t.stepTermIntegrand c f T hT Ω R t' Λ y * g y).re := by
  have hF := measurable_stepNewIntegrand hΛ w hm (Q := Q)
  have hmg : Measurable fun y ↦ ENNReal.ofReal (stepNewIntegrand hΛ w hT t' Q y * g y).re :=
    (Complex.measurable_re.comp (hF.mul hg)).ennreal_ofReal
  refine (withDensity_mul _ (w.measurable_total hΛ).coe_nnreal_ennreal hmg).symm.trans
    (withDensity_congr_ae ?_)
  filter_upwards [mul_stepNewIntegrand_ae hQ hw] with y hy
  rw [Pi.mul_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
    ← Complex.re_ofReal_mul, ← mul_assoc, hy]

/-! ### The observables of a region and the factor of a history -/

variable {F : t.stepTermField c f T Ω R Λ → ℂ} {hF : Measurable F}

/-- For a fixed old term and step marks (Core `lem:step-gluing`), both terms have the
same extended label, independently of the new integrand, action and history set. -/
theorem label_stepNewTerm_eq :
    (stepNewTerm hΛ w F hF 𝒜 S hS).label = (t.stepTerm c f T hT Ω R t' Λ hm).label := rfl

/-- The block field and the background in Core `lem:step-term` agree as functions on
the common field space of the two terms. -/
theorem blockBackground_stepNewTerm_eq :
    (stepNewTerm hΛ w F hF 𝒜 S hS).blockBackground =
      (t.stepTerm c f T hT Ω R t' Λ hm).blockBackground := rfl

/-- The factors of Core `thm:step-density` agree for any coefficient when the new action
uses the cut-off of the step label at the new scale. -/
theorem historyFactor_stepNewTerm_eq
    (hφ : 𝒜.cutoff (n + 1) = (stepLabel T Ω R Λ).cutoff (n + 1)) (a : ℝ) :
    (stepNewTerm hΛ w F hF 𝒜 S hS).historyFactor a =
      (t.stepTerm c f T hT Ω R t' Λ hm).historyFactor a := by
  funext y
  have hnew : (stepNewTerm hΛ w F hF 𝒜 S hS).action.cutoff (n + 1) =
      (stepLabel T Ω R Λ).cutoff (n + 1) := hφ
  have hraw : (t.stepTerm c f T hT Ω R t' Λ hm).action.cutoff (n + 1) =
      (stepLabel T Ω R Λ).cutoff (n + 1) := TermAction.cutoff_updateCutoff_self _ _ _
  unfold historyFactor
  rw [hnew, hraw]
  rfl

/-- The two terms of a region have the same weighted measure after the factor of Core
`thm:step-density`, given the common cut-off and the conditions of `mul_stepNewIntegrand_ae`. -/
theorem weighted_mulFactor_stepNewTerm_eq
    (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0)
    (hφ : 𝒜.cutoff (n + 1) = (stepLabel T Ω R Λ).cutoff (n + 1)) (a : ℝ) :
    ((stepNewTerm hΛ w (stepNewIntegrand hΛ w hT t' Q) (measurable_stepNewIntegrand hΛ w hm)
      𝒜 S hS).mulFactor a).toExpansionTerm.weighted =
      ((t.stepTerm c f T hT Ω R t' Λ hm).mulFactor a).toExpansionTerm.weighted := by
  rw [weighted_mulFactor, weighted_mulFactor, historyFactor_stepNewTerm_eq hm hφ]
  exact withDensity_stepNewIntegrand hm hQ hw
    ((t.stepTerm c f T hT Ω R t' Λ hm).measurable_historyFactor a)

/-- For the extended action of Core `thm:step-density` with `Label.cutoff`, the weighted
measure of `newTerm` is that of the raw term with the same factor, under the conditions of
`mul_stepNewIntegrand_ae`. The new families and the additive constant are arbitrary. -/
theorem weighted_newTerm_eq
    (hQ : ∀ᵐ y ∂t.stepTermMeasure c f T Ω R Λ, y ∈ Q)
    (hw : ∀ y ∈ Q, w.total hΛ y = 0 → t.stepTermIntegrand c f T hT Ω R t' Λ y = 0)
    (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
    (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending)
    (e a : ℝ) :
    (newTerm hΛ hm ((stepLabel T Ω R Λ).cutoff (n + 1)) Rn Bn e a w Q).toExpansionTerm.weighted =
      ((t.stepTerm c f T hT Ω R t' Λ hm).mulFactor a).toExpansionTerm.weighted :=
  weighted_mulFactor_stepNewTerm_eq hm hQ hw (t.action.extend_cutoff_self _ _ _ Rn Bn e) a

end CoreTerm

open CoreTerm

/-- For the region data of Core `lem:step-term`, the factorisation of `eq:step-exponent`
supplies the zero condition. With `Label.cutoff` as the new cut-off, the term of Core
`thm:step-density` and the raw term with the same factor have equal weighted measures. -/
theorem RegionPolymers.weighted_newTerm_eq {N n : ℕ} {C : CubeSystem} {G : GaugeGroup N}
    [CompactSpace G.carrier] [NeZero N] {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {hk : n < C.k}
    {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C}
    {𝒯 : TorusStep 𝒲 hk Rf D} {t : CoreTerm C G n} {f : t.ComponentForm}
    {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {T : Φ.c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
    {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk}
    {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
    {hΛ : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ} {t' : ℝ≥0∞}
    (P : RegionPolymers (f := f) 𝒯 T hT Ω R Λ hΛ t')
    (hm : Measurable (t.stepTermIntegrand Φ.c f T hT Ω R t' Λ))
    (Rn : (hj : n + 1 ≤ C.k) → RTermFamily N (C.pi (n + 1) hj))
    (Bn : (hj : n + 1 ≤ C.k) → BoundaryFamily N (C.pi (n + 1) hj) (n + 1) t.Pending)
    (e a : ℝ) :
    (newTerm hΛ hm ((stepLabel T Ω R Λ).cutoff (n + 1)) Rn Bn e a P.w P.Q).weighted =
      ((t.stepTerm Φ.c f T hT Ω R t' Λ hm).mulFactor a).weighted := by
  refine CoreTerm.weighted_newTerm_eq hm P.ae_mem ?_ Rn Bn e a
  intro y hy hzero
  rw [P.value y hy, hzero, NNReal.coe_zero, mul_zero, zero_smul]

end CoreLean.WilsonLoop
