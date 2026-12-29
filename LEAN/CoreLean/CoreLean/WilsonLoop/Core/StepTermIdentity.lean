module

public import CoreLean.WilsonLoop.Core.StepTermLintegral

/-!
# `eq:step-term`: the step of a term is the sum of the new terms — `lem:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:step-term`, `eq:step-term`) writes the
step of a term `τ_t` of a density of the order `n` as a sum over the regions `Ω_{n+1}`, the sets
`𝖱` and the unions `Λ_{n+1}` of terms of the order `n + 1`:

`∫ f(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}]
  = Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫ f d𝐓_{n+1}[χ_{n+1}(Ω_{n+1}) e^{𝒲(U_{n+1}) − E + E₀} 𝖨]`.

This file proves it with the new terms of `Core/StepTermDensity.lean` (`CoreTerm.stepTerm`), the
operation `𝐓_{n+1}` of `def:step-operation` in its measurable form, the sums outside the
integrals.

## Main statements

* `CoreTerm.HasHistorySupport.complexIntegral_stepTerm`,
  `HasHistorySupport.integrable_regionChangeFibre`:
  the integral against a new term is the integral over the fields of the components of the term of
  its region at the fibres (`regionChangeFibre`), which is integrable.
* `CoreTerm.HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm`: **`eq:step-term`**
  in the form of `def:step-operation`, the sums outside the integrals, for every term whose
  integrand is carried by its history set and the support of `χ_n(Ω_n)`: the terms of a density,
  and the terms with a further factor in their integrand, as those of the numerator of [WL]
  (`eq:carried-step`).

## Implementation notes

* **Fubini's theorem** takes the integrals over `(V^{out}_n, W, A'^{out})` out of the integral over
  the fields `φ` of the components, and the sums over the regions out of it; both need the
  integrability of the integrand of each new term (`integrable_stepTermIntegrand`,
  `Core/StepTermLintegral.lean`, from the integrability of the old integrand by the change of
  variables of the step read as a bound).  At a fibre, the term of a region is the integral over the
  outer variable of the integrand of the new term
  (`StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq_integral`,
  `Core/StepTermIntegrable.lean`).
* **The form of `𝐓_{n+1}`** is that of `def:step-operation` (the Gaussian weight `e^{-½ S(A^out)}`
  and `|det DΨ_{n+1}|`), with the function under it in its measurable form (`stepTermIntegrand`):
  the integral over the inner variable of the factors of the old integrand.  Where the hypotheses
  of `lem:step-term` hold, `z^{(n)}_in` times this integral is
  `ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨(A^out)` wherever the outer factor does not vanish
  (the argument of `StepIdentitySetting.centralFactorIn_smul_regionChangeIntegral_eq`, which states
  it under the integral over the outer variable); the local form of `lem:change-terms` and
  `eq:step-exponent` are later steps.

## References

* Core, `lem:step-term` and its proof ("The change of variables", "The Gaussian weight"),
  `eq:step-term`, `def:step-operation`, `prop:boundary-change`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The sum over the regions -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ}
  {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk}
  {hT : T.HasReferenceFamilies} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {t' : ℝ≥0∞} {Λ : Finset (C.r (n + 1) hk).Idx}

variable (t c f T hT Ω R t' Λ) in
/-- The function of the fields `φ` of the components which the new term of `(Ω_{n+1}, 𝖱, Λ_{n+1})`
integrates against `F`: the integrals over `V^{out}_n` and `W ∈ 𝒲` of the term of the region at the
setting of the fibre of `φ`, with `Φ` of the fibre (the summand of `regionChangeSum`). -/
abbrev regionChangeFibre (F : GField G (C.cellNum (n + 1)) → ℝ) (φ : f.Fields) : ℂ :=
  ∫ Vout : t.label.stepOutBonds Ω → G.carrier, ∫ w in (T.componentFibre hT f φ).regularSet Ω Vout,
    (T.componentFibre hT f φ).outerFactor Ω F w Vout •
      (T.componentFibre hT f φ).regionChangeTerm Ω R t' Λ (f.fibreReducedIntegrand c φ) w Vout
    ∂(Measure.pi fun _ ↦ haar G) ∂(Measure.pi fun _ ↦ haar G)

/-- **The integrand of a new term against `F`, integrated over `(V^{out}_n, W, A'^{out})`, is the
term of its region at almost every fibre** (Core, the proof of `lem:step-term`, "The change of
variables"): for a term at which the reduced integrand `Φ` is bounded, under the hypotheses of
`prop:boundary-change` with `ϑ_n ≤ (π/2) C₁₂ ε_n`, if the integrand of the new term against `F` is
integrable.  Fubini's theorem over `V^{out}_n`, `W` and `A'^{out}`, and at each fibre
`StepIdentitySetting.outerFactor_smul_regionChangeTerm_eq_integral`; off `𝒲` the integrand of the
new term vanishes. -/
theorem integral_stepTermIntegrand_ae_eq (hΦb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M)
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (F : GField G (C.cellNum (n + 1)) → ℝ)
    (hFint : Integrable (fun y ↦ t.stepTermIntegrand c f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ)) (t.stepTermMeasure c f T Ω R Λ)) :
    (fun φ ↦ ∫ q, t.stepTermIntegrand c f T hT Ω R t' Λ (φ, q) •
        (F (t.stepTermToBlock c f T Ω R Λ (φ, q)) : ℂ)
        ∂(Measure.pi fun _ ↦ haar G).prod ((Measure.pi fun _ ↦ haar G).prod volume)) =ᵐ[
      f.componentMeasure] t.regionChangeFibre c f T hT Ω R t' Λ F := by
  filter_upwards [hFint.prod_right_ae] with φ hφ
  rw [integral_prod _ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hφ.prod_right_ae] with Vout hV
  rw [integral_prod _ hV,
    ← integral_indicator ((T.componentFibre hT f φ).isStepReferenceFamily Ω Vout).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  by_cases hw : w ∈ (T.componentFibre hT f φ).regularSet Ω Vout
  · rw [Set.indicator_of_mem hw]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun Aout ↦ ?_)).trans
      ((T.componentFibre hT f φ).outerFactor_smul_regionChangeTerm_eq_integral hB hN hΛn hR t'
        Λ hw hϑ (f.measurable_fibreReducedIntegrand_right c φ).stronglyMeasurable
        (f.exists_norm_fibreReducedIntegrand_le hΦb φ) F).symm
    exact (smul_eq_mul _ _).trans ((mul_comm _ _).trans (Complex.real_smul ..).symm)
  · rw [Set.indicator_of_notMem hw]
    exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun Aout ↦
      ((congrArg (· • _) (StepIdentitySetting.stepTermIntegrand_of_notMem_regularSet
        (T := T.componentFibre hT f φ) (R := R) (t' := t') (Λ := Λ)
        (Φ := f.fibreReducedIntegrand c φ) (Aout := Aout) hw)).trans (zero_smul ℂ _) : _ = (0 : ℂ)))

/-- The integrand of a new term against a bounded Borel function is integrable if the integrand
is (`ExpansionTerm.integrable_smul_comp_toBlock`). -/
theorem integrable_stepTermIntegrand_smul
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    Integrable (fun y ↦ t.stepTermIntegrand c f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ)) (t.stepTermMeasure c f T Ω R Λ) := by
  obtain ⟨cF, hcF⟩ := hFb
  exact (t.stepTerm c f T hT Ω R t' Λ hm).integrable_smul_comp_toBlock hint
    (Complex.measurable_ofReal.comp hF).stronglyMeasurable (c := cF) fun V ↦ by simpa using hcF V

/-- **The integral of a function against a new term is the integral, over the fields of the
components, of the term of its region at the fibres** (Core, the proof of `lem:step-term`, "The
change of variables"), if the integrand of the new term is integrable:

`∫ F d𝐓^{(n+1)} = ∫ ∫ ∫_{W ∈ 𝒲} F χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · regionChangeTerm
  dW dV^{out}_n d∏_X τ_X(φ)`

(`regionChangeFibre`), by Fubini's theorem over `φ` and `integral_stepTermIntegrand_ae_eq`. -/
theorem complexIntegral_stepTerm (hΦb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M)
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    (t.stepTerm c f T hT Ω R t' Λ hm).complexIntegral (fun V ↦ (F V : ℂ)) =
      ∫ φ, t.regionChangeFibre c f T hT Ω R t' Λ F φ ∂f.componentMeasure := by
  have hFint := integrable_stepTermIntegrand_smul hm hint hF hFb
  change ∫ y, t.stepTermIntegrand c f T hT Ω R t' Λ y •
      (F (t.stepTermToBlock c f T Ω R Λ y) : ℂ) ∂(t.stepTermMeasure c f T Ω R Λ) = _
  rw [integral_prod _ hFint]
  exact integral_congr_ae (integral_stepTermIntegrand_ae_eq hΦb hB hN hΛn hR hϑ F hFint)

/-- **The term of a region at the fibres is integrable over the fields of the components** when
the integrand of the new term is (`Integrable.integral_prod_left`,
`integral_stepTermIntegrand_ae_eq`). -/
theorem integrable_regionChangeFibre (hΦb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M)
    {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛn : T.ContainsBoundaryHull Ω)
    (hR : R ⊆ t.label.regionInnerCubes Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n))
    (hm : Measurable (t.stepTermIntegrand c f T hT Ω R t' Λ))
    (hint : Integrable (t.stepTermIntegrand c f T hT Ω R t' Λ) (t.stepTermMeasure c f T Ω R Λ))
    {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F) (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    Integrable (t.regionChangeFibre c f T hT Ω R t' Λ F) f.componentMeasure :=
  (integrable_stepTermIntegrand_smul hm hint hF hFb).integral_prod_left.congr
    (integral_stepTermIntegrand_ae_eq hΦb hB hN hΛn hR hϑ F
      (integrable_stepTermIntegrand_smul hm hint hF hFb))

/-- **`eq:step-term`: the step of a term of a density is the sum of the new terms** (Core,
`lem:step-term`, `eq:step-term`, in the form of `def:step-operation`): under the hypotheses of the
identity of the step for a term (`HasHistorySupport.complexIntegral_eq_integral_regionChangeSum`:
the integrand is carried by the history set and the support of `χ_n(Ω_n)`, the state off the Haar
block reads the fields of the components, the integrand is integrable, the reduced integrand `Φ` is
bounded and invariant on the fibres under the gauge transformations of the step, the data are
regular with `ε' = 2 L² (1 + κ_s) ε̂` on the support of every region whose weight does not vanish
(`StepDataRegular`), the reference families exist at every data, the hypotheses of
`prop:boundary-change` on the numbers with `Λ_n ∩ Ω₁^∼ ⊆ W(Ω_{n+1})`, a threshold `t' ≤ ϑ_n` of the
regions), with `ϑ_n ≤ (π/2) C₁₂ ε_n`, for every bounded Borel function `F` of the gauge fields of
`T^{(n+1)}`,

`∫ F(M(V_n)) d𝐓_n[χ_n(Ω_n) e^{𝒲(U_n) − E}] = Σ_{Ω_{n+1}} Σ_𝖱 Σ_{Λ_{n+1}} ∫ F d T^{(n+1)}`,

the sums over the regions `Label.newRegions`, the sets `𝖱` of cubes of `Ω^{∼-1}_{n+1}` and the
unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, outside the integrals, with the new terms `stepTerm`.  The
identity of the step for a term, the sums taken out of the integral over the fields of the
components (`integrable_regionChangeFibre`), and Fubini's theorem for each new term
(`complexIntegral_stepTerm`), whose integrand is integrable (`integrable_stepTermIntegrand`).

The new terms carry `𝐓_{n+1}` of `def:step-operation` with the integrand in its measurable form
(`stepTermIntegrand`); where the hypotheses of the Core hold, its integral over the outer variable
is that of `χ_{n+1} e^{E₀} z^{(n)}_out` times the outer factor times
`ζ χ_n e^{𝒲(U_{n+1}) − E} e^{-½ S(A^out)} 𝖨` (`centralFactorIn_smul_regionChangeIntegral_eq`,
`outerFactor_smul_regionChangeTerm_eq`).  The local form of `lem:change-terms` and
`eq:step-exponent` are not yet reached (ledger). -/
theorem HasHistorySupport.complexIntegral_eq_sum_complexIntegral_stepTerm
    (hs : t.HasHistorySupport c) (hf : f.StateLocal) (hint : Integrable t.integrand t.measure)
    (hΦb : ∃ M, ∀ x, ‖t.reducedIntegrand c x‖ ≤ M) (hΦu : f.IsStepGaugeInvariant c hk)
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
    (hT : T.HasReferenceFamilies) (hreg : t.StepDataRegular c T) {B : BoundaryChangeConstants}
    (hB : K.IsBoundaryChangeConstants hr hG eMc O B)
    (hN : c.historyTests.BoundaryChangeNumbers B O n T.ε)
    (hΛ : ∀ Ω, T.ContainsBoundaryHull Ω)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius O n)) {t' : ℝ≥0∞}
    (ht' : t' ≤ c.historyTests.ϑ n) {F : GField G (C.cellNum (n + 1)) → ℝ} (hF : Measurable F)
    (hFb : ∃ c, ∀ V', |F V'| ≤ c) :
    t.complexIntegral (fun V ↦ (F (stepAverage C.toScales c.hr n hk V) : ℂ)) =
      ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
        (t.stepTerm c f T hT Ω R t' Λ
          (t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN (hΛ Ω))).complexIntegral
          (fun V ↦ (F V : ℂ)) := by
  rw [hs.complexIntegral_eq_integral_regionChangeSum hf hint hΦb hΦu T hT hreg hB hN hΛ ht' hF
    hFb]
  have hI : ∀ Ω, ∀ R ∈ (t.label.regionInnerCubes Ω).powerset, ∀ Λ,
      Integrable (t.regionChangeFibre c f T hT Ω R t' Λ F) f.componentMeasure :=
    fun Ω R hR Λ ↦ integrable_regionChangeFibre hΦb hB hN (hΛ Ω) (mem_powerset.1 hR) hϑ
      (t.measurable_stepTermIntegrand c f T hT Ω R t' Λ hB hN (hΛ Ω))
      (integrable_stepTermIntegrand hint hΦb T hT hB hN (hΛ Ω) hϑ ht' (mem_powerset.1 hR) Λ) hF hFb
  calc ∫ φ, (T.componentFibre hT f φ).regionChangeSum t' F (f.fibreReducedIntegrand c φ)
          ∂f.componentMeasure
      = ∫ φ, ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
          t.regionChangeFibre c f T hT Ω R t' Λ F φ ∂f.componentMeasure := rfl
    _ = ∑ Ω : t.label.newRegions hk, ∑ R ∈ (t.label.regionInnerCubes Ω).powerset, ∑ Λ,
          ∫ φ, t.regionChangeFibre c f T hT Ω R t' Λ F φ ∂f.componentMeasure := by
        rw [integral_finsetSum _ fun Ω _ ↦ integrable_finsetSum _ fun R hR ↦
          integrable_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ]
        refine Finset.sum_congr rfl fun Ω _ ↦ ?_
        rw [integral_finsetSum _ fun R hR ↦ integrable_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ]
        exact Finset.sum_congr rfl fun R hR ↦ integral_finsetSum _ fun Λ _ ↦ hI Ω R hR Λ
    _ = _ := Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦
        Finset.sum_congr rfl fun Λ _ ↦ (complexIntegral_stepTerm hΦb hB hN (hΛ Ω)
          (mem_powerset.1 hR) hϑ _
          (integrable_stepTermIntegrand hint hΦb T hT hB hN (hΛ Ω) hϑ ht' (mem_powerset.1 hR) Λ) hF
          hFb).symm

end CoreTerm

end WilsonLoop

end CoreLean
