module

public import CoreLean.WilsonLoop.Core.ChangeTerms
public import CoreLean.WilsonLoop.Core.StepJacobianBound
public import CoreLean.WilsonLoop.Core.StepTermIntegrable
public import CoreLean.WilsonLoop.Core.StepTermMonotone

/-!
# The integrand of a new term is bounded by its test function and the weight `ζ`

The integrand of a new term of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`)
at a fibre (`HistoryTests.StepIdentitySetting.stepTermIntegrand`) is

`χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)} · |det DΨ_{n+1}| 𝟏_Λ χ^{(n)} ⋯ ·
  ∫ χ^{(n)}(Λ) ζ(Ω^c_{n+1}) χ_n e^{-g_n⁻² 𝐆} (𝒥 / 𝒥|_{A=0}) Φ dA^in`.

Every factor other than `χ_{n+1}(Ω_{n+1})` and `ζ(Ω^c_{n+1})` is bounded: the tests and the
exponential of the gauge fixing by `1`, `z^{(n)}` at the reference field by
`lem:jacobian-factor`(iv) (`centralFactor_stepReference_le`), the ratio `𝒥 / 𝒥|_{A=0}` by
`lem:jacobian-factor`(ii),(iv) (`exists_forall_setting_abs_stepJacobianRatio_le`), `Φ` by
hypothesis, `|det DΨ_{n+1}|` on `𝒜'` by `lem:change-terms`(i) and `prop:boundary-change`(i)
(`BoundaryChangeConstants.Holds.exists_abs_det_fderiv_change_le`), and the integral over the inner
variable by the volume of the compact set `g_n ‖A^in‖_∞ ≤ (π/2) C₁₂ ε_n` to which `χ^{(n)}(Λ)`
confines it (`BoundaryChangeStep.norm_regionInnerIntegral_le_mul_measureReal`).  The integrand is
therefore at most a constant (`StepIdentitySetting.stepTermConstant`) times `χ_{n+1}(Ω_{n+1})`
times any bound of `ζ(Ω^c_{n+1})` at the new field
(`StepIdentitySetting.norm_stepTermIntegrand_le_mul`), with a constant that does not depend on the
data and the fixed field of the setting, so that it serves all fibres of a term.

## Main definitions

* `HistoryTests.StepIdentitySetting.stepTermConstant`: the constant `e^{E₀} z̄ c_D c_J c_Φ vol(𝒜)`
  of the bound of the integrand of a new term at a fibre.

## Main statements

* `BoundaryChangeConstants.Holds.exists_abs_det_fderiv_change_le`: `|det DΨ_{n+1}|` is bounded on
  `𝒜'`, uniformly over the steps under the hypotheses of `prop:boundary-change`.
* `HistoryTests.StepIdentitySetting.norm_stepTermIntegrand_le_mul`: the bound of the integrand of
  a new term at a fibre.

## References

* Core, `lem:step-term` and its proof ("The Gaussian weight"), `prop:boundary-change`(i),
  `lem:change-terms`(i), `eq:change-jacobian`, `lem:jacobian-factor`(ii),(iv),
  `def:step-weights`(i).
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The Jacobian of the change of variables -/

namespace BoundaryChangeConstants.Holds

variable {H : HistoryTests C G} {B : BoundaryChangeConstants} {O : OldTestsConstants}
  {eM₁ R₂ : ℕ}

/-- **`|det DΨ_{n+1}|` is bounded on `𝒜'`, uniformly over the steps** (Core, `lem:change-terms`(i)
with the bound (i) of `prop:boundary-change`): one constant `c ≥ 0` bounds `|det DΨ_{n+1}(A')|` at
every `A' ∈ 𝒜'` of every step of a choice `σ` under the hypotheses of the proposition, whatever its
field `V_n`, data, support, `ε̂` and coupling.  The uniform bound is ours: the Core does not state
it.  In the Core this follows from `eq:change-jacobian` and (i) under the hypothesis
`2 C₁₃² ε̂ e^{-δ₂ M₂ R_{n+1}} ≤ ϑ_n` of `lem:step-term` (so `‖𝐇^{(n)}‖ ≤ ϑ_n/(2C₁₃)`); here it needs
only `‖𝐇^{(n)}‖ ≤ ϑ_n`, through `exists_abs_det_fderiv_boundaryChange_le`.  It follows from
`exists_abs_det_fderiv_boundaryChange_le` with `h = C₁₃ ε̂ e^{-δ₂ M₂ R_{n+1}}`, the bound of (i)
(`norm_boundaryField_le`), and `24 h ≤ ϑ_n` (`BoundaryChangeParams.twentyFour_mul_fieldBound_le`):
`c = (1 + C/24)^{dim 𝔤 · #𝖻^*(Ω_{n+1})}`. -/
theorem exists_abs_det_fderiv_change_le (h : B.Holds O H eM₁ R₂) {n : ℕ} {ℓ : Label C n}
    {hk : n < C.k} (σ : ℓ.StepChoice hk) :
    ∃ c, 0 ≤ c ∧ ∀ S : H.BoundaryChangeStep eM₁ R₂ σ, S.Hyp B O → ∀ A' ∈ S.preDomain,
      |(fderiv ℝ S.change A').det| ≤ c := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_abs_det_fderiv_boundaryChange_le.{0}
  refine ⟨(1 + C₀ / 24) ^ (Module.finrank ℝ (LieSpace H.cubeTest.hG) *
    Fintype.card (ℓ.stepUnitBonds σ)), by positivity, fun S hS A' hA' ↦ ?_⟩
  have hϑ := hS.toReal_ϑ_pos
  have h24 := hS.twentyFour_mul_fieldBound_le
  have h0 := B.fieldBound_nonneg O C (n + 1) hS.ε_pos.le
  rw [S.change_eq_boundaryChange]
  refine (hD (A := A') hS.g_pos hϑ hS.toReal_ϑ_le h0 (by linarith)
    (fun _ hb ↦ h.norm_boundaryField_le S hS hb) fun b _ ↦ hA'.1 b).trans
    (pow_le_pow_left₀ ?_ ?_ _)
  · positivity
  · have hf : B.fieldBound O C (n + 1) S.ε / (H.ϑ n).toReal ≤ 1 / 24 := by
      rw [div_le_iff₀ hϑ]
      linarith
    have := mul_le_mul_of_nonneg_left hf hC₀.le
    rw [mul_div_assoc]
    linarith

end BoundaryChangeConstants.Holds

/-! ### The bound of the integrand of a new term at a fibre -/

namespace HistoryTests.StepIdentitySetting

variable {H : HistoryTests C G} [NeZero N] {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {T : H.StepIdentitySetting O K hr hG eMc ℓ hk}
  {Ω : ℓ.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {t' : ℝ≥0∞}
  {Λ : Finset (C.r (n + 1) hk).Idx} {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier}
  {Vout : ℓ.stepOutBonds Ω → G.carrier}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (T Ω R Λ) in
/-- **The constant `e^{E₀} z̄ c_D c_J c_Φ vol(𝒜)` of the bound of the integrand of a new term at a
fibre** (`norm_stepTermIntegrand_le_mul`), for bounds `c_D` of `|det DΨ_{n+1}|`, `c_J` of
`|𝒥 / 𝒥|_{A=0}|` and `c_Φ` of `‖Φ‖`: `z̄` bounds `z^{(n)}` (`stepCentralBound`) and `vol(𝒜)` is the
volume of the domain `g_n ‖A^in‖_∞ ≤ (π/2) C₁₂ ε_n` of the inner variable. -/
def stepTermConstant (cD cJ cΦ : ℝ) : ℝ :=
  Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
      ((C.r (n + 1) hk).unionSites Ω)) *
    H.stepCentralBound ℓ T.hLR Ω * cD * cJ * cΦ *
    volume.real (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) :
      Set ((Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace H.cubeTest.hG))

variable (T Ω R Λ) in
/-- The constant of the bound of the integrand of a new term at a fibre is nonnegative. -/
theorem stepTermConstant_nonneg {cD cJ cΦ : ℝ} (hcD : 0 ≤ cD) (hcJ : 0 ≤ cJ) (hcΦ : 0 ≤ cΦ) :
    0 ≤ T.stepTermConstant Ω R Λ cD cJ cΦ := by
  have := H.stepCentralBound_nonneg ℓ T.hLR Ω
  have := measureReal_nonneg (μ := volume)
    (s := (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) :
      Set ((Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace H.cubeTest.hG)))
  unfold stepTermConstant
  positivity

/-- **The factors of the integrand over `A` are bounded by a bound of `ζ(Ω^c_{n+1})`**: on the
domain, `ζ χ_n e^{-g_n⁻² 𝐆} ≤ ζ ≤ a` (`stepFieldWeight_le_stepZeta`), `|𝒥 / 𝒥|_{A=0}| ≤ c_J` and
`‖Φ‖ ≤ c_Φ`; off the domain the function is `0`. -/
theorem norm_indicator_fluctFactor_le {Φ : GField G (C.cellNum n) → E} {cΦ : ℝ}
    (hΦ : ∀ V, ‖Φ V‖ ≤ cΦ) {cJ : ℝ}
    (hJ : ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ cJ)
    {a : ℝ} (ha : ∀ V, H.stepZeta ℓ hk T.g Ω V (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≤ a)
    (A : ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG) :
    ‖(fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)).indicator
      (fun A ↦ T.fluctFactor Ω Φ A w (T.outField Ω Vout)) A‖ ≤ a * cJ * cΦ := by
  have h0 := zero_mem_fluctDomain (β := ℓ.regionUnitBonds Ω) (hG := H.cubeTest.hG) (g := T.g)
    (H.stepRadius_nonneg O n)
  have hJ0 := (abs_nonneg _).trans (hJ 0 h0)
  have hΦ0 := (norm_nonneg _).trans (hΦ 1)
  have ha0 := (H.stepZeta_nonneg ℓ hk T.g Ω 1 _).trans (ha 1)
  by_cases hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)
  swap
  · rw [Set.indicator_of_notMem hA, norm_zero]
    positivity
  rw [Set.indicator_of_mem hA, fluctFactor, stepFluctFactor, norm_smul, norm_mul,
    Real.norm_of_nonneg (H.stepFieldWeight_nonneg ℓ _ T.g _ _), Real.norm_eq_abs]
  refine mul_le_mul (mul_le_mul ((H.stepFieldWeight_le_stepZeta ℓ hk T.g _ _ _).trans (ha _))
    (hJ A hA) (abs_nonneg _) ha0) (hΦ _) (norm_nonneg _) (mul_nonneg ha0 hJ0)

/-- **The integrand of a new term is at most a constant times `χ_{n+1}(Ω_{n+1})` and a bound of
`ζ(Ω^c_{n+1})`** (Core, the proof of `lem:step-term`, "The Gaussian weight"), at a field `W ∈ 𝒲`,
a field `V^{out}_n` and every outer variable, for `ϑ_n ≤ (π/2) C₁₂ ε_n`: if `‖Φ‖ ≤ c_Φ`,
`|𝒥 / 𝒥|_{A=0}| ≤ c_J` on the domain, `0 ≤ c_D` bounds `|det DΨ_{n+1}|` on `𝒜'` at the step of
the fibre, and `ζ(Ω^c_{n+1})(V_n, ·) ≤ a` at the new field `(W, M(V^{out}_n))` for every `V_n`, then

`‖stepTermIntegrand‖ ≤ e^{E₀} z̄ c_D c_J c_Φ vol(𝒜) · χ_{n+1}(Ω_{n+1}) a`

(`stepTermConstant`), with `z̄ = (L^{3d} e^{d/3})^{#𝖼'}` the bound of `z^{(n)}`
(`stepCentralBound`, `centralFactor_stepReference_le`) and `vol(𝒜)` the volume of the domain
`g_n ‖A^in‖_∞ ≤ (π/2) C₁₂ ε_n` of the inner variable
(`BoundaryChangeStep.norm_regionInnerIntegral_le_mul_measureReal`).  The tests of the outer
variable lie in `[0, 1]`. -/
theorem norm_stepTermIntegrand_le_mul (hw : w ∈ T.regularSet Ω Vout)
    (hϑ : H.ϑ n ≤ ENNReal.ofReal (H.stepRadius O n)) {Φ : GField G (C.cellNum n) → E} {cΦ : ℝ}
    (hΦ : ∀ V, ‖Φ V‖ ≤ cΦ) {cJ : ℝ}
    (hJ : ∀ A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n),
      |H.stepJacobianRatio ℓ T.hLR Ω (T.W Ω).sites T.V T.g A w (T.outField Ω Vout)| ≤ cJ)
    {cD : ℝ} (hcD : 0 ≤ cD)
    (hD : ∀ A' ∈ (T.fibreStep (.ofCascade Ω R Λ) w Vout).preDomain,
      |(fderiv ℝ (T.fibreStep (.ofCascade Ω R Λ) w Vout).change A').det| ≤ cD)
    {a : ℝ} (ha : ∀ V, H.stepZeta ℓ hk T.g Ω V (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) ≤ a)
    (Aout : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ → LieSpace H.cubeTest.hG) :
    ‖T.stepTermIntegrand Ω R t' Λ Φ w Vout Aout‖ ≤
      T.stepTermConstant Ω R Λ cD cJ cΦ *
      (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
        (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) * a) := by
  set S := T.fibreStep (.ofCascade Ω R Λ) w Vout
  have hχ := H.regionTest_mem_Icc (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
    (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout))
  have hJ0 := (abs_nonneg _).trans (hJ 0 (zero_mem_fluctDomain (H.stepRadius_nonneg O n)))
  have hΦ0 := (norm_nonneg _).trans (hΦ 1)
  have ha0 := (H.stepZeta_nonneg ℓ hk T.g Ω 1 _).trans (ha 1)
  have hz := T.centralFactor_stepReference_le Ω hw
  have hz0 := (centralFactor_nonneg _ _).trans hz
  by_cases hA : Aout ∈ S.outerPreDomain Λ
  swap
  · rw [stepTermIntegrand_of_notMem_outerPreDomain hA, norm_zero]
    exact mul_nonneg (T.stepTermConstant_nonneg Ω R Λ hcD hJ0 hΦ0) (mul_nonneg hχ.1 ha0)
  have hO : S.regionOuterFactor Λ (H.ϑ n) t' (ℓ.regionInnerCubes Ω \ R) R (H.stepRadius O n)
      Aout ≤ cD := by
    have hW := S.regionChangeWeight_mem_Icc (H.ϑ n) t'
      ((ℓ.regionInnerCubes Ω \ R) \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) R Λ
      (C.fluctOnBonds n hk _ Aout)
    rw [BoundaryChangeStep.regionOuterFactor]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hW.1)
      (Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _ |>.trans (by simp))).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hW.2).trans (hD _ hA))
  have hI := S.norm_regionInnerIntegral_le_mul_measureReal T.hyp.g_pos hϑ
    (norm_indicator_fluctFactor_le hΦ hJ ha) Aout
  rw [stepTermIntegrand_of_mem hw hA, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (stepOuterWeight_nonneg ..) (BoundaryChangeStep.regionOuterFactor_nonneg ..)),
    stepOuterWeight]
  calc _ ≤ (H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω)
          (H.stepNewField ℓ T.hLR Ω w (T.outField Ω Vout)) *
          Real.exp (stepConstant H.cubeTest.hG C.toScales n hk T.g (H.ε n).toReal
            ((C.r (n + 1) hk).unionSites Ω)) *
          H.stepCentralBound ℓ T.hLR Ω * cD) *
        (a * cJ * cΦ * volume.real (fluctDomain H.cubeTest.hG T.g (H.stepRadius O n) :
          Set ((Label.StepChoice.ofCascade Ω R Λ).innerBonds Λ → LieSpace H.cubeTest.hG))) := by
        have hχe := mul_nonneg hχ.1 (Real.exp_pos (stepConstant H.cubeTest.hG C.toScales n hk T.g
          (H.ε n).toReal ((C.r (n + 1) hk).unionSites Ω))).le
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hz hχe) hO
          (BoundaryChangeStep.regionOuterFactor_nonneg ..) (mul_nonneg hχe hz0)) hI (norm_nonneg _)
          (mul_nonneg (mul_nonneg hχe hz0) hcD)
    _ = _ := by
        rw [stepTermConstant]
        ring

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
