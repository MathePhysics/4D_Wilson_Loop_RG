module

public import CoreLean.WilsonLoop.Core.ComplexGaussian
public import CoreLean.WilsonLoop.Core.ComplexGaussianBound
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianPhase

/-!
# Integrals of functions close to one against a complex Gaussian

For a symmetric complex form `Q` with positive definite real part and `|Im Q(x, x)| ≤ τ Re Q(x, x)`
the complex Gaussian `ν_Q` has the total variation at most `e^{τ dim E / 2}` relative to the
Gaussian probability measure of `Re Q`.  So the integral of a bounded function which is close to `1`
on a set of nearly full measure is close to `1`.  In particular this holds for `k e^{E}` with a
cut-off `k` and a small complex exponent `E`.

This is the complex counterpart of
`ProbabilityTheory.integral_cutoff_mul_exp_neg_half_add_div_mem_Icc`; the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:box-denominator`, "The extension") uses it for the
bound `|𝒥/𝒢 - 1| ≤ ½` at the complex backgrounds.

## Main statements

* `ProbabilityTheory.norm_complexGaussianRoot_mul_integral_reForm_le`: the total variation.
* `ProbabilityTheory.norm_complexGaussianIntegral_sub_one_le`: functions close to `1`.
* `ProbabilityTheory.norm_complexGaussianIntegral_cutoff_mul_cexp_sub_one_le`: a cut-off times the
  exponential of a small complex function.

## References

* Core, `prop:box-denominator` ("The integral", "The extension"), `lem:complex-gaussian`(ii).
-/

@[expose] public section

open MeasureTheory Complex Module

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {Q : E →L[ℝ] E →L[ℝ] ℂ}

/-- **The total variation of a complex Gaussian** (Core, `prop:box-denominator`, "The extension",
`∫ |e^{-H₂/2}| ≤ e^{C N α/κ} |𝒢|`): if `|Im Q(x, x)| ≤ τ Re Q(x, x)`, then
`|det(Q/2π)^{1/2}| ∫ e^{-Re Q/2} dμ ≤ e^{τ dim E/2}`. -/
theorem norm_complexGaussianRoot_mul_integral_reForm_le (hs : Q.IsSymmForm) (hp : Q.IsRePosDef)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re) :
    ‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-Q.reForm x / 2) ∂μ ≤
      Real.exp (finrank ℝ E * (τ / 2)) := by
  refine (norm_complexGaussianRoot_mul_integral_le μ ⟨hs, hp⟩ hp.posDef_reForm (κ := 1 + τ)
    fun x ↦ ?_).trans ?_
  · calc ‖Q x x‖ ≤ |(Q x x).re| + |(Q x x).im| := norm_le_abs_re_add_abs_im _
      _ ≤ (Q x x).re + τ * (Q x x).re := by
        gcongr
        exacts [(abs_of_nonneg (hp.re_nonneg x)).le, hτ x]
      _ = (1 + τ) * Q.reForm x := by rw [ContinuousLinearMap.reForm_apply]; ring
  · calc (1 + τ) ^ (finrank ℝ E / 2 : ℝ) ≤ Real.exp τ ^ (finrank ℝ E / 2 : ℝ) := by
          gcongr
          linarith [Real.add_one_le_exp τ]
      _ = Real.exp (finrank ℝ E * (τ / 2)) := by
        rw [← Real.exp_mul]
        ring_nf

/-- **A bounded function which is close to `1` on a set of nearly full measure has a complex
Gaussian integral close to `1`**: if `‖f‖ ≤ B` and `‖f - 1‖ ≤ δ` on `A`, then
`|∫ f dν_Q - 1| ≤ e^{τ dim E/2} (δ + (B + 1) γ(Aᶜ))` for the Gaussian probability measure `γ` of
`Re Q` and `|Im Q(x, x)| ≤ τ Re Q(x, x)`. -/
theorem norm_complexGaussianIntegral_sub_one_le (hs : Q.IsSymmForm) (hp : Q.IsRePosDef)
    {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re) {f : E → ℂ}
    (hf : AEStronglyMeasurable f μ) {A : Set E} (hA : MeasurableSet A) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ x, ‖f x‖ ≤ B) (hfA : ∀ x ∈ A, ‖f x - 1‖ ≤ δ) :
    ‖complexGaussianIntegral μ Q f - 1‖ ≤ Real.exp (finrank ℝ E * (τ / 2)) *
      (δ + (B + 1) * (μ.tilted fun x ↦ -Q.reForm x / 2).real Aᶜ) := by
  have hint := integrable_exp_neg_half_of_posDef hp.posDef_reForm μ
  have := isProbabilityMeasure_tilted hint
  set γ := μ.tilted fun x ↦ -Q.reForm x / 2
  have hZ := hp.posDef_reForm.integral_exp_neg_half_pos μ
  have hnorm : ∀ x, ‖cexp (-Q x x / 2)‖ = Real.exp (-Q.reForm x / 2) := fun x ↦ by
    rw [norm_exp, ContinuousLinearMap.reForm_apply]
    congr 1
    simp
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hcont : AEStronglyMeasurable (fun x ↦ cexp (-Q x x / 2)) μ :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hI : ∀ g : E → ℂ, AEStronglyMeasurable g μ → (∀ x, ‖g x‖ ≤ B + 1) →
      ComplexGaussianIntegrable μ Q g := fun g hg hgB ↦
    (hint.mul_const (B + 1)).mono' (hcont.smul hg) (.of_forall fun x ↦ by
      rw [norm_smul, hnorm]
      gcongr
      exact hgB x)
  have hI₁ := hI f hf fun x ↦ (hB x).trans (by linarith)
  have hI₂ := hI (fun _ ↦ 1) aestronglyMeasurable_const fun x ↦ by simpa
  have hg : ∀ x, ‖f x - 1‖ ≤ δ + Aᶜ.indicator (fun _ ↦ B + 1) x := fun x ↦ by
    by_cases hx : x ∈ A
    · simpa [hx] using hfA x hx
    · rw [Set.indicator_of_mem hx]
      calc ‖f x - 1‖ ≤ ‖f x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ δ + (B + 1) := by rw [norm_one]; linarith [hB x]
  have hgi : Integrable (fun x ↦ δ + Aᶜ.indicator (fun _ ↦ B + 1) x) γ :=
    (integrable_const δ).add ((integrable_const (B + 1)).indicator hA.compl)
  have hgi' : Integrable (fun x ↦ Real.exp (-Q.reForm x / 2) *
      (δ + Aᶜ.indicator (fun _ ↦ B + 1) x)) μ := by
    simpa only [smul_eq_mul] using (integrable_tilted_iff hint _).1 hgi
  rw [← complexGaussianIntegral_one μ ⟨hs, hp⟩, ← complexGaussianIntegral_sub hI₁ hI₂,
    complexGaussianIntegral_def, norm_smul]
  calc ‖complexGaussianRoot μ Q‖ * ‖∫ x, cexp (-Q x x / 2) • (f x - 1) ∂μ‖
      ≤ ‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-Q.reForm x / 2) *
          (δ + Aᶜ.indicator (fun _ ↦ B + 1) x) ∂μ := by
        gcongr
        refine norm_integral_le_of_norm_le hgi' (.of_forall fun x ↦ ?_)
        rw [norm_smul, hnorm]
        gcongr
        exact hg x
    _ = (‖complexGaussianRoot μ Q‖ * ∫ x, Real.exp (-Q.reForm x / 2) ∂μ) *
          ∫ x, (δ + Aᶜ.indicator (fun _ ↦ B + 1) x) ∂γ := by
        rw [integral_tilted]
        simp_rw [smul_eq_mul, div_mul_eq_mul_div, integral_div]
        rw [mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hZ.ne']
    _ ≤ Real.exp (finrank ℝ E * (τ / 2)) * ∫ x, (δ + Aᶜ.indicator (fun _ ↦ B + 1) x) ∂γ := by
        gcongr
        · exact integral_nonneg fun x ↦ (norm_nonneg _).trans (hg x)
        · exact norm_complexGaussianRoot_mul_integral_reForm_le μ hs hp hτ₀ hτ
    _ = _ := by
        rw [integral_add (integrable_const δ) ((integrable_const (B + 1)).indicator hA.compl),
          integral_indicator_const _ hA.compl]
        simp [mul_comm]

/-- **A cut-off times the exponential of a small complex function has a complex Gaussian integral
close to `1`** (Core, `prop:box-denominator`, "The integral" with "The extension"): for a function
`k` with values in `[0, 1]`, equal to `1` on `A`, and `‖e‖ ≤ η` where `k ≠ 0`,
`|∫ k e^{e} dν_Q - 1| ≤ e^{τ dim E/2} (e^η - 1 + (e^η + 1) γ(Aᶜ))`. -/
theorem norm_complexGaussianIntegral_cutoff_mul_cexp_sub_one_le (hs : Q.IsSymmForm)
    (hp : Q.IsRePosDef) {τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re) {k : E → ℝ}
    {e : E → ℂ} (hf : AEStronglyMeasurable (fun x ↦ (k x : ℂ) * cexp (e x)) μ) {A : Set E}
    (hA : MeasurableSet A) (hk₀ : ∀ x, k x ∈ Set.Icc (0 : ℝ) 1) (hkA : ∀ x ∈ A, k x = 1) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : ∀ x, k x ≠ 0 → ‖e x‖ ≤ η) :
    ‖complexGaussianIntegral μ Q (fun x ↦ (k x : ℂ) * cexp (e x)) - 1‖ ≤
      Real.exp (finrank ℝ E * (τ / 2)) * (Real.exp η - 1 +
        (Real.exp η + 1) * (μ.tilted fun x ↦ -Q.reForm x / 2).real Aᶜ) := by
  refine norm_complexGaussianIntegral_sub_one_le μ hs hp hτ₀ hτ hf hA
    (by linarith [Real.add_one_le_exp η]) (fun x ↦ ?_) fun x hx ↦ ?_
  · rcases eq_or_ne (k x) 0 with h0 | h0
    · simpa [h0] using (Real.exp_pos η).le
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (hk₀ x).1]
      calc k x * ‖cexp (e x)‖ ≤ 1 * Real.exp η := by
            gcongr
            · exact (hk₀ x).2
            · exact (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hη x h0))
        _ = Real.exp η := one_mul _
  · rw [hkA x hx, ofReal_one, one_mul]
    have h := norm_exp_sub_sum_le_exp_norm_sub_sum (e x) 1
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
    exact h.trans
      (sub_le_sub_right (Real.exp_le_exp.2 (hη x ((hkA x hx).trans_ne one_ne_zero))) 1)

end ProbabilityTheory
