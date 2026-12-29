module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.QuadraticForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Tilted

/-!
# The Gaussian measure of a positive definite quadratic form

On a finite-dimensional real vector space `E` with a Lebesgue (additive Haar) measure, a positive
definite quadratic form `Q` defines the probability measure

`dμ_Q(x) = Z⁻¹ e^{-Q(x)/2} dx`,  `Z = ∫ e^{-Q(x)/2} dx`,

the centred Gaussian measure whose covariance is the inverse of `Q`.  The normalisation makes it
independent of the choice of the Haar measure.

This is the measure `μ_C` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`(iii)): "the Gaussian probability measure with the covariance `C`", `C` the inverse
of a positive definite form.

## Main definitions

* `ProbabilityTheory.gaussianOfForm Q`: the measure `Z⁻¹ e^{-Q(x)/2} dx`, as the exponentially
  tilted measure `volume.tilted (-Q/2)` (`MeasureTheory.Measure.tilted`).

## Main statements

* `ProbabilityTheory.integrable_exp_neg_half_of_posDef`: for `Q` positive definite, `e^{-Q/2}` is
  integrable for every Haar measure, and `QuadraticMap.PosDef.integral_exp_neg_half_pos`: its
  integral is positive;
  `ProbabilityTheory.isProbabilityMeasure_gaussianOfForm`: `μ_Q` is a probability measure.
* `ProbabilityTheory.tilted_eq_gaussianOfForm`, `ProbabilityTheory.withDensity_eq_gaussianOfForm`:
  the measure does not depend on the Haar measure, and is the measure with the density
  `e^{-Q/2} / ∫⁻ e^{-Q/2}` with respect to any of them.
* `ProbabilityTheory.map_gaussianOfForm`: the image of `μ_Q` under a linear equivalence `e` is
  `μ_{Q ∘ e⁻¹}`.
* `ProbabilityTheory.integral_exp_associated_smul_gaussianOfForm`: tilting `μ_Q` by `e^{Q(·, w)}`
  translates it by `w`, `∫ e^{Q(x, w)} g(x) dμ_Q(x) = e^{Q(w)/2} ∫ g(x + w) dμ_Q(x)`, `Q(x, w)`
  the polar form; `ProbabilityTheory.integral_exp_associated_gaussianOfForm`: the exponential
  moments, `∫ e^{Q(x, w)} dμ_Q(x) = e^{Q(w)/2}`.
* `ProbabilityTheory.integral_gaussianOfForm`: `∫ g dμ_Q = ∫ Z⁻¹ e^{-Q/2} g dx`.

## Implementation notes

* **Junk value.**  `gaussianOfForm Q` is defined for every quadratic form; when `e^{-Q/2}` is not
  integrable (e.g. `Q` not positive semidefinite) it is the zero measure
  (`gaussianOfForm_of_not_integrable`).  The statements about it assume `Q.PosDef`.
* **The multivariate Gaussian.**  In coordinates `e : E ≃L[ℝ] (ι → ℝ)`, `μ_Q` is Mathlib's
  `ProbabilityTheory.multivariateGaussian 0 A⁻¹`, `A` the matrix of `Q`.  The proof of that
  identification goes through upstream's computation of the characteristic function of the
  density (`CoreLean.ComplexGauss.gaussM_eq`), and is in
  `CoreLean/WilsonLoop/Core/GaussianFormBridge.lean`
  (`ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian`).

## References

* Core, `def:unit-form`(iii), `lem:complex-gaussian`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

open Measure

section Definition

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]

/-- **The Gaussian measure of a quadratic form**, `dμ_Q(x) = Z⁻¹ e^{-Q(x)/2} dx` with
`Z = ∫ e^{-Q(x)/2} dx`, the measure tilted from `volume` by `-Q/2` (Core, `def:unit-form`(iii),
the measure `μ_C` with `C = Q⁻¹`).  It is a probability measure when `Q` is positive definite
(`isProbabilityMeasure_gaussianOfForm`) and the zero measure when `e^{-Q/2}` is not integrable. -/
def gaussianOfForm (Q : QuadraticForm ℝ E) : Measure E :=
  volume.tilted fun x ↦ -Q x / 2

/-- The definition of `gaussianOfForm`, as an equation: `μ_Q = volume.tilted (-Q/2)`. -/
theorem gaussianOfForm_def (Q : QuadraticForm ℝ E) :
    gaussianOfForm Q = volume.tilted fun x ↦ -Q x / 2 :=
  rfl

/-- **The integral against `μ_Q`**: `∫ g dμ_Q = ∫ Z⁻¹ e^{-Q/2} g dx`. -/
theorem integral_gaussianOfForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : QuadraticForm ℝ E) (g : E → F) :
    ∫ x, g x ∂gaussianOfForm Q =
      ∫ x, (Real.exp (-Q x / 2) / ∫ y, Real.exp (-Q y / 2)) • g x :=
  integral_tilted _ _

/-- The junk value: `μ_Q = 0` when `e^{-Q/2}` is not integrable. -/
theorem gaussianOfForm_of_not_integrable {Q : QuadraticForm ℝ E}
    (hQ : ¬Integrable fun x ↦ Real.exp (-Q x / 2)) : gaussianOfForm Q = 0 :=
  tilted_of_not_integrable hQ

end Definition

/-! ### Normalisation and independence of the Haar measure -/

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`e^{-Q/2}` is integrable** for a positive definite quadratic form `Q` and any Haar measure:
by coercivity, `e^{-Q/2} ≤ C (1 + ‖x‖)^{-(dim E + 1)}`. -/
theorem integrable_exp_neg_half_of_posDef [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) (μ : Measure E) [μ.IsAddHaarMeasure] :
    Integrable (fun x ↦ Real.exp (-Q x / 2)) μ := by
  obtain ⟨c, hc, hcQ⟩ := hQ.exists_mul_norm_sq_le
  set d : ℝ := Module.finrank ℝ E + 1
  have hd : 0 ≤ d := by positivity
  have hI : Integrable (fun x : E ↦ (1 + ‖x‖) ^ (-d)) μ :=
    integrable_one_add_norm (by simp [d])
  refine (hI.const_mul (Real.exp (d ^ 2 / (2 * c)))).mono'
    (Real.continuous_exp.comp
      (((QuadraticMap.continuous_of_finiteDimensional Q).neg).div_const 2)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_def_of_pos (by positivity),
    ← Real.exp_add, Real.exp_le_exp]
  have hl : Real.log (1 + ‖x‖) ≤ ‖x‖ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖x‖ by positivity)]
  have hsq : 0 ≤ (c * ‖x‖ - d) ^ 2 / (2 * c) := by positivity
  have he : (c * ‖x‖ - d) ^ 2 / (2 * c) = c * ‖x‖ ^ 2 / 2 - d * ‖x‖ + d ^ 2 / (2 * c) := by
    field_simp
    ring
  nlinarith [hcQ x, mul_le_mul_of_nonneg_left hl hd]

/-- **The Gaussian integral of a positive definite form is positive**: `0 < ∫ e^{-Q/2} dμ` for
every Haar measure `μ` (`integrable_exp_neg_half_of_posDef`). -/
theorem _root_.QuadraticMap.PosDef.integral_exp_neg_half_pos [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Q : QuadraticForm ℝ E} (hQ : Q.PosDef) (μ : Measure E)
    [μ.IsAddHaarMeasure] : 0 < ∫ x, Real.exp (-Q x / 2) ∂μ :=
  integral_exp_pos (integrable_exp_neg_half_of_posDef hQ μ)

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **`μ_Q` does not depend on the Haar measure**: `μ.tilted (-Q/2) = μ_Q` for every Haar
measure `μ`, a constant multiple of `volume`. -/
theorem tilted_eq_gaussianOfForm [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : QuadraticForm ℝ E) :
    μ.tilted (fun x ↦ -Q x / 2) = gaussianOfForm Q := by
  rw [isAddLeftInvariant_eq_smul μ volume, gaussianOfForm, ENNReal.smul_def,
    tilted_smul_measure (by simpa using (addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne')
      ENNReal.coe_ne_top]

/-- **`μ_Q` has the density `e^{-Q/2} / ∫⁻ e^{-Q/2}` with respect to any Haar measure** `μ`, the
form in which upstream writes it (`CoreLean.WalkLocal.retainedFluctuation_normalized_gaussian`).
No hypothesis on `Q`: when `e^{-Q/2}` is not integrable both sides vanish. -/
theorem withDensity_eq_gaussianOfForm [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (Q : QuadraticForm ℝ E) :
    (μ.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-Q x / 2)) /
      ∫⁻ y, ENNReal.ofReal (Real.exp (-Q y / 2)) ∂μ) = gaussianOfForm Q := by
  rw [← tilted_eq_gaussianOfForm μ, tilted_eq_withDensity_div_lintegral]
  exact (((QuadraticMap.continuous_of_finiteDimensional Q).neg).div_const 2).aemeasurable

/-- **For `Q` positive definite, `μ_Q` is a probability measure.** -/
theorem isProbabilityMeasure_gaussianOfForm [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E}
    (hQ : Q.PosDef) :
    IsProbabilityMeasure (gaussianOfForm Q) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_half_of_posDef hQ volume)

/-- **Tilting `μ_Q` by the exponential of a linear functional translates it**:
`∫ e^{Q(x, w)} g(x) dμ_Q(x) = e^{Q(w)/2} ∫ g(x + w) dμ_Q(x)`, `Q(x, w)` the polar form
(`QuadraticMap.associated`).  By completing the square,
`e^{Q(x, w)} e^{-Q(x)/2} = e^{Q(w)/2} e^{-Q(x - w)/2}`, and the Haar measure is translation
invariant.  No hypothesis on `Q` or `g`: when an integral does not exist, both sides vanish. -/
theorem integral_exp_associated_smul_gaussianOfForm [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : QuadraticForm ℝ E) (w : E) (g : E → F) :
    ∫ x, Real.exp (QuadraticMap.associated Q x w) • g x ∂gaussianOfForm Q =
      Real.exp (Q w / 2) • ∫ x, g (x + w) ∂gaussianOfForm Q := by
  rw [integral_gaussianOfForm, integral_gaussianOfForm]
  set Z := ∫ y, Real.exp (-Q y / 2)
  have hshift : ∀ x, (Real.exp (-Q x / 2) / Z) • Real.exp (QuadraticMap.associated Q x w) • g x =
      Real.exp (Q w / 2) • (Real.exp (-Q (x - w) / 2) / Z) • g x := fun x ↦ by
    rw [smul_smul, smul_smul, ← mul_div_right_comm, ← mul_div_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 3
    simp only [← QuadraticMap.associated_eq_self_apply ℝ, map_sub, LinearMap.sub_apply,
      QuadraticMap.associated_isSymm ℝ Q w x]
    ring
  simp_rw [hshift, integral_smul]
  rw [← integral_add_right_eq_self _ w]
  simp_rw [add_sub_cancel_right]

/-- **The exponential moments of `μ_Q`**: `∫ e^{Q(x, w)} dμ_Q(x) = e^{Q(w)/2}` for `Q` positive
definite, `Q(x, w)` its polar form (`QuadraticMap.associated`). -/
theorem integral_exp_associated_gaussianOfForm [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E}
    (hQ : Q.PosDef) (w : E) :
    ∫ x, Real.exp (QuadraticMap.associated Q x w) ∂gaussianOfForm Q = Real.exp (Q w / 2) := by
  have := isProbabilityMeasure_gaussianOfForm hQ
  simpa using integral_exp_associated_smul_gaussianOfForm Q w fun _ ↦ (1 : ℝ)

/-- **The image of `μ_Q` under a linear equivalence** `e : E ≃L[ℝ] E'` is the measure of the
form `Q ∘ e⁻¹`. -/
theorem map_gaussianOfForm [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [MeasureSpace E'] [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure]
    (Q : QuadraticForm ℝ E) (e : E ≃L[ℝ] E') :
    (gaussianOfForm Q).map e = gaussianOfForm (Q.comp (e.symm : E' →ₗ[ℝ] E)) := by
  have : FiniteDimensional ℝ E' := e.toLinearEquiv.finiteDimensional
  set e' : E ≃ᵐ E' := e.toHomeomorph.toMeasurableEquiv
  have := e.isAddHaarMeasure_map (volume : Measure E)
  have h := map_tilted (μ := (volume : Measure E)) e'
    (fun y ↦ -(Q.comp (e.symm : E' →ₗ[ℝ] E)) y / 2)
  have he' : (e' : E → E') = e := rfl
  rw [he', tilted_eq_gaussianOfForm ((volume : Measure E).map e)] at h
  rw [gaussianOfForm, ← h]
  congr 2
  funext x
  simp

end Haar

end ProbabilityTheory
