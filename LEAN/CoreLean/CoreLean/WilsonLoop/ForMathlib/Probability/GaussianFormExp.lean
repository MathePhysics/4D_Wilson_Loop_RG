module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Radical
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gaussian integrals with a linear term or a quadratic perturbation of low rank

Let `Q` be a positive definite quadratic form on a finite-dimensional real space `E`, `μ_Q` its
Gaussian probability measure `Z⁻¹ e^{-Q/2} dx` (`ProbabilityTheory.gaussianOfForm`), and `K` a
quadratic form with `K ≤ θ Q`, `0 ≤ θ < 1`, of rank at most `r`.  Then

`∫ e^{K/2} dμ_Q ≤ (1 - θ)^{-r/2}`:

the bound depends on the rank of `K` and not on the dimension of `E`.  The Balaban Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) uses it in the step E of the proof of
`lem:activity-term`, for the standard Gaussian measure of all the fields and a form which reads a
field through its source on a few cubes; the statements for the standard Gaussian measure are in
`CoreLean/WilsonLoop/Core/StdGaussianExp.lean`.  For a linear functional `ℓ` in the exponent the
integral is explicit, `∫ e^{-Q/2 + ℓ} dx = e^{½⟨ℓ, Q⁻¹ℓ⟩} ∫ e^{-Q/2} dx`.

## Main statements

* `QuadraticMap.PosDef.integral_exp_neg_half_add`: **the Gaussian integral with a linear term**, for
  every additive Haar measure; `QuadraticMap.PosDef.integrable_exp_neg_half_add`: it converges.
* `ProbabilityTheory.integral_exp_neg_half_sub_le`:
  `∫ e^{-(Q - K)/2} dμ ≤ (1-θ)^{-r/2} ∫ e^{-Q/2} dμ` for every additive Haar measure `μ`;
  `integrable_exp_neg_half_sub`: the integral converges.
* `ProbabilityTheory.integral_exp_half_gaussianOfForm_le`: **`∫ e^{K/2} dμ_Q ≤ (1-θ)^{-r/2}`**;
  `integral_exp_half_comp_gaussianOfForm_le`: the same for `K = K' ∘ L`, `L : E → F` linear, with
  `r = dim F`; `integrable_exp_half_gaussianOfForm`: the integrals converge.
* `Real.one_sub_rpow_neg_le_exp`: `(1 - θ)^{-s} ≤ e^{2θs}` for `0 ≤ θ ≤ 1/2`, `s ≥ 0`.

## Implementation notes

* **The rank.**  The rank of `K` is the codimension of its radical (`QuadraticMap.radical`), so
  that "rank at most `r`" is `dim E ≤ r + dim (rad K)`; the rank of `K' ∘ L` is at most `dim F`
  (`QuadraticMap.finrank_le_finrank_add_finrank_radical_comp`).
* **No sign, no diagonalisation.**  `K` need not be positive semidefinite, as in the Core: its
  negative part only helps.  The Core diagonalises `K` and computes `det(I - 2𝒦)^{-1/2}`.  Here the
  bound is the change of variables by a map `S` with `Q ∘ S ≤ Q - K` and `det S = (1-θ)^{r/2}`
  (`QuadraticMap.PosDef.exists_apply_le_sub_and_det_eq`).
  (`LinearMap.IsPositive.integral_exp_neg_inner_div_two` is the exact integral, with the
  determinant, for an operator on an inner product space.)

## References

* Core, `lem:activity-term` (the proof, step E).
-/

@[expose] public section

open MeasureTheory Module

/-- `(1 - θ)^{-s} ≤ e^{2θs}` for `0 ≤ θ ≤ 1/2` and `s ≥ 0`, from `-log(1 - θ) ≤ 2θ` (Core, the
proof of `lem:activity-term`, step E). -/
theorem Real.one_sub_rpow_neg_le_exp {θ s : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ ≤ 1 / 2) (hs : 0 ≤ s) :
    (1 - θ) ^ (-s) ≤ Real.exp (2 * θ * s) := by
  have h1 : 0 < 1 - θ := by linarith
  have h2 : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
    rw [inv_le_iff_one_le_mul₀ h1]
    nlinarith
  rw [Real.rpow_def_of_pos h1, Real.exp_le_exp]
  nlinarith [Real.one_sub_inv_le_log_of_pos h1]

noncomputable section

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q K : QuadraticForm ℝ E} {θ : ℝ} {r : ℕ}

section Haar

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The Gaussian integral with a linear term**:
`∫ e^{-Q/2 + ℓ} dμ = e^{½⟨ℓ, Q⁻¹ℓ⟩} ∫ e^{-Q/2} dμ`, the exponential moments of the Gaussian measure
of `Q` (`integral_exp_associated_gaussianOfForm`) for the functional `ℓ = Q(·, Q⁻¹ℓ)`. -/
theorem _root_.QuadraticMap.PosDef.integral_exp_neg_half_add (hQ : Q.PosDef)
    (ℓ : StrongDual ℝ E) : ∫ x, Real.exp (-Q x / 2 + ℓ x) ∂μ =
      Real.exp (1 / 2 * Q.invBilinDual ℓ ℓ) * ∫ x, Real.exp (-Q x / 2) ∂μ := by
  let _ : MeasureSpace E := ⟨μ⟩
  have h := hQ.nondegenerate_associated
  have hw := integral_exp_associated_gaussianOfForm hQ (Q.associatedInv ℓ)
  simp_rw [QuadraticMap.associated_isSymm ℝ Q _ (Q.associatedInv ℓ),
    QuadraticMap.associated_associatedInv h] at hw
  rw [← tilted_eq_gaussianOfForm μ, integral_exp_tilted,
    div_eq_iff (hQ.integral_exp_neg_half_pos μ).ne'] at hw
  rw [QuadraticMap.invBilinDual_apply_self h, one_div_mul_eq_div]
  exact hw

/-- `e^{-Q/2 + ℓ}` is integrable for a positive definite form `Q` and a linear functional `ℓ`. -/
theorem _root_.QuadraticMap.PosDef.integrable_exp_neg_half_add (hQ : Q.PosDef)
    (ℓ : StrongDual ℝ E) : Integrable (fun x ↦ Real.exp (-Q x / 2 + ℓ x)) μ := by
  refine .of_integral_ne_zero ?_
  rw [hQ.integral_exp_neg_half_add μ ℓ]
  exact (mul_pos (Real.exp_pos _) (hQ.integral_exp_neg_half_pos μ)).ne'

/-- `e^{-(Q - K)/2}` is integrable for `Q` positive definite and `K ≤ θ Q`, `θ < 1`. -/
theorem integrable_exp_neg_half_sub (hQ : Q.PosDef) (hθ : θ < 1) (hK : ∀ x, K x ≤ θ * Q x) :
    Integrable (fun x ↦ Real.exp (-(Q x - K x) / 2)) μ :=
  integrable_exp_neg_half_of_posDef (hQ.sub_of_le_mul hθ hK) μ

/-- **A perturbation of low rank of a Gaussian integral**: for `Q` positive definite and `K ≤ θ Q`,
`0 ≤ θ < 1`, of rank at most `r`, `∫ e^{-(Q - K)/2} dμ ≤ (1 - θ)^{-r/2} ∫ e^{-Q/2} dμ` for every
additive Haar measure `μ`. -/
theorem integral_exp_neg_half_sub_le (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) (hr : finrank ℝ E ≤ r + finrank ℝ K.radical) :
    ∫ x, Real.exp (-(Q x - K x) / 2) ∂μ ≤
      (1 - θ) ^ (-(r / 2 : ℝ)) * ∫ x, Real.exp (-Q x / 2) ∂μ := by
  obtain ⟨S, hS, hdet⟩ := hQ.exists_apply_le_sub_and_det_eq hθ hK
  have h1 : 0 < 1 - θ := sub_pos.2 hθ
  set d := finrank ℝ E - finrank ℝ K.radical
  have hdet0 : 0 < LinearMap.det S := hdet ▸ pow_pos (Real.sqrt_pos.2 h1) d
  have hSm : AEMeasurable S μ := S.continuous_of_finiteDimensional.aemeasurable
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet0.ne'
  have hint : Integrable (fun x ↦ Real.exp (-Q x / 2)) (μ.map S) :=
    hmap ▸ (integrable_exp_neg_half_of_posDef hQ μ).smul_measure ENNReal.ofReal_ne_top
  refine (integral_mono (integrable_exp_neg_half_sub μ hQ hθ hK) (hint.comp_aemeasurable hSm)
    fun x ↦ Real.exp_le_exp.2 (by linarith [hS x] : _ ≤ -Q (S x) / 2)).trans ?_
  change ∫ x, Real.exp (-Q (S x) / 2) ∂μ ≤ _
  rw [← integral_map (f := fun y ↦ Real.exp (-Q y / 2)) hSm hint.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x ↦ (Real.exp_pos _).le)
  rw [abs_of_pos (inv_pos.2 hdet0), hdet, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h1.le,
    ← Real.rpow_neg h1.le]
  refine Real.rpow_le_rpow_of_exponent_ge h1 (by linarith) ?_
  have : (d : ℝ) ≤ r := by exact_mod_cast (by omega : d ≤ r)
  linarith

end Haar

section GaussianOfForm

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- `e^{K/2}` is integrable for the Gaussian measure of a positive definite form `Q` if `K ≤ θ Q`,
`θ < 1`. -/
theorem integrable_exp_half_gaussianOfForm (hQ : Q.PosDef) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) : Integrable (fun x ↦ Real.exp (K x / 2)) (gaussianOfForm Q) := by
  rw [gaussianOfForm_def, integrable_tilted_iff (integrable_exp_neg_half_of_posDef hQ volume)]
  refine (integrable_exp_neg_half_sub volume hQ hθ hK).congr (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, ← Real.exp_add]
  ring_nf

/-- **The Gaussian integral of the exponential of a form of low rank** (Core, `lem:activity-term`,
step E): for `Q` positive definite and `K ≤ θ Q`, `0 ≤ θ < 1`, of rank at most `r`,
`∫ e^{K/2} dμ_Q ≤ (1 - θ)^{-r/2}`.  The Core's case is `Q = ‖·‖²` and `K = 2⟨·, 𝒦·⟩`, `𝒦` positive
semidefinite; here `K` may be indefinite. -/
theorem integral_exp_half_gaussianOfForm_le (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1)
    (hK : ∀ x, K x ≤ θ * Q x) (hr : finrank ℝ E ≤ r + finrank ℝ K.radical) :
    ∫ x, Real.exp (K x / 2) ∂gaussianOfForm Q ≤ (1 - θ) ^ (-(r / 2 : ℝ)) := by
  have e : ∀ x, (Real.exp (-Q x / 2) / ∫ y, Real.exp (-Q y / 2)) • Real.exp (K x / 2) =
      Real.exp (-(Q x - K x) / 2) / ∫ y, Real.exp (-Q y / 2) := fun x ↦ by
    rw [smul_eq_mul, div_mul_eq_mul_div, ← Real.exp_add]
    ring_nf
  simp_rw [integral_gaussianOfForm, e]
  rw [integral_div, div_le_iff₀ (hQ.integral_exp_neg_half_pos volume)]
  exact integral_exp_neg_half_sub_le volume hQ hθ₀ hθ hK hr

/-- **The Gaussian integral of the exponential of a form which reads the field through a linear map
to a space of small dimension**: `∫ e^{K(Lx)/2} dμ_Q(x) ≤ (1 - θ)^{-dim F/2}` for `L : E → F` and a
quadratic form `K` on `F` with `K ∘ L ≤ θ Q`, `0 ≤ θ < 1`. -/
theorem integral_exp_half_comp_gaussianOfForm_le {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (hQ : Q.PosDef) (hθ₀ : 0 ≤ θ) (hθ : θ < 1) {K : QuadraticForm ℝ F}
    {L : E →ₗ[ℝ] F} (hK : ∀ x, K (L x) ≤ θ * Q x) :
    ∫ x, Real.exp (K (L x) / 2) ∂gaussianOfForm Q ≤ (1 - θ) ^ (-(finrank ℝ F / 2 : ℝ)) :=
  integral_exp_half_gaussianOfForm_le (K := K.comp L) hQ hθ₀ hθ hK
    (K.finrank_le_finrank_add_finrank_radical_comp L)

end GaussianOfForm

end ProbabilityTheory
