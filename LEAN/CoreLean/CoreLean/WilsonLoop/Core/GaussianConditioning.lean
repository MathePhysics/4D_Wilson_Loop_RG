module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import CoreLean.WilsonLoop.Core.ComplexGaussian
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTilted
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Conditioning a Gaussian measure: `lem:gaussian-conditioning`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:gaussian-conditioning`) integrates the
fluctuation field first on the bonds of a domain, with the field outside held fixed, and then the
field outside, written as the image of the standard Gaussian measure under a square root of the
covariance.  For a positive definite form `Γ` on `E = E₁ × E₂` with the blocks `Γᵢⱼ`, the
covariance `C = Γ⁻¹`, `C₁ = Γ₁₁⁻¹`, a linear map `T : E' → E` of a Euclidean space with
`T Tᵀ = C` and the standard Gaussian measure `μ₀` on `E'`, for every bounded Borel `F` on `E₁`

`∫ F(A₁) dμ_C(A) = ∫ e^{-⟨w, C₁ w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁) dμ₀(X)`,
`w = Γ₁₂(TX)₂`.

## Main statements

* `ProbabilityTheory.charFunDual_gaussianOfForm`: the characteristic function of the Gaussian
  measure `μ_C` of a positive definite form `M`, `ℓ ↦ e^{-⟨ℓ, M⁻¹ℓ⟩/2}`, with the real inverse
  form `⟨ℓ, M⁻¹ℓ⟩ = QuadraticMap.invBilinDual M ℓ ℓ`; `isGaussian_gaussianOfForm`,
  `integral_id_gaussianOfForm`, `covarianceBilinDual_gaussianOfForm`: `μ_C` is a centred Gaussian
  measure in the sense of Mathlib (`ProbabilityTheory.IsGaussian`) with the covariance `M⁻¹`.
* `ProbabilityTheory.map_stdGaussian_eq_gaussianOfForm`: **if `T Tᵀ = M⁻¹`, the image of the
  standard Gaussian measure under `T` is `μ_C`**; `map_stdGaussian_eq_gaussianOfForm_iff`: and
  conversely.
* `ProbabilityTheory.complexGaussianTiltedIntegral_const`: the tilted integral
  `Ψ = e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)` (`complexGaussianTiltedIntegral`, in
  `ForMathlib/Probability/ComplexGaussianTilted.lean`) is normalised;
  `integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral`: completing the square, the integral
  over `A₁` of the proof.  With `Q = Γ₁₁` and `w = Γ₁₂A₂`, `Ψ` is the function `Ψ(A₂)` of the
  proof, the conditional expectation of `F(A₁)` given `A₂`.
* `ProbabilityTheory.complexGaussianTiltedIntegral_complexForm`: **at real data `Ψ` is the
  integral against a translate of a Gaussian measure**,
  `e^{-⟨ℓ, M⁻¹ℓ⟩/2} ∫ e^{-ℓ(A)} F(A) dν_M(A) = ∫ F(A - M⁻¹ℓ) dμ_{M⁻¹}(A)`;
  `QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`: for the blocks,
  the conditional law of `A₁` given `A₂`, centred at `-a(0, A₂)` with the shift `a` of the Schur
  complement; `norm_complexGaussianTiltedIntegral_complexForm_le`: hence `|Ψ| ≤ sup |F|`.
* `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_tilted`:
  **the conditioning identity** `∫ F(A₁) dμ_C(A) = ∫ Ψ(A₂) dμ_C(A)`.
* `ProbabilityTheory.integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian`:
  **`eq:gaussian-conditioning`**.

## Implementation notes

* **The product.**  The Core decomposes a Euclidean space orthogonally, `E = E₁ ⊕ E₂`; here `E` is
  the product `E₁ × E₂` of two finite-dimensional real normed spaces, with no inner product.  An
  orthogonal decomposition is such a product through a linear isometry, which carries `μ_C` to the
  Gaussian measure of the transported form (`ProbabilityTheory.map_gaussianOfForm`); the use in
  `thm:fluctuation-integral`, the functions on the bonds `T₁ ⊔ T₂`, is a product as it stands.
* **The forms.**  `Γ` is a positive definite quadratic form on `E₁ × E₂`, `μ_C` its Gaussian
  measure `ProbabilityTheory.gaussianOfForm Γ`.  The blocks are `Γ₁₁ = (Γ ∘ inl)^c`, the complex
  form (`QuadraticMap.complexForm`) of the restriction of `Γ` to `E₁`, and the functional
  `Γ₁₂A₂ = Γ^c(inl ·, inr A₂)`, an off-diagonal block of `Γ^c`, real-valued
  (`QuadraticMap.complexForm_bilinearComp_flip_apply`).  `⟨w, C₁ w⟩` is the inverse form
  `Γ₁₁.complexInvForm w` of the complex Gaussian `ν_{Γ₁₁}` (`lem:complex-gaussian`); at real data
  it is the real inverse form (`QuadraticMap.PosDef.complexInvForm_complexForm`).
* **The real splitting.**  The splitting of the density in the proof of the conditioning
  identity, `Γ(A₁, A₂) = Γ₁₁(A₁) + 2 Γ(inl A₁, inr A₂) + Γ(0, A₂)`, is the step before completing
  the square; completing it is `QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`
  (`ForMathlib/LinearAlgebra/QuadraticForm/SchurComplement.lean`), and the real Gaussian integral
  over `A₁` is `QuadraticForm.integral_exp_neg_half_apply_add`
  (`ForMathlib/Analysis/SpecialFunctions/Gaussian/Splitting.lean`).  Here the integral over `A₁`
  is kept in the Core's form, the complex Gaussian `ν_{Γ₁₁}` tilted by `w`, so that it extends to
  the complex forms and functionals of `thm:fluctuation-integral`; at real data it is the
  integral against the Gaussian measure of `Γ₁₁` translated by the Schur shift
  (`QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`), from which the
  bound `|Ψ| ≤ sup |F|` follows.
* **`T Tᵀ = C`** is stated as the identity of two real quadratic forms on the dual of `E`:
  `‖ℓ ∘ T‖² = ⟨ℓ, Γ⁻¹ℓ⟩` for every functional `ℓ`, with the inverse form
  `QuadraticMap.invBilinDual Γ` of `Γ` on the dual, the covariance of `μ_C`
  (`covarianceBilinDual_gaussianOfForm`); `‖ℓ ∘ T‖` is the norm of the functional `ℓ ∘ T` on the
  Euclidean space `E'`, that is, of the vector `Tᵀℓ`.  Both sides are quadratic forms on the dual,
  so that this is `T Tᵀ = C` (the polarisation identity).  The image of `μ₀` under `T` is proved
  to be `μ_C`, a step of the Core's proof, from the characteristic functions.
* **The measures.**  `E₁` and `E₂` carry additive Haar measures `volume`, whose product is the
  measure of `gaussianOfForm Γ` on `E₁ × E₂`; `ν_{Γ₁₁}` is formed with any additive Haar measure
  `μ₁` on `E₁` and does not depend on it.  `F` takes values in any complete complex normed space,
  and is a.e. strongly measurable (Lebesgue measurable), more than Borel.

## References

* Core, `lem:gaussian-conditioning`, `eq:gaussian-conditioning`, `lem:complex-gaussian`.
* Upstream's matrix versions: `CoreLean.ComplexGauss.gaussian_conditioning`
  (`CoreLean/GaussCond.lean`), the conditioning identity for a symmetric positive definite matrix
  on `ι ⊕ κ`, and `CoreLean.ComplexGauss.stdGaussian_map_eq` (`CoreLean/GaussDensity.lean`), the
  image of the standard Gaussian measure under a square root of a covariance matrix.  The bridge
  deriving them from these statements, through the coordinates of a basis
  (`ProbabilityTheory.map_gaussianOfForm_eq_multivariateGaussian`,
  `CoreLean/WilsonLoop/Core/GaussianFormBridge.lean`), is owed.
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap

noncomputable section

namespace ProbabilityTheory

/-! ### The characteristic function and the square root of the covariance -/

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- **The characteristic function of the Gaussian measure of a positive definite form** `M`:
`∫ e^{iℓ(A)} dμ_C(A) = e^{-⟨ℓ, M⁻¹ℓ⟩/2}`, `C = M⁻¹` the inverse form on the dual
(`QuadraticMap.invBilinDual`); `eq:complex-gaussian` at the imaginary functional `v = -iℓ`. -/
theorem charFunDual_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) (ℓ : StrongDual ℝ E) :
    charFunDual (gaussianOfForm M) ℓ = cexp (-(M.invBilinDual ℓ ℓ : ℂ) / 2) := by
  have hM' := hM.complexForm_mem_complexGaussianForms
  have h := complexGaussianIntegral_cexp_neg volume hM' (-I • (ofRealCLM ∘L ℓ))
  have e : ∀ x, (-I • (ofRealCLM ∘L ℓ)) x = -(ℓ x * I) := fun x ↦ by simp [mul_comm]
  have e' : M.complexForm.complexInvForm (-I • (ofRealCLM ∘L ℓ)) = -(M.invBilinDual ℓ ℓ : ℂ) := by
    rw [complexInvForm_smul, hM.complexInvForm_complexForm, neg_sq, I_sq, neg_one_mul]
  rw [complexGaussianIntegral_eq_integral_gaussianOfForm volume M.complexForm_apply_self, e'] at h
  simpa only [e, neg_neg, charFunDual_apply] using h

/-- **The Gaussian measure of a positive definite form is Gaussian** in the sense of Mathlib
(`ProbabilityTheory.IsGaussian`).  Not an instance: positive definiteness is a hypothesis. -/
theorem isGaussian_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    IsGaussian (gaussianOfForm M) :=
  have := isProbabilityMeasure_gaussianOfForm hM
  isGaussian_iff_gaussian_charFunDual.2 ⟨(0 : E), M.invBilinDual,
    hM.isPosSemidef_toBilinForm_invBilinDual, fun ℓ ↦ by
      simp [charFunDual_gaussianOfForm hM, neg_div]⟩

/-- **The Gaussian measure of a positive definite form is centred.** -/
theorem integral_id_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    ∫ x, x ∂gaussianOfForm M = 0 :=
  have := isProbabilityMeasure_gaussianOfForm hM
  (gaussian_charFunDual_congr (m := (0 : E)) hM.isPosSemidef_toBilinForm_invBilinDual fun ℓ ↦ by
    simp [charFunDual_gaussianOfForm hM, neg_div]).1.symm

/-- **The covariance of the Gaussian measure `μ_C` of a positive definite form `M` is the inverse
form** `C = M⁻¹` on the dual: `Cov(ℓ, ℓ') = ⟨ℓ, M⁻¹ℓ'⟩` (Core `def:unit-form`(iii)). -/
theorem covarianceBilinDual_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    covarianceBilinDual (gaussianOfForm M) = M.invBilinDual :=
  have := isProbabilityMeasure_gaussianOfForm hM
  (gaussian_charFunDual_congr (m := (0 : E)) hM.isPosSemidef_toBilinForm_invBilinDual fun ℓ ↦ by
    simp [charFunDual_gaussianOfForm hM, neg_div]).2.symm

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **The image of the standard Gaussian measure under a square root of the covariance**
(`lem:gaussian-conditioning`, the last step of its proof): if `T Tᵀ = M⁻¹`, stated as
`‖ℓ ∘ T‖² = ⟨ℓ, M⁻¹ℓ⟩` for every functional `ℓ` (`QuadraticMap.invBilinDual`), then the image of
the standard Gaussian measure `μ₀` of `E'` under `T` is the Gaussian measure `μ_C` of `M`. -/
theorem map_stdGaussian_eq_gaussianOfForm {M : QuadraticForm ℝ E} (hM : M.PosDef)
    {T : E' →L[ℝ] E} (hT : ∀ ℓ : StrongDual ℝ E, ‖ℓ ∘L T‖ ^ 2 = M.invBilinDual ℓ ℓ) :
    (stdGaussian E').map T = gaussianOfForm M := by
  have := isProbabilityMeasure_gaussianOfForm hM
  refine Measure.ext_of_charFunDual (funext fun ℓ ↦ ?_)
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_gaussianOfForm hM, ← hT,
    Complex.ofReal_pow]

/-- **`T Tᵀ = M⁻¹` exactly when `T` carries the standard Gaussian measure to `μ_C`**: the converse
of `map_stdGaussian_eq_gaussianOfForm`, by comparing the variances of the functionals. -/
theorem map_stdGaussian_eq_gaussianOfForm_iff {M : QuadraticForm ℝ E} (hM : M.PosDef)
    {T : E' →L[ℝ] E} :
    (stdGaussian E').map T = gaussianOfForm M ↔
      ∀ ℓ : StrongDual ℝ E, ‖ℓ ∘L T‖ ^ 2 = M.invBilinDual ℓ ℓ := by
  refine ⟨fun h ℓ ↦ ?_, map_stdGaussian_eq_gaussianOfForm hM⟩
  rw [← variance_dual_stdGaussian, ← covarianceBilinDual_gaussianOfForm hM, ← h,
    covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id,
    variance_map ℓ.continuous.aemeasurable T.continuous.aemeasurable]
  rfl

end CharFun

/-! ### The tilted Gaussian integral: normalisation and completing the square -/

section Tilted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The tilted integral is normalised**: `Ψ = c` for the constant function `F = c`
(`eq:complex-gaussian`). -/
theorem complexGaussianTiltedIntegral_const [CompleteSpace G] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (c : G) :
    complexGaussianTiltedIntegral μ Q w (fun _ ↦ c) = c := by
  have h : complexGaussianIntegral μ Q (fun x ↦ cexp (-w x) • c) =
      complexGaussianIntegral μ Q (fun x ↦ cexp (-w x)) • c := by
    rw [complexGaussianIntegral, complexGaussianIntegral]
    simp only [← smul_assoc, integral_smul_const]
  rw [complexGaussianTiltedIntegral, h, complexGaussianIntegral_cexp_neg μ hQ w, smul_smul,
    ← Complex.exp_add, neg_div, neg_add_cancel, Complex.exp_zero, one_smul]

/-- **Completing the square** (`lem:gaussian-conditioning`, the integral over `A₁`):
`∫ e^{-Q(A, A)/2 - ⟨A, w⟩} F(A) dA = (∫ e^{-Q(A, A)/2 - ⟨A, w⟩} dA) Ψ`, `Ψ` the tilted integral;
both sides are `det(Q/2π)^{-1/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)`. -/
theorem integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral
    {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (F : E → G) :
    ∫ x, cexp (-Q x x / 2 - w x) • F x ∂μ =
      (∫ x, cexp (-Q x x / 2 - w x) ∂μ) • complexGaussianTiltedIntegral μ Q w F := by
  have hr := complexGaussianRoot_ne_zero μ hQ.2
  have e : ∀ x, cexp (-Q x x / 2 - w x) = cexp (-Q x x / 2) • cexp (-w x) := fun x ↦ by
    rw [sub_eq_add_neg, Complex.exp_add, smul_eq_mul]
  simp_rw [e, smul_assoc, integral_cexp_smul_eq_inv_smul_complexGaussianIntegral μ hr,
    complexGaussianIntegral_cexp_neg μ hQ w, complexGaussianTiltedIntegral, smul_smul]
  rw [smul_eq_mul, mul_assoc, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero,
    mul_one]

end Tilted

/-! ### Real data: the conditional law -/

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **At real data the tilted integral is the integral against a translate of the Gaussian
measure**: for a positive definite form `M` and a real functional `ℓ`,
`e^{-⟨ℓ, M⁻¹ℓ⟩/2} ∫ e^{-ℓ(A)} F(A) dν_M(A) = ∫ F(A - M⁻¹ℓ) dμ_{M⁻¹}(A)`.  With `M = Γ₁₁` and
`ℓ = Γ₁₂A₂` this is the conditional law of `A₁` given `A₂`, the Gaussian measure of `Γ₁₁` centred
at `-Γ₁₁⁻¹Γ₁₂A₂` (`QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift`).
No hypothesis on `F`: when an integral does not exist, both sides vanish. -/
theorem complexGaussianTiltedIntegral_complexForm {M : QuadraticForm ℝ E} (hM : M.PosDef)
    (ℓ : StrongDual ℝ E) (F : E → G) :
    complexGaussianTiltedIntegral μ M.complexForm (ofRealCLM ∘L ℓ) F =
      ∫ x, F (x - M.associatedInv ℓ) ∂gaussianOfForm M := by
  have h := hM.nondegenerate_associated
  have e : ∀ x, cexp (-(ofRealCLM ∘L ℓ) x) • F x =
      Real.exp (QuadraticMap.associated M x (-M.associatedInv ℓ)) • F x := fun x ↦ by
    rw [map_neg, QuadraticMap.associated_isSymm ℝ M x, QuadraticMap.associated_associatedInv h,
      ← Complex.coe_smul, Complex.ofReal_exp, comp_apply, ofRealCLM_apply, Complex.ofReal_neg]
  rw [complexGaussianTiltedIntegral, complexGaussianIntegral_eq_integral_gaussianOfForm μ
    M.complexForm_apply_self, hM.complexInvForm_complexForm]
  simp_rw [e]
  rw [integral_exp_associated_smul_gaussianOfForm, QuadraticMap.map_neg,
    ← M.invBilinDual_apply_self h, ← Complex.coe_smul, smul_smul, Complex.ofReal_exp,
    ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat, neg_div, neg_add_cancel,
    Complex.exp_zero, one_smul]
  simp_rw [← sub_eq_add_neg]

/-- **The tilted integral is bounded by `sup ‖F‖` at real data** (`lem:gaussian-conditioning`,
the end of its proof): it is the integral of `F` against a probability measure
(`complexGaussianTiltedIntegral_complexForm`). -/
theorem norm_complexGaussianTiltedIntegral_complexForm_le {M : QuadraticForm ℝ E}
    (hM : M.PosDef) (ℓ : StrongDual ℝ E) {F : E → G} {B : ℝ} (hF : ∀ x, ‖F x‖ ≤ B) :
    ‖complexGaussianTiltedIntegral μ M.complexForm (ofRealCLM ∘L ℓ) F‖ ≤ B := by
  have := isProbabilityMeasure_gaussianOfForm hM
  rw [complexGaussianTiltedIntegral_complexForm μ hM]
  simpa using norm_integral_le_of_norm_le_const (μ := gaussianOfForm M)
    (Filter.Eventually.of_forall fun x ↦ hF (x - M.associatedInv ℓ))

end Real

/-! ### The blocks of a form on a product -/

section Blocks

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure]

/-- **The conditional law of `A₁` given `A₂`** (`lem:gaussian-conditioning`): for a positive
definite form `Γ` on `E₁ × E₂`, the tilted integral `Ψ(A₂)` with the blocks `Γ₁₁` and `Γ₁₂A₂` of
`Γ` is the integral against the Gaussian measure of `Γ₁₁ = Γ ∘ inl` centred at `-a(A₂)`, `a` the
shift of the Schur complement of `Γ` along `inl` (`QuadraticForm.schurShift`): completing the
square, `Γ(A₁, A₂) = Γ₁₁(A₁ + a(0, A₂)) + S(0, A₂)`
(`QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`). -/
theorem _root_.QuadraticMap.PosDef.complexGaussianTiltedIntegral_eq_integral_sub_schurShift
    {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) (F : E₁ → G) (y : E₂) :
    complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
      ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip y) F =
      ∫ x, F (x - QuadraticForm.schurShift Γ (LinearMap.inl ℝ E₁ E₂) (0, y))
        ∂gaussianOfForm (Γ.comp (LinearMap.inl ℝ E₁ E₂)) := by
  have hΓ₁ := hΓ.comp_of_injective LinearMap.inl_injective
  rw [QuadraticMap.complexForm_bilinearComp_flip_apply,
    ProbabilityTheory.complexGaussianTiltedIntegral_complexForm μ₁ hΓ₁]
  congr! 4
  refine (QuadraticMap.associatedInv_eq_iff hΓ₁.nondegenerate_associated).2 fun x ↦ ?_
  exact QuadraticForm.associated_comp_schurShift hΓ₁.nondegenerate_associated _ x

end Blocks

/-! ### `lem:gaussian-conditioning` -/

section Conditioning

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasureSpace E₂] [BorelSpace E₂] [(volume : Measure E₂).IsAddHaarMeasure]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  (μ₁ : Measure E₁) [μ₁.IsAddHaarMeasure]

/-- **The conditioning identity** (`lem:gaussian-conditioning`, the first steps of its proof): for
the Gaussian measure `μ_C` of a positive definite form `Γ` on `E₁ × E₂` and a bounded a.e. strongly
measurable `F` on `E₁`, `∫ F(A₁) dμ_C(A) = ∫ Ψ(A₂) dμ_C(A)`, where
`Ψ(A₂) = e^{-⟨w, C₁w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁)`, `w = Γ₁₂A₂`, is the tilted integral
(`complexGaussianTiltedIntegral`) with the blocks `Γ₁₁ = (Γ ∘ inl)^c` and
`Γ₁₂A₂ = Γ^c(inl ·, inr A₂)` of the complex form of `Γ`.  `ν_{Γ₁₁}` is formed with any additive
Haar measure `μ₁` on `E₁`. -/
theorem integral_comp_fst_gaussianOfForm_eq_integral_tilted
    {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) {F : E₁ → G}
    (hFm : AEStronglyMeasurable F volume) {B : ℝ} (hFB : ∀ x, ‖F x‖ ≤ B) :
    ∫ A, F A.1 ∂gaussianOfForm Γ =
      ∫ A, complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
        ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip A.2) F
          ∂gaussianOfForm Γ := by
  have hΓ₁ := hΓ.comp_of_injective LinearMap.inl_injective
  set Q₁ := (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
  set W := (Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip
  simp_rw [complexGaussianTiltedIntegral_addHaar_eq μ₁ volume]
  set Ψ := fun y ↦ complexGaussianTiltedIntegral volume Q₁ (W y) F
  have hQ₁ : Q₁ ∈ complexGaussianForms E₁ := hΓ₁.complexForm_mem_complexGaussianForms
  have hΨB : ∀ y, ‖Ψ y‖ ≤ B := fun y ↦ by
    simp only [Ψ, W, Q₁, Γ.complexForm_bilinearComp_flip_apply]
    exact norm_complexGaussianTiltedIntegral_complexForm_le volume hΓ₁ _ hFB
  have hΨm : AEStronglyMeasurable Ψ volume :=
    aestronglyMeasurable_complexGaussianTiltedIntegral volume volume Q₁ W.continuous hFm
  -- the density `e^{-Γ(A)/2}` splits as `e^{-Γ(0, A₂)/2} e^{-Γ₁₁(A₁, A₁)/2 - ⟨A₁, Γ₁₂A₂⟩}`
  have hρ : ∀ x y, ((Real.exp (-Γ (x, y) / 2) : ℝ) : ℂ) =
      cexp (-Γ (0, y) / 2) * cexp (-Q₁ x x / 2 - W y x) := fun x y ↦ by
    simp only [Q₁, W, flip_apply]
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_div, Complex.ofReal_neg,
      ← Γ.complexForm_apply_self, Γ.complexForm_apply_prod_self]
    simp only [QuadraticMap.complexForm_apply_self, QuadraticMap.comp_apply, LinearMap.inr_apply]
    congr 1
    push_cast
    ring
  have hint : Integrable (fun p : E₁ × E₂ ↦ Real.exp (-Γ p / 2)) (volume.prod volume) :=
    integrable_exp_neg_half_of_posDef hΓ _
  have hcont : Continuous fun p : E₁ × E₂ ↦ Real.exp (-Γ p / 2) :=
    Real.continuous_exp.comp
      (((QuadraticMap.continuous_of_finiteDimensional Γ).neg).div_const 2)
  have hint_smul : ∀ {f : E₁ × E₂ → G}, AEStronglyMeasurable f (volume.prod volume) →
      (∀ p, ‖f p‖ ≤ B) →
      Integrable (fun p ↦ Real.exp (-Γ p / 2) • f p) (volume.prod volume) := fun hf hfB ↦
    (hint.mul_const B).mono' (hcont.aestronglyMeasurable.smul hf)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (hfB p) (Real.exp_pos _).le)
  have hdiv : ∀ (a Z : ℝ) (g : G), (a / Z) • g = Z⁻¹ • a • g := fun a Z g ↦ by
    rw [div_eq_inv_mul, mul_smul]
  simp_rw [integral_gaussianOfForm, hdiv]
  rw [integral_smul, integral_smul, Measure.volume_eq_prod,
    integral_prod_symm _ (hint_smul hFm.comp_fst fun p ↦ hFB p.1),
    integral_prod_symm _ (hint_smul hΨm.comp_snd fun p ↦ hΨB p.2)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  -- the integral over `A₁`, by completing the square
  simp only [← Complex.coe_smul, hρ, mul_smul]
  rw [integral_smul, integral_smul, integral_smul_const,
    integral_cexp_smul_eq_smul_complexGaussianTiltedIntegral volume hQ₁]

/-- **`eq:gaussian-conditioning`** (`lem:gaussian-conditioning`): for the Gaussian measure `μ_C`
of a positive definite form `Γ` on `E₁ × E₂`, `C = Γ⁻¹`, a linear map `T : E' → E₁ × E₂` of a
Euclidean space with `T Tᵀ = C` (stated as `‖ℓ ∘ T‖² = ⟨ℓ, Γ⁻¹ℓ⟩` for every functional `ℓ`, with
the inverse form `QuadraticMap.invBilinDual`), the standard Gaussian measure `μ₀` of `E'`, and a
bounded a.e. strongly measurable `F` on `E₁`,
`∫ F(A₁) dμ_C(A) = ∫ e^{-⟨w, C₁w⟩/2} ∫ e^{-⟨A₁, w⟩} F(A₁) dν_{Γ₁₁}(A₁) dμ₀(X)`, `w = Γ₁₂(TX)₂`.
The blocks are `Γ₁₁ = (Γ ∘ inl)^c` and `Γ₁₂A₂ = Γ^c(inl ·, inr A₂)`; `ν_{Γ₁₁}` is formed with any
additive Haar measure `μ₁` on `E₁`. -/
theorem integral_comp_fst_gaussianOfForm_eq_integral_stdGaussian {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
    [BorelSpace E'] {Γ : QuadraticForm ℝ (E₁ × E₂)} (hΓ : Γ.PosDef) {T : E' →L[ℝ] E₁ × E₂}
    (hT : ∀ ℓ : StrongDual ℝ (E₁ × E₂), ‖ℓ ∘L T‖ ^ 2 = Γ.invBilinDual ℓ ℓ)
    {F : E₁ → G} (hFm : AEStronglyMeasurable F volume) {B : ℝ} (hFB : ∀ x, ‖F x‖ ≤ B) :
    ∫ A, F A.1 ∂gaussianOfForm Γ =
      ∫ X, complexGaussianTiltedIntegral μ₁ (Γ.comp (LinearMap.inl ℝ E₁ E₂)).complexForm
        ((Γ.complexForm.bilinearComp (inl ℝ E₁ E₂) (inr ℝ E₁ E₂)).flip (T X).2) F
          ∂stdGaussian E' := by
  have : (volume : Measure (E₁ × E₂)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_comp_fst_gaussianOfForm_eq_integral_tilted volume hΓ hFm hFB,
    ← map_stdGaussian_eq_gaussianOfForm hΓ hT, integral_map T.continuous.aemeasurable]
  · simp_rw [complexGaussianTiltedIntegral_addHaar_eq μ₁ volume]
  · rw [map_stdGaussian_eq_gaussianOfForm hΓ hT]
    exact ((aestronglyMeasurable_complexGaussianTiltedIntegral volume volume _
      (ContinuousLinearMap.continuous _) hFm).comp_snd (μ := volume)).mono_ac
        (tilted_absolutelyContinuous _ _)

end Conditioning

end ProbabilityTheory
