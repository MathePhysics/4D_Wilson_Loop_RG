module

public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianProd

@[expose] public section

/-!
# The complex Gaussian integral tilted by a linear functional

For a complex form `Q` and a complex functional `w` on a real vector space `E`, the normalised
integral of `F` against the complex Gaussian `ν_Q` tilted by `e^{-⟨·, w⟩}`,

`Ψ_Q[w; F] = e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)`,

is the conditioned term of the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:conditioned-term`, and the function `Ψ(A₂)` of the proof of `lem:gaussian-conditioning`).
This file gives its general theory: linearity, independence of the Haar measure, measurability in
the functional, translation by a real source, products of block-diagonal forms and linear changes
of variables.

## Main definitions

* `ProbabilityTheory.complexGaussianTiltedIntegral μ Q w F`: `Ψ_Q[w; F]`.

## Main statements

* `ProbabilityTheory.complexGaussianTiltedIntegral_smul`, `…_add`, `…_finsetSum`: it is linear in
  `F` on the integrands integrable against the tilted density
  (`ProbabilityTheory.ComplexGaussianIntegrable` of `e^{-⟨·, w⟩} F`);
  `complexGaussianTiltedIntegral_addHaar_eq`: it does not depend on the additive Haar measure.
* `ProbabilityTheory.aestronglyMeasurable_complexGaussianTiltedIntegral`: it is measurable in the
  functional.
* `ProbabilityTheory.complexGaussianTiltedIntegral_add_flip_of_isInvertible`,
  `complexGaussianTiltedIntegral_add_flip`: **a real source `Qa` is a translation of the
  integration variable**, `Ψ_Q[w + Qa; F] = Ψ_Q[w; F(· - a)]`, for a symmetric invertible `Q`
  (for instance `Q ∈ 𝒬` in finite dimension).
* `ProbabilityTheory.complexGaussianTiltedIntegral_blockDiagonal_bilin_of_isInvertible`,
  `…_smul_of_isInvertible`, and their forms `complexGaussianTiltedIntegral_blockDiagonal_bilin`,
  `…_smul` for `Q₁, Q₂ ∈ 𝒬`: **the tilted integral of a block-diagonal form factorises**,
  `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; J(F₁, F₂)] = J(Ψ_{Q₁}[w₁; F₁], Ψ_{Q₂}[w₂; F₂])`.
* `ProbabilityTheory.complexGaussianTiltedIntegral_map_equiv`,
  `MeasureTheory.MeasurePreserving.complexGaussianTiltedIntegral_comp`: it is invariant under a
  linear change of variables.

## Implementation notes

The tilted integral is total: it takes the junk values of `ContinuousLinearMap.complexInvForm`
off the invertible forms, and of `ProbabilityTheory.complexGaussianRoot` where the density
`e^{-Q(A, A)/2}` is not integrable.  The
identities which use the Gaussian integral `eq:complex-gaussian` itself (its normalisation, and
completing the square) are proved in `CoreLean/WilsonLoop/Core/GaussianConditioning.lean`, from the
Core's `lem:complex-gaussian`.

## References

* Core, `eq:complex-gaussian`, `eq:conditioned-term`, `lem:gaussian-conditioning`,
  `lem:data-mean`(ii), `lem:fluctuation-identity`(iii).
-/

open MeasureTheory Complex ContinuousLinearMap

noncomputable section

namespace ProbabilityTheory

/-! ### The tilted Gaussian integral -/

section Tilted

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **The normalised integral against `ν_Q` tilted by `e^{-⟨·, w⟩}`**:
`e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)`.  For `Q ∈ 𝒬` it is the integral of `F` against the
probability measure `e^{-⟨A, w⟩} dν_Q(A) / ∫ e^{-⟨A', w⟩} dν_Q(A')`, by `eq:complex-gaussian`
(`complexGaussianTiltedIntegral_const` in `CoreLean/WilsonLoop/Core/GaussianConditioning.lean`);
the definition is total, with junk values off `𝒬`.  With `Q = Γ₁₁`
and `w = Γ₁₂A₂` it is the function `Ψ(A₂)` of the proof of `lem:gaussian-conditioning`. -/
def complexGaussianTiltedIntegral (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E →L[ℝ] ℂ)
    (F : E → G) : G :=
  cexp (-Q.complexInvForm w / 2) • complexGaussianIntegral μ Q (fun x ↦ cexp (-w x) • F x)

/-- The tilted integral does not depend on the additive Haar measure. -/
theorem complexGaussianTiltedIntegral_addHaar_eq [BorelSpace E] [FiniteDimensional ℝ E]
    (μ ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (w : E →L[ℝ] ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q w F = complexGaussianTiltedIntegral ν Q w F := by
  rw [complexGaussianTiltedIntegral, complexGaussianTiltedIntegral,
    complexGaussianIntegral_addHaar_eq μ ν]

/-- At `w = 0` the tilted integral is the integral against `ν_Q`. -/
@[simp]
theorem complexGaussianTiltedIntegral_zero (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q 0 F = complexGaussianIntegral μ Q F := by
  simp [complexGaussianTiltedIntegral]

/-- The tilted integral is linear in `F`: `Ψ[c • F] = c • Ψ[F]`. -/
theorem complexGaussianTiltedIntegral_smul (μ : Measure E) (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (w : E →L[ℝ] ℂ) (c : ℂ) (F : E → G) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ c • F x) =
      c • complexGaussianTiltedIntegral μ Q w F := by
  simp_rw [complexGaussianTiltedIntegral, smul_comm _ c, complexGaussianIntegral_smul,
    smul_comm c]

/-- The tilted integral is additive in `F` when the integrands are integrable. -/
theorem complexGaussianTiltedIntegral_add {μ : Measure E} {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {w : E →L[ℝ] ℂ} {F F' : E → G}
    (hF : ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-w x) • F x))
    (hF' : ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-w x) • F' x)) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ F x + F' x) =
      complexGaussianTiltedIntegral μ Q w F + complexGaussianTiltedIntegral μ Q w F' := by
  simp_rw [complexGaussianTiltedIntegral, smul_add, complexGaussianIntegral_add hF hF', smul_add]

/-- The tilted integral of a finite sum is the sum of the tilted integrals when the integrands are
integrable. -/
theorem complexGaussianTiltedIntegral_finsetSum {α : Type*} {μ : Measure E}
    {Q : E →L[ℝ] E →L[ℝ] ℂ} {w : E →L[ℝ] ℂ} (t : Finset α) {F : α → E → G}
    (hF : ∀ i ∈ t, ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-w x) • F i x)) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ ∑ i ∈ t, F i x) =
      ∑ i ∈ t, complexGaussianTiltedIntegral μ Q w (F i) := by
  simp_rw [complexGaussianTiltedIntegral, Finset.smul_sum, complexGaussianIntegral_finsetSum t hF,
    Finset.smul_sum]

/-- **The tilted integral commutes with continuous linear maps**: `Ψ[L ∘ F] = L Ψ[F]` when the
integrand is integrable. -/
theorem _root_.ContinuousLinearMap.complexGaussianTiltedIntegral_comp_comm [CompleteSpace G]
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [CompleteSpace G'] (L : G →L[ℂ] G')
    {μ : Measure E} {Q : E →L[ℝ] E →L[ℝ] ℂ} {w : E →L[ℝ] ℂ} {F : E → G}
    (hF : ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-w x) • F x)) :
    complexGaussianTiltedIntegral μ Q w (fun x ↦ L (F x)) =
      L (complexGaussianTiltedIntegral μ Q w F) := by
  rw [complexGaussianTiltedIntegral, complexGaussianTiltedIntegral, map_smul,
    ← L.complexGaussianIntegral_comp_comm hF]
  simp_rw [map_smul]

/-- **The tilted integral is measurable in the functional**: for a continuous linear family
`y ↦ W y` of functionals and an a.e. strongly measurable `F`,
`y ↦ ∫ F d(ν_Q tilted by W y)` is a.e. strongly measurable, for s-finite measures `μ` and `ν`. -/
theorem aestronglyMeasurable_complexGaussianTiltedIntegral [OpensMeasurableSpace E]
    [SecondCountableTopology E] (μ : Measure E) [SFinite μ] [CompleteSpace G] {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (Q : E →L[ℝ] E →L[ℝ] ℂ) (W : Y →L[ℝ] E →L[ℝ] ℂ) {F : E → G}
    (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (fun y ↦ complexGaussianTiltedIntegral μ Q (W y) F) ν := by
  simp only [complexGaussianTiltedIntegral, complexGaussianIntegral]
  refine .smul (Continuous.aestronglyMeasurable ?_) (.const_smul ?_ _)
  · exact Complex.continuous_exp.comp
      (((Q.continuous_complexInvForm.comp W.continuous).neg).div_const 2)
  · refine AEStronglyMeasurable.integral_prod_right'
      (f := fun p : Y × E ↦ cexp (-Q p.2 p.2 / 2) • cexp (-W p.1 p.2) • F p.2) ?_
    exact .smul (Continuous.aestronglyMeasurable (by fun_prop))
      (.smul (Continuous.aestronglyMeasurable (by fun_prop)) hF.comp_snd)

/-- **Translating the integration variable by a real vector** (`lem:data-mean`(ii), the step of its
proof): for a symmetric form `Q` whose dual map is invertible and a translation-invariant measure
`μ`, a source `Q a`, `a ∈ E` real, is the translation of the integrand by `a`,
`Ψ_Q[w + Qa; F] = Ψ_Q[w; F(· - a)]`, for every complex functional `w`.  In the exponent,
`-½⟨w + Qa, Q⁻¹(w + Qa)⟩ - ⟨A, w + Qa⟩ - ½⟨A, QA⟩` is
`-½⟨w, Q⁻¹w⟩ - ⟨A'', w⟩ - ½⟨A'', QA''⟩` at `A = A'' - a`
(`ContinuousLinearMap.complexInvForm_add_flip_of_isInvertible`). -/
theorem complexGaussianTiltedIntegral_add_flip_of_isInvertible [MeasurableAdd E] (μ : Measure E)
    [μ.IsAddRightInvariant] {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hQ : Q.complexDualMap.IsInvertible) (w : E →L[ℝ] ℂ) (a : E) (F : E → G) :
    complexGaussianTiltedIntegral μ Q (w + Q.flip a) F =
      complexGaussianTiltedIntegral μ Q w (fun x ↦ F (x - a)) := by
  have e : ∀ x, cexp (-Q (x - a) (x - a) / 2) • cexp (-(w + Q.flip a) (x - a)) • F (x - a) =
      cexp (w a + Q a a / 2) • (cexp (-Q x x / 2) • cexp (-w x) • F (x - a)) := fun x ↦ by
    simp only [smul_smul, ← Complex.exp_add]
    congr 2
    simp only [map_sub, sub_apply, add_apply, flip_apply, hs a x]
    ring
  rw [complexGaussianTiltedIntegral, complexGaussianIntegral,
    ← integral_sub_right_eq_self _ a]
  simp_rw [e]
  rw [integral_smul, complexInvForm_add_flip_of_isInvertible hs hQ,
    smul_comm (complexGaussianRoot μ Q), smul_smul, ← Complex.exp_add,
    complexGaussianTiltedIntegral, complexGaussianIntegral]
  congr 2
  ring

/-- **Translating the integration variable by a real vector** (`lem:data-mean`(ii), the step of
its proof): for `Q ∈ 𝒬` and an additive Haar measure `μ`, `Ψ_Q[w + Qa; F] = Ψ_Q[w; F(· - a)]`. -/
theorem complexGaussianTiltedIntegral_add_flip [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (w : E →L[ℝ] ℂ) (a : E) (F : E → G) :
    complexGaussianTiltedIntegral μ Q (w + Q.flip a) F =
      complexGaussianTiltedIntegral μ Q w (fun x ↦ F (x - a)) :=
  complexGaussianTiltedIntegral_add_flip_of_isInvertible μ hQ.1
    (isInvertible_complexDualMap hQ.1 hQ.2) w a F

end Tilted

/-! ### Block-diagonal forms -/

section BlockDiagonal

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [MeasurableSpace E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [MeasurableSpace E₂] (μ₁ : Measure E₁)
  (μ₂ : Measure E₂) [SFinite μ₁] [SFinite μ₂] {G₁ G₂ G : Type*} [NormedAddCommGroup G₁]
  [NormedSpace ℂ G₁] [NormedAddCommGroup G₂] [NormedSpace ℂ G₂] [NormedAddCommGroup G]
  [NormedSpace ℂ G]

/-- **The tilted integral of a block-diagonal form factorises**, for a product of a scalar and a
vector function: `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; F₁ F₂] = Ψ_{Q₁}[w₁; F₁] Ψ_{Q₂}[w₂; F₂]` for invertible
`Q₁`, `Q₂`.  No integrability hypothesis: both sides vanish when a factor is not integrable
against its tilted density. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_smul_of_isInvertible
    {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (h₁ : Q₁.complexDualMap.IsInvertible)
    (h₂ : Q₂.complexDualMap.IsInvertible) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) (F₁ : E₁ → ℂ)
    (F₂ : E₂ → G) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ F₁ x.1 • F₂ x.2) =
      complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁ • complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂ := by
  have e : (fun x : E₁ × E₂ ↦ cexp (-(w₁.coprod w₂) x) • (F₁ x.1 • F₂ x.2)) =
      fun x ↦ (cexp (-w₁ x.1) * F₁ x.1) • (cexp (-w₂ x.2) • F₂ x.2) :=
    funext fun x ↦ cexp_neg_coprod_smul_bilin (lsmul ℂ ℂ) w₁ w₂ x _ _
  rw [complexGaussianTiltedIntegral, e, complexGaussianIntegral_blockDiagonal_smul μ₁ μ₂ Q₁ Q₂
    (fun y ↦ cexp (-w₁ y) * F₁ y) (fun y ↦ cexp (-w₂ y) • F₂ y),
    complexInvForm_blockDiagonal_of_isInvertible h₁ h₂]
  simp only [complexGaussianTiltedIntegral, smul_eq_mul, smul_smul, neg_add, add_div,
    Complex.exp_add]
  congr 1
  ring

/-- **The tilted integral of a block-diagonal form factorises**, for a product of a scalar and a
vector function: `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; F₁ F₂] = Ψ_{Q₁}[w₁; F₁] Ψ_{Q₂}[w₂; F₂]` for `Q₁`, `Q₂` in
`𝒬`.  No integrability hypothesis: both sides vanish when a factor is not integrable against its
tilted density. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_smul [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ}
    (hQ₁ : Q₁ ∈ complexGaussianForms E₁) (hQ₂ : Q₂ ∈ complexGaussianForms E₂) (w₁ : E₁ →L[ℝ] ℂ)
    (w₂ : E₂ →L[ℝ] ℂ) (F₁ : E₁ → ℂ) (F₂ : E₂ → G) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ F₁ x.1 • F₂ x.2) =
      complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁ • complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂ :=
  complexGaussianTiltedIntegral_blockDiagonal_smul_of_isInvertible μ₁ μ₂
    (isInvertible_complexDualMap hQ₁.1 hQ₁.2) (isInvertible_complexDualMap hQ₂.1 hQ₂.2) w₁ w₂ F₁ F₂

variable [CompleteSpace G₁] [CompleteSpace G₂] [CompleteSpace G]

/-- **The tilted integral of a block-diagonal form factorises**: for invertible `Q₁`, `Q₂`,
functionals `w₁`, `w₂`, a continuous bilinear `J` and integrands integrable against the tilted
densities, `Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; J(F₁, F₂)] = J(Ψ_{Q₁}[w₁; F₁], Ψ_{Q₂}[w₂; F₂])`. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_bilin_of_isInvertible
    (J : G₁ →L[ℂ] G₂ →L[ℂ] G) {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ} {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ}
    (h₁ : Q₁.complexDualMap.IsInvertible) (h₂ : Q₂.complexDualMap.IsInvertible) (w₁ : E₁ →L[ℝ] ℂ)
    (w₂ : E₂ →L[ℝ] ℂ) {F₁ : E₁ → G₁} {F₂ : E₂ → G₂}
    (hF₁ : ComplexGaussianIntegrable μ₁ Q₁ (fun x ↦ cexp (-w₁ x) • F₁ x))
    (hF₂ : ComplexGaussianIntegrable μ₂ Q₂ (fun x ↦ cexp (-w₂ x) • F₂ x)) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ J (F₁ x.1) (F₂ x.2)) =
      J (complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁)
        (complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂) := by
  have e : (fun x : E₁ × E₂ ↦ cexp (-(w₁.coprod w₂) x) • J (F₁ x.1) (F₂ x.2)) =
      fun x ↦ J (cexp (-w₁ x.1) • F₁ x.1) (cexp (-w₂ x.2) • F₂ x.2) :=
    funext fun x ↦ cexp_neg_coprod_smul_bilin J w₁ w₂ x _ _
  rw [complexGaussianTiltedIntegral, e,
    complexGaussianIntegral_blockDiagonal_bilin μ₁ μ₂ J hF₁ hF₂,
    complexInvForm_blockDiagonal_of_isInvertible h₁ h₂]
  simp only [complexGaussianTiltedIntegral, map_smul, smul_apply, smul_smul, ← Complex.exp_add]
  congr 2
  ring

/-- **The tilted integral of a block-diagonal form factorises** (the proof of the Core's
`lem:fluctuation-identity`(iii): "`Q(s)` is the direct sum of the corresponding operators and
`ν_{Q(s)}` the product of their measures"): for `Q₁`, `Q₂` in `𝒬`, functionals `w₁`, `w₂`, a
continuous bilinear `J` and integrands integrable against the tilted densities,
`Ψ_{Q₁ ⊕ Q₂}[w₁ ⊕ w₂; J(F₁, F₂)] = J(Ψ_{Q₁}[w₁; F₁], Ψ_{Q₂}[w₂; F₂])`. -/
theorem complexGaussianTiltedIntegral_blockDiagonal_bilin [FiniteDimensional ℝ E₁]
    [FiniteDimensional ℝ E₂] (J : G₁ →L[ℂ] G₂ →L[ℂ] G) {Q₁ : E₁ →L[ℝ] E₁ →L[ℝ] ℂ}
    {Q₂ : E₂ →L[ℝ] E₂ →L[ℝ] ℂ} (hQ₁ : Q₁ ∈ complexGaussianForms E₁)
    (hQ₂ : Q₂ ∈ complexGaussianForms E₂) (w₁ : E₁ →L[ℝ] ℂ) (w₂ : E₂ →L[ℝ] ℂ) {F₁ : E₁ → G₁}
    {F₂ : E₂ → G₂} (hF₁ : ComplexGaussianIntegrable μ₁ Q₁ (fun x ↦ cexp (-w₁ x) • F₁ x))
    (hF₂ : ComplexGaussianIntegrable μ₂ Q₂ (fun x ↦ cexp (-w₂ x) • F₂ x)) :
    complexGaussianTiltedIntegral (μ₁.prod μ₂) (Q₁.blockDiagonal Q₂) (w₁.coprod w₂)
        (fun x ↦ J (F₁ x.1) (F₂ x.2)) =
      J (complexGaussianTiltedIntegral μ₁ Q₁ w₁ F₁)
        (complexGaussianTiltedIntegral μ₂ Q₂ w₂ F₂) :=
  complexGaussianTiltedIntegral_blockDiagonal_bilin_of_isInvertible μ₁ μ₂ J
    (isInvertible_complexDualMap hQ₁.1 hQ₁.2) (isInvertible_complexDualMap hQ₂.1 hQ₂.2) w₁ w₂
    hF₁ hF₂

end BlockDiagonal

/-! ### Linear changes of variables -/

section Equiv

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **The tilted integral under a linear change of variables**: `Ψ_Q[w; F]` for the image measure
`e_* μ` is `Ψ_{Q ∘ e}[w ∘ e; F ∘ e]` for `μ`.  No hypothesis on `Q`. -/
theorem complexGaussianTiltedIntegral_map_equiv (μ : Measure E) (e : E ≃L[ℝ] E')
    (Q : E' →L[ℝ] E' →L[ℝ] ℂ) (w : E' →L[ℝ] ℂ) (F : E' → G) :
    complexGaussianTiltedIntegral (μ.map e) Q w F =
      complexGaussianTiltedIntegral μ
        (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (w ∘L e.toContinuousLinearMap) (F ∘ e) := by
  rw [complexGaussianTiltedIntegral, complexGaussianTiltedIntegral,
    complexGaussianIntegral_map_equiv, complexInvForm_bilinearComp_equiv]
  rfl

/-- **The tilted integral along a measure-preserving linear equivalence** `e : (E, μ) → (E', ν)`:
`Ψ_{Q ∘ e}[w ∘ e; F ∘ e]` for `μ` is `Ψ_Q[w; F]` for `ν` (as `MeasurePreserving.integral_comp`). -/
theorem _root_.MeasureTheory.MeasurePreserving.complexGaussianTiltedIntegral_comp {μ : Measure E}
    {ν : Measure E'} {e : E ≃L[ℝ] E'} (he : MeasurePreserving e μ ν) (Q : E' →L[ℝ] E' →L[ℝ] ℂ)
    (w : E' →L[ℝ] ℂ) (F : E' → G) :
    complexGaussianTiltedIntegral μ
        (Q.bilinearComp e.toContinuousLinearMap e.toContinuousLinearMap)
        (w ∘L e.toContinuousLinearMap) (F ∘ e) =
      complexGaussianTiltedIntegral ν Q w F := by
  rw [← he.map_eq, complexGaussianTiltedIntegral_map_equiv]

end Equiv

end ProbabilityTheory
