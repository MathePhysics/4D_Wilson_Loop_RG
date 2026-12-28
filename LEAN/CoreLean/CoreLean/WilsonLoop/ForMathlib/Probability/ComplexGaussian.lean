module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianForm

/-!
# Gaussian integrals with a complex form

On a finite-dimensional real vector space `E` with a Lebesgue (additive Haar) measure, a
complex-valued symmetric bilinear form `Q` whose real part is positive definite defines the
normalised Gaussian integral

`∫ f dν_Q = det(Q/2π)^{1/2} ∫ e^{-Q(A, A)/2} f(A) dA`,  `det(Q/2π)^{1/2} = (∫ e^{-Q(A, A)/2} dA)⁻¹`,

the complex Gaussian "measure" `ν_Q` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:complex-gaussian`).  For a real positive definite `Q` it is the Gaussian probability measure
`ProbabilityTheory.gaussianOfForm` of the covariance `Q⁻¹`.

## Main definitions

* `ContinuousLinearMap.IsSymmForm Q`, `ContinuousLinearMap.IsRePosDef Q`: a form
  `Q : E →L[ℝ] E →L[ℝ] ℂ` is symmetric; its real part is positive definite.
* `ContinuousLinearMap.reForm Q`: the real part `Re Q`, the real quadratic form `x ↦ Re Q(x, x)`;
  `Q` has positive definite real part iff `Re Q` is positive definite (`posDef_reForm_iff`), and
  `Re M^c = M` (`QuadraticMap.reForm_complexForm`).
* `ProbabilityTheory.complexGaussianForms E`: the set `𝒬` of the symmetric forms whose real part
  is positive definite.
* `ContinuousLinearMap.complexDualMap Q`: the map `w ↦ Q^c(·, w)` from `E^c = E × E` (the pair
  `(w₁, w₂)` standing for `w₁ + i w₂`) to the complex functionals `E →L[ℝ] ℂ`.
* `ContinuousLinearMap.complexInvForm Q v`: the inverse form `⟨v, Q⁻¹ v⟩ = v^c(w)` with
  `Q^c(·, w) = v`, `v^c` the complex-linear extension of `v`.
* `ProbabilityTheory.complexGaussianRoot μ Q`: the root `det(Q/2π)^{1/2}`, defined as the inverse
  of `∫ e^{-Q(A, A)/2} dμ(A)`.
* `ProbabilityTheory.complexGaussianIntegral μ Q f`: the integral `∫ f dν_Q`.
* `ProbabilityTheory.ComplexGaussianIntegrable μ Q f`: `f` is integrable against `ν_Q`, that is,
  `e^{-Q(A, A)/2} f(A)` is integrable for `μ`.
* `QuadraticMap.complexForm M`: the complex form `M^c` of a real quadratic form `M`, its polar
  form `QuadraticMap.associatedCLM M` with values in `ℂ`.
* `ContinuousLinearMap.symmPart`: the symmetric part `½(Q + Qᵀ)` of a form, with
  `isSymmForm_symmPart` and `symmPart_apply_self`.

## Main statements

* `ContinuousLinearMap.injective_complexDualMap`, `isInvertible_complexDualMap`: **every
  `Q ∈ 𝒬` is invertible** (`lem:complex-gaussian`(i), the first step of its proof).
* `ContinuousLinearMap.complexInvForm_eq`, `complexInvForm_eq_of_isInvertible`:
  `⟨v, Q⁻¹ v⟩ = v^c(w)` for any `w` with `Q^c(·, w) = v`; `complexInvForm_smul`: it is
  quadratic, `⟨cv, Q⁻¹ cv⟩ = c² ⟨v, Q⁻¹ v⟩`, for every `Q`;
  `complexInvForm_of_not_isInvertible`: it is the junk value `0` when `Q` is not invertible;
  `complexInvForm_ofReal_eq`: at a real functional `ℓ` with `Q(·, w) = ℓ`, it is `ℓ(w)`;
  `complexInvForm_add_flip_of_isInvertible`: at a functional shifted by `Q(·, a)`, `a` real,
  `⟨w + Qa, Q⁻¹(w + Qa)⟩ = ⟨w, Q⁻¹w⟩ + 2⟨a, w⟩ + ⟨a, Qa⟩`;
  `complexInvForm_complexDualMap_of_isInvertible`: `⟨Q^c w, Q⁻¹ Q^c w⟩ = Q^c(w, w)`.  These hold
  for the forms whose dual map is invertible (`…_of_isInvertible`, with symmetry where it is used),
  which include `𝒬` in finite dimension;
  `QuadraticMap.PosDef.complexInvForm_complexForm`: for the complex form of a positive definite
  `M`, it is the real inverse form `⟨ℓ, M⁻¹ℓ⟩` (`QuadraticMap.invBilinDual`).
* `ContinuousLinearMap.IsSymmForm.bilinearComp`, `IsRePosDef.bilinearComp_of_injective`,
  `ProbabilityTheory.bilinearComp_mem_complexGaussianForms`: **the restriction of a form of `𝒬` to a
  subspace** belongs to `𝒬`; `QuadraticMap.PosDef.complexForm_mem_complexGaussianForms`: **the
  complex form of a positive definite real form** belongs to `𝒬`.
* `ProbabilityTheory.convex_complexGaussianForms`: `𝒬` is convex.
* `ProbabilityTheory.ComplexGaussianIntegrable.add`, `…neg`, `…sub`, `…const_smul`, `…congr`,
  `complexGaussianIntegrable_finsetSum`: the integrable functions form a subspace;
  `complexGaussianIntegral_add`, `…_sub`, `…_finsetSum`, `…_neg`: `ν_Q` is linear on it;
  `complexGaussianIntegrable_cexp_smul_iff`: the tilted integrand `e^{-⟨·, w⟩} Φ` in the form
  `e^{-Q(A, A)/2 - ⟨A, w⟩} Φ(A)` of `lem:complex-gaussian`(ii).
* `ProbabilityTheory.complexGaussianIntegral_addHaar_eq`: **`ν_Q` does not depend on the additive
  Haar measure `μ`**, nor does integrability against it (`complexGaussianIntegrable_addHaar_iff`,
  and `complexGaussianIntegrable_smul_measure_iff` for a multiple of `μ`);
  `complexGaussianRoot_smul_measure`: the root scales inversely to `μ`.
* `ProbabilityTheory.complexGaussianIntegral_eq_integral_gaussianOfForm`: **at a real form `Q`,
  `ν_Q` is the Gaussian measure `gaussianOfForm`**; `complexGaussianRoot_of_real`,
  `complexGaussianRoot_pos_of_real`: the root is then the positive real number
  `(∫ e^{-Q(A, A)/2} dμ(A))⁻¹`.  A real form is written `Q(A, A) = M(A)` with a real quadratic
  form `M`, for instance `Q = M^c`.

## Implementation notes

* **The complexification.**  `E^c` is not formed.  A `ℂ`-linear map `Q` of `E^c` which is
  symmetric for the bilinear extension of the inner product is determined by the `ℂ`-valued
  `ℝ`-bilinear form `(A, A') ↦ ⟨A, Q A'⟩` on `E`, and a vector `v ∈ E^c` by the `ℂ`-valued
  `ℝ`-linear functional `A ↦ ⟨A, v⟩`; these are the objects used here.  They need no inner product
  and no model of `E^c`, so that the forms with parameters of the Core
  (`def:fluctuation-activities`(iii)) on the functions of a set of bonds with values in `𝔤`, whose
  Euclidean structure is a separate pairing, are forms in this sense.  The spaces
  `E →L[ℝ] E →L[ℝ] ℂ` and `E →L[ℝ] ℂ` are complex normed spaces, so that holomorphy in `(Q, v)`
  (`lem:complex-gaussian`(iii)) makes sense.  Where an element `w = w₁ + i w₂` of `E^c` is needed,
  it is the pair `(w₁, w₂) : E × E`.
* **The measure.**  The Lebesgue measure `dA` is an explicit argument `μ`, so that `ν_Q` is
  defined on spaces without a `MeasureSpace` instance, such as the subspaces of an orthogonal
  decomposition (`lem:gaussian-conditioning`).  For an additive Haar measure `ν_Q` does not depend
  on `μ` (`complexGaussianIntegral_addHaar_eq`).
* **The root.**  The Core defines `det(Q/2π)^{1/2}` as the continuous root on `𝒬` which is positive
  at the real `Q`, and shows that `ν_Q(E) = 1`; here, as upstream (`CoreLean.ComplexGauss.root`),
  the root is defined as `(∫ e^{-Q(A, A)/2} dμ(A))⁻¹`, so that `ν_Q` does not depend on the
  normalisation of `μ`.  That it is `det(Q/2π)^{1/2}` for the Lebesgue measure of a Euclidean
  structure, holomorphic and positive at the real `Q`, is proved in
  `CoreLean/WilsonLoop/Core/ComplexGaussian.lean`.
* **Junk values.**  `Q.complexInvForm v` is `0` when `Q.complexDualMap` is not invertible, and
  `complexGaussianRoot μ Q` is `0` when `e^{-Q(A, A)/2}` is not integrable.

## References

* Core, `lem:complex-gaussian`, `def:fluctuation-activities`.
-/

@[expose] public section

open MeasureTheory Complex

noncomputable section

/-! ### The forms and their inverses -/

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A form `Q : E →L[ℝ] E →L[ℝ] F` is **symmetric**: `Q(x, y) = Q(y, x)`. -/
def IsSymmForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E →L[ℝ] E →L[ℝ] F) :
    Prop :=
  ∀ x y, Q x y = Q y x

section SymmPart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : E →L[ℝ] E →L[ℝ] F)

/-- **The symmetric part** `½(Q + Qᵀ)` of a form `Q : E →L[ℝ] E →L[ℝ] F`,
`Q^s(x, y) = ½(Q(x, y) + Q(y, x))`; only it enters `Q(x, x)`. -/
def symmPart : E →L[ℝ] E →L[ℝ] F :=
  (2⁻¹ : ℝ) • (Q + Q.flip)

theorem symmPart_apply (x y : E) : Q.symmPart x y = (2⁻¹ : ℝ) • (Q x y + Q y x) :=
  rfl

/-- The symmetric part is symmetric. -/
theorem isSymmForm_symmPart : Q.symmPart.IsSymmForm := fun x y ↦ by
  rw [symmPart_apply, symmPart_apply, add_comm]

/-- On the diagonal the symmetric part is the form. -/
@[simp]
theorem symmPart_apply_self (x : E) : Q.symmPart x x = Q x x := by
  rw [symmPart_apply, ← two_smul ℝ (Q x x), smul_smul]
  norm_num

/-- A symmetric form is its own symmetric part. -/
theorem IsSymmForm.symmPart_eq {Q : E →L[ℝ] E →L[ℝ] F} (hQ : Q.IsSymmForm) : Q.symmPart = Q := by
  ext x y
  rw [symmPart_apply, hQ y x, ← two_smul ℝ (Q x y), smul_smul]
  norm_num

end SymmPart

/-- A complex form `Q : E →L[ℝ] E →L[ℝ] ℂ` has **positive definite real part**:
`0 < Re Q(x, x)` for `x ≠ 0`. -/
def IsRePosDef (Q : E →L[ℝ] E →L[ℝ] ℂ) : Prop :=
  ∀ x ≠ 0, 0 < (Q x x).re

/-- A form with positive definite real part has `0 ≤ Re Q(x, x)` for all `x`. -/
theorem IsRePosDef.re_nonneg {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsRePosDef) (x : E) :
    0 ≤ (Q x x).re := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (hQ x hx).le

/-- **The real part `Re Q`** of a complex form `Q`, the real quadratic form `x ↦ Re Q(x, x)`. -/
def reForm (Q : E →L[ℝ] E →L[ℝ] ℂ) : QuadraticForm ℝ E :=
  LinearMap.BilinMap.toQuadraticMap (compL ℝ E ℂ ℝ reCLM ∘L Q).toBilinForm

@[simp]
theorem reForm_apply (Q : E →L[ℝ] E →L[ℝ] ℂ) (x : E) : Q.reForm x = (Q x x).re :=
  rfl

/-- `Re Q` is positive definite iff `Q` has positive definite real part. -/
theorem posDef_reForm_iff {Q : E →L[ℝ] E →L[ℝ] ℂ} : Q.reForm.PosDef ↔ Q.IsRePosDef :=
  Iff.rfl

alias ⟨_, IsRePosDef.posDef_reForm⟩ := posDef_reForm_iff

/-- The polar form of `Re Q` is `Re Q(x, y)`, for a symmetric form `Q`. -/
theorem IsSymmForm.associated_reForm {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsSymmForm) (x y : E) :
    QuadraticMap.associated Q.reForm x y = (Q x y).re := by
  rw [reForm, QuadraticMap.associated_left_inverse _ fun x y ↦ by simp [hQ x y]]
  rfl

/-- **The real part of a restriction**: `Re(Q ∘ f) = (Re Q) ∘ f`. -/
@[simp]
theorem reForm_bilinearComp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E' →L[ℝ] E) :
    (Q.bilinearComp f f).reForm = Q.reForm.comp (f : E' →ₗ[ℝ] E) := by
  ext x
  simp

/-- The symmetric forms are convex (a subspace). -/
theorem convex_setOf_isSymmForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Convex ℝ {Q : E →L[ℝ] E →L[ℝ] F | Q.IsSymmForm} :=
  fun Q hQ Q' hQ' _ _ _ _ _ ↦ fun x y ↦ by simp [hQ x y, hQ' x y]

/-- **The restriction of a symmetric form** along a linear map `f`, `(x, y) ↦ Q(f x, f y)`, is
symmetric. -/
theorem IsSymmForm.bilinearComp {F E' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Q : E →L[ℝ] E →L[ℝ] F} (hQ : Q.IsSymmForm)
    (f : E' →L[ℝ] E) : (Q.bilinearComp f f).IsSymmForm :=
  fun x y ↦ hQ (f x) (f y)

/-- **The restriction of a form with positive definite real part** along an injective linear map
`f`, for instance to a subspace, has positive definite real part. -/
theorem IsRePosDef.bilinearComp_of_injective {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsRePosDef) {f : E' →L[ℝ] E}
    (hf : Function.Injective f) : (Q.bilinearComp f f).IsRePosDef :=
  fun x hx ↦ hQ (f x) ((map_ne_zero_iff f hf).2 hx)

/-- The forms with positive definite real part are convex. -/
theorem convex_setOf_isRePosDef : Convex ℝ {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsRePosDef} := by
  intro Q hQ Q' hQ' a b ha hb hab x hx
  have h := hQ x hx
  have h' := hQ' x hx
  simp only [add_apply, smul_apply, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  rcases ha.lt_or_eq with ha | rfl
  · positivity
  · rw [zero_add] at hab
    subst hab
    simpa using h'

/-- **The map `w ↦ Q^c(·, w)`** from `E^c = E × E`, `(w₁, w₂)` standing for `w₁ + i w₂`, to the
complex functionals on `E`: `x ↦ Q(x, w₁) + i Q(x, w₂)`. -/
def complexDualMap (Q : E →L[ℝ] E →L[ℝ] ℂ) : E × E →L[ℝ] E →L[ℝ] ℂ :=
  Q.flip ∘L fst ℝ E E + I • Q.flip ∘L snd ℝ E E

/-- The values of `complexDualMap`. -/
@[simp]
theorem complexDualMap_apply (Q : E →L[ℝ] E →L[ℝ] ℂ) (w : E × E) (x : E) :
    Q.complexDualMap w x = Q x w.1 + I * Q x w.2 := by
  simp [complexDualMap]

/-- **A symmetric form with positive definite real part is injective** on `E^c`
(`lem:complex-gaussian`(i)): if `Q^c(·, w) = 0` for `w = w₁ + i w₂`, then
`Q(w₁, w₁) + Q(w₂, w₂) = Q^c(w̄, w) = 0`, whose real part is positive unless `w = 0`. -/
theorem injective_complexDualMap {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hp : Q.IsRePosDef) : Function.Injective Q.complexDualMap := by
  rw [← coe_coe, injective_iff_map_eq_zero]
  rintro ⟨w₁, w₂⟩ hw
  have h₁ := congrArg (fun f : E →L[ℝ] ℂ ↦ f w₁) hw
  have h₂ := congrArg (fun f : E →L[ℝ] ℂ ↦ f w₂) hw
  simp only [coe_coe, complexDualMap_apply, zero_apply] at h₁ h₂
  have hsum : Q w₁ w₁ + Q w₂ w₂ = 0 := by
    linear_combination h₁ - I * h₂ - I * hs w₁ w₂ + I_sq * Q w₂ w₂
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.zero_re] at hre
  have e₁ : w₁ = 0 := by
    by_contra h
    linarith [hp w₁ h, hp.re_nonneg w₂]
  have e₂ : w₂ = 0 := by
    by_contra h
    linarith [hp w₂ h, hp.re_nonneg w₁]
  simp [e₁, e₂]

/-- **A symmetric form with positive definite real part is invertible**, as a map
`E^c → (E^c)^*` (`lem:complex-gaussian`(i)): it is injective, between spaces of the same real
dimension `2 dim E`. -/
theorem isInvertible_complexDualMap [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) : Q.complexDualMap.IsInvertible := by
  have hdim : Module.finrank ℝ (E × E) = Module.finrank ℝ (E →L[ℝ] ℂ) := by
    rw [Module.finrank_prod, ← LinearMap.toContinuousLinearMap.finrank_eq,
      Module.finrank_linearMap ℝ ℝ E ℂ, Complex.finrank_real_complex]
    ring
  have hbij : Function.Bijective (Q.complexDualMap : E × E →ₗ[ℝ] E →L[ℝ] ℂ) :=
    ⟨injective_complexDualMap hs hp,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        (injective_complexDualMap hs hp)⟩
  exact ⟨(LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv, rfl⟩

/-- **The inverse form** `⟨v, Q⁻¹ v⟩` of the Core (`eq:complex-gaussian`), for a complex functional
`v = ⟨·, v⟩` on `E`: `v^c(w) = v(w₁) + i v(w₂)` for the `w = w₁ + i w₂` with `Q^c(·, w) = v`
(`complexInvForm_eq`).  It is `0` when `Q` is not invertible. -/
def complexInvForm (Q : E →L[ℝ] E →L[ℝ] ℂ) (v : E →L[ℝ] ℂ) : ℂ :=
  v (Q.complexDualMap.inverse v).1 + I * v (Q.complexDualMap.inverse v).2

/-- `⟨v, Q⁻¹ v⟩ = v^c(w)` for any `w = w₁ + i w₂` with `Q^c(·, w) = v`, for any form `Q` whose
dual map is invertible (the Core's `lem:complex-gaussian`(i), used in
`lem:fluctuation-identity`(iii)). -/
theorem complexInvForm_eq_of_isInvertible {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q.complexDualMap.IsInvertible) {v : E →L[ℝ] ℂ} {w : E × E}
    (hw : Q.complexDualMap w = v) : Q.complexInvForm v = v w.1 + I * v w.2 := by
  rw [complexInvForm, (hQ.inverse_apply_eq).2 hw.symm]

/-- `⟨v, Q⁻¹ v⟩ = v^c(w)` for any `w = w₁ + i w₂` with `Q^c(·, w) = v`. -/
theorem complexInvForm_eq [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hp : Q.IsRePosDef) {v : E →L[ℝ] ℂ} {w : E × E} (hw : Q.complexDualMap w = v) :
    Q.complexInvForm v = v w.1 + I * v w.2 :=
  complexInvForm_eq_of_isInvertible (isInvertible_complexDualMap hs hp) hw

/-- The inverse form takes the junk value `0` when the dual map of `Q` is not invertible. -/
@[simp]
theorem complexInvForm_of_not_isInvertible {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : ¬Q.complexDualMap.IsInvertible) (v : E →L[ℝ] ℂ) : Q.complexInvForm v = 0 := by
  simp [complexInvForm, hQ]

/-- `⟨Q^c w, Q⁻¹ Q^c w⟩ = Q^c(w, w) = Q(w₁, w₁) - Q(w₂, w₂) + 2i Q(w₁, w₂)`, for a symmetric form
whose dual map is invertible. -/
theorem complexInvForm_complexDualMap_of_isInvertible {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hs : Q.IsSymmForm) (hQ : Q.complexDualMap.IsInvertible) (w : E × E) :
    Q.complexInvForm (Q.complexDualMap w) = Q w.1 w.1 - Q w.2 w.2 + 2 * I * Q w.1 w.2 := by
  rw [complexInvForm_eq_of_isInvertible hQ rfl, complexDualMap_apply, complexDualMap_apply,
    hs w.2 w.1]
  linear_combination (Q w.2 w.2) * I_sq

/-- **The inverse form at a functional shifted by `Q(·, a)`**, `a ∈ E` real, for a symmetric form
whose dual map is invertible: `⟨w + Qa, Q⁻¹(w + Qa)⟩ = ⟨w, Q⁻¹w⟩ + 2⟨a, w⟩ + ⟨a, Qa⟩`.  If
`Q^c(·, u) = w`, then `Q^c(·, u + a) = w + Qa`, and `⟨a, w⟩ = Q^c(a, u)` by the symmetry of `Q`
(the step of the proof of the Core's `lem:data-mean`(ii)). -/
theorem complexInvForm_add_flip_of_isInvertible {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    (hQ : Q.complexDualMap.IsInvertible) (w : E →L[ℝ] ℂ) (a : E) :
    Q.complexInvForm (w + Q.flip a) = Q.complexInvForm w + 2 * w a + Q a a := by
  set u := Q.complexDualMap.inverse w
  have hu : Q.complexDualMap u = w := hQ.self_apply_inverse w
  have hua : Q.complexDualMap (u + (a, 0)) = w + Q.flip a := by
    ext x
    simp [← hu]
  have hwa : w a = Q a u.1 + I * Q a u.2 := by rw [← hu, complexDualMap_apply]
  rw [complexInvForm_eq_of_isInvertible hQ hua, complexInvForm_eq_of_isInvertible hQ hu]
  simp only [add_apply, flip_apply, Prod.fst_add, Prod.snd_add, map_add, add_zero]
  linear_combination -hwa + hs u.1 a + I * hs u.2 a

/-- The inverse form vanishes at `v = 0`. -/
@[simp]
theorem complexInvForm_zero (Q : E →L[ℝ] E →L[ℝ] ℂ) : Q.complexInvForm 0 = 0 := by
  simp [complexInvForm]

/-- **The inverse form is quadratic**: `⟨c v, Q⁻¹ (c v)⟩ = c² ⟨v, Q⁻¹ v⟩` for `c ∈ ℂ`, for every
form `Q` (both sides are `0` when `Q` is not invertible).  If `Q^c(·, w) = v`, `w = w₁ + i w₂`,
then `Q^c(·, c w) = c v`, `c w = (a w₁ - b w₂) + i (a w₂ + b w₁)` for `c = a + i b`. -/
theorem complexInvForm_smul (Q : E →L[ℝ] E →L[ℝ] ℂ) (c : ℂ) (v : E →L[ℝ] ℂ) :
    Q.complexInvForm (c • v) = c ^ 2 * Q.complexInvForm v := by
  by_cases hQ : Q.complexDualMap.IsInvertible
  swap
  · simp [hQ]
  set w := Q.complexDualMap.inverse v
  have hw : Q.complexDualMap w = v := hQ.self_apply_inverse v
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  have hcw : Q.complexDualMap (c.re • w.1 - c.im • w.2, c.re • w.2 + c.im • w.1) = c • v := by
    ext x
    have := congrArg (fun f : E →L[ℝ] ℂ ↦ f x) hw
    simp only [complexDualMap_apply] at this
    simp only [complexDualMap_apply, map_sub, map_add, map_smul, smul_apply, ← this,
      Complex.real_smul, smul_eq_mul]
    linear_combination (-(c.im : ℂ) * Q x w.2) * I_sq - (Q x w.1 + I * Q x w.2) * hc
  rw [complexInvForm_eq_of_isInvertible hQ hcw, complexInvForm_eq_of_isInvertible hQ hw]
  simp only [smul_apply, map_sub, map_add, map_smul, Complex.real_smul, smul_eq_mul]
  linear_combination (-c * c.im * v w.2) * I_sq - c * (v w.1 + I * v w.2) * hc

/-- **The inverse form of a real form at a real functional**: if `Q(x, w) = ℓ(x)` for all `x`,
with real values `ℓ`, and the dual map of `Q` is invertible, then `⟨ℓ, Q⁻¹ ℓ⟩ = ℓ(w)`. -/
theorem complexInvForm_ofReal_eq_of_isInvertible {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q.complexDualMap.IsInvertible) {ℓ : E →L[ℝ] ℝ} {w : E} (hw : ∀ x, Q x w = ℓ x) :
    Q.complexInvForm (ofRealCLM ∘L ℓ) = ℓ w :=
  (complexInvForm_eq_of_isInvertible hQ (w := (w, 0)) (ext fun x ↦ by simp [hw])).trans
    (by simp)

/-- **The inverse form of a real form at a real functional**: if `Q(x, w) = ℓ(x)` for all `x`,
with real values `ℓ`, and `Q ∈ 𝒬`, then `⟨ℓ, Q⁻¹ ℓ⟩ = ℓ(w)`. -/
theorem complexInvForm_ofReal_eq [FiniteDimensional ℝ E] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hs : Q.IsSymmForm) (hp : Q.IsRePosDef) {ℓ : E →L[ℝ] ℝ} {w : E}
    (hw : ∀ x, Q x w = ℓ x) : Q.complexInvForm (ofRealCLM ∘L ℓ) = ℓ w :=
  complexInvForm_ofReal_eq_of_isInvertible (isInvertible_complexDualMap hs hp) hw

/-- The inverse form is continuous in the functional. -/
theorem continuous_complexInvForm (Q : E →L[ℝ] E →L[ℝ] ℂ) : Continuous Q.complexInvForm := by
  unfold complexInvForm
  fun_prop

end ContinuousLinearMap

/-! ### The complex form of a real quadratic form -/

namespace QuadraticMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The complex form of a real quadratic form** `M`: its polar form
`(x, y) ↦ (M(x + y) - M x - M y)/2` (`QuadraticMap.associatedCLM`), with values in `ℂ`.  For `M`
positive definite it belongs to the set `𝒬` of the Core
(`PosDef.complexForm_mem_complexGaussianForms`), and it is the form `Γ` of a real Gaussian measure
`μ_{Γ⁻¹}` (`lem:gaussian-conditioning`). -/
def complexForm (M : QuadraticForm ℝ E) : E →L[ℝ] E →L[ℝ] ℂ :=
  ContinuousLinearMap.compL ℝ E ℝ ℂ ofRealCLM ∘L M.associatedCLM

/-- The values of `complexForm`: the polar form. -/
@[simp]
theorem complexForm_apply (M : QuadraticForm ℝ E) (x y : E) :
    M.complexForm x y = (associated M x y : ℂ) :=
  rfl

/-- The functional `M^c(x, ·)` is the real functional `M(x, ·)`, with values in `ℂ`. -/
theorem complexForm_apply_eq_comp (M : QuadraticForm ℝ E) (x : E) :
    M.complexForm x = ofRealCLM ∘L M.associatedCLM x :=
  rfl

/-- On the diagonal the complex form of `M` is `M`. -/
theorem complexForm_apply_self (M : QuadraticForm ℝ E) (x : E) : M.complexForm x x = M x := by
  rw [complexForm_apply, associated_eq_self_apply]

/-- **The real part of the complex form** of `M` is `M`. -/
@[simp]
theorem reForm_complexForm (M : QuadraticForm ℝ E) : M.complexForm.reForm = M := by
  ext x
  rw [ContinuousLinearMap.reForm_apply, complexForm_apply_self, Complex.ofReal_re]

/-- The complex form of a real quadratic form is symmetric. -/
theorem isSymmForm_complexForm (M : QuadraticForm ℝ E) : M.complexForm.IsSymmForm := fun x y ↦ by
  simp [associated_isSymm ℝ M x y]

/-- The complex form of a positive definite form has positive definite real part. -/
theorem PosDef.isRePosDef_complexForm {M : QuadraticForm ℝ E} (hM : M.PosDef) :
    M.complexForm.IsRePosDef := fun x hx ↦ by
  simpa only [complexForm_apply_self, Complex.ofReal_re] using hM x hx

/-- **The inverse form of the complex form at a real functional** is the real inverse form:
`⟨ℓ, (M^c)⁻¹ℓ⟩ = ⟨ℓ, M⁻¹ℓ⟩` (`QuadraticMap.invBilinDual`), for `M` positive definite. -/
theorem PosDef.complexInvForm_complexForm {M : QuadraticForm ℝ E} (hM : M.PosDef)
    (ℓ : StrongDual ℝ E) :
    M.complexForm.complexInvForm (ofRealCLM ∘L ℓ) = M.invBilinDual ℓ ℓ := by
  rw [ContinuousLinearMap.complexInvForm_ofReal_eq M.isSymmForm_complexForm
    hM.isRePosDef_complexForm (w := M.associatedInv ℓ) fun x ↦ ?_, invBilinDual_apply]
  rw [complexForm_apply, associated_isSymm ℝ M x,
    associated_associatedInv hM.nondegenerate_associated]

/-- **The restriction of the complex form** along a linear map `f` is the complex form of the
restricted quadratic form `M ∘ f`. -/
theorem complexForm_bilinearComp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (M : QuadraticForm ℝ E) (f : E' →L[ℝ] E) :
    M.complexForm.bilinearComp f f = (M.comp (f : E' →ₗ[ℝ] E)).complexForm := by
  ext x y
  simp [associated_comp]

/-- **An off-diagonal block of the complex form** at a vector is a real functional:
`M^c(f ·, g y) = M(g y, f ·)`. -/
theorem complexForm_bilinearComp_flip_apply {E' E'' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] (M : QuadraticForm ℝ E)
    (f : E' →L[ℝ] E) (g : E'' →L[ℝ] E) (y : E'') :
    (M.complexForm.bilinearComp f g).flip y = ofRealCLM ∘L (M.associatedCLM (g y) ∘L f) := by
  ext x
  simp [associated_isSymm ℝ M (f x)]

end QuadraticMap

namespace ProbabilityTheory

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Forms

variable (E) in
/-- **The set `𝒬` of the Core** (`lem:complex-gaussian`): the symmetric complex forms
`Q : E →L[ℝ] E →L[ℝ] ℂ`, `Q(A, A') = ⟨A, Q A'⟩`, whose real part is positive definite. -/
def complexGaussianForms : Set (E →L[ℝ] E →L[ℝ] ℂ) :=
  {Q | Q.IsSymmForm} ∩ {Q | Q.IsRePosDef}

/-- Membership in `𝒬`. -/
theorem mem_complexGaussianForms {Q : E →L[ℝ] E →L[ℝ] ℂ} :
    Q ∈ complexGaussianForms E ↔ Q.IsSymmForm ∧ Q.IsRePosDef :=
  Iff.rfl

/-- **`𝒬` is convex** (`lem:complex-gaussian`(i)). -/
theorem convex_complexGaussianForms : Convex ℝ (complexGaussianForms E) :=
  convex_setOf_isSymmForm.inter convex_setOf_isRePosDef

/-- **The restriction of a form of `𝒬`** along an injective linear map, for instance to a
subspace, belongs to `𝒬`. -/
theorem bilinearComp_mem_complexGaussianForms {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E)
    {f : E' →L[ℝ] E} (hf : Function.Injective f) :
    Q.bilinearComp f f ∈ complexGaussianForms E' :=
  ⟨hQ.1.bilinearComp f, hQ.2.bilinearComp_of_injective hf⟩

/-- **A positive definite real form belongs to `𝒬`**, as its complex form. -/
theorem _root_.QuadraticMap.PosDef.complexForm_mem_complexGaussianForms [FiniteDimensional ℝ E]
    {M : QuadraticForm ℝ E} (hM : M.PosDef) : M.complexForm ∈ complexGaussianForms E :=
  ⟨M.isSymmForm_complexForm, hM.isRePosDef_complexForm⟩

/-- The integrand `e^{-Q(A, A)/2}` at a form with real values `Q(A, A) = M(A)`. -/
theorem cexp_neg_apply_self_div_two_of_real {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) (x : E) : cexp (-Q x x / 2) = (Real.exp (-M x / 2) : ℂ) := by
  rw [hQM, Complex.ofReal_exp]
  push_cast
  rfl

end Forms

/-! ### The root and the integral -/

section Integral

variable [MeasurableSpace E] (μ : Measure E) {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- **The root `det(Q/2π)^{1/2}`** of the Core (`lem:complex-gaussian`), defined as
`(∫ e^{-Q(A, A)/2} dμ(A))⁻¹` for a measure `μ` on `E`; for the Lebesgue measure of a Euclidean
structure it is the continuous root of `det(Q/2π)` on `𝒬` which is positive at the real `Q`
(`CoreLean/WilsonLoop/Core/ComplexGaussian.lean`). -/
def complexGaussianRoot (Q : E →L[ℝ] E →L[ℝ] ℂ) : ℂ :=
  (∫ x, cexp (-Q x x / 2) ∂μ)⁻¹

/-- **The integral against the complex Gaussian measure** `ν_Q` of the Core
(`lem:complex-gaussian`): `∫ f dν_Q = det(Q/2π)^{1/2} ∫ e^{-Q(A, A)/2} f(A) dμ(A)`, the same for
every additive Haar measure `μ` (`complexGaussianIntegral_addHaar_eq`). -/
def complexGaussianIntegral (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) : F :=
  complexGaussianRoot μ Q • ∫ x, cexp (-Q x x / 2) • f x ∂μ

/-- The definition of `complexGaussianIntegral`, as an equation. -/
theorem complexGaussianIntegral_def (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) :
    complexGaussianIntegral μ Q f = complexGaussianRoot μ Q • ∫ x, cexp (-Q x x / 2) • f x ∂μ :=
  rfl

/-- `ν_Q` is linear: `∫ c • f dν_Q = c • ∫ f dν_Q`. -/
theorem complexGaussianIntegral_smul (Q : E →L[ℝ] E →L[ℝ] ℂ) (c : ℂ) (f : E → F) :
    complexGaussianIntegral μ Q (fun x ↦ c • f x) = c • complexGaussianIntegral μ Q f := by
  simp_rw [complexGaussianIntegral, smul_comm _ c, integral_smul, smul_comm c]

/-- `ν_Q` is odd: `∫ -f dν_Q = -∫ f dν_Q`. -/
theorem complexGaussianIntegral_neg (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) :
    complexGaussianIntegral μ Q (fun x ↦ -f x) = -complexGaussianIntegral μ Q f := by
  simp_rw [complexGaussianIntegral, smul_neg, integral_neg, smul_neg]

/-- **`f` is integrable against the complex Gaussian `ν_Q`**: `e^{-Q(A, A)/2} f(A)` is integrable
for `μ`.  This is the condition under which `∫ f dν_Q` is additive in `f`
(`complexGaussianIntegral_add`) and Fubini's theorem applies to it
(`complexGaussianIntegral_blockDiagonal_bilin`).  For the tilted integral
`e^{-⟨w, Q⁻¹w⟩/2} ∫ e^{-⟨A, w⟩} F(A) dν_Q(A)` it is taken at `f = e^{-⟨·, w⟩} F`, the
integrability hypothesis of the Core's `lem:complex-gaussian`(ii). -/
def ComplexGaussianIntegrable (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) : Prop :=
  Integrable (fun x ↦ cexp (-Q x x / 2) • f x) μ

variable {μ}

theorem complexGaussianIntegrable_iff {Q : E →L[ℝ] E →L[ℝ] ℂ} {f : E → F} :
    ComplexGaussianIntegrable μ Q f ↔ Integrable (fun x ↦ cexp (-Q x x / 2) • f x) μ :=
  Iff.rfl

alias ⟨ComplexGaussianIntegrable.integrable, _⟩ := complexGaussianIntegrable_iff

/-- **The two encodings of the tilted integrand**: `e^{-⟨·, w⟩} Φ` is integrable against `ν_Q`
iff `e^{-Q(A, A)/2 - ⟨A, w⟩} Φ(A)` is integrable, the form of `lem:complex-gaussian`(ii). -/
theorem complexGaussianIntegrable_cexp_smul_iff {Q : E →L[ℝ] E →L[ℝ] ℂ} {w : E → ℂ}
    {f : E → F} :
    ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-w x) • f x) ↔
      Integrable (fun x ↦ cexp (-Q x x / 2 - w x) • f x) μ := by
  simp_rw [complexGaussianIntegrable_iff, smul_smul, ← Complex.exp_add, sub_eq_add_neg]

namespace ComplexGaussianIntegrable

variable {Q : E →L[ℝ] E →L[ℝ] ℂ} {f g : E → F}

theorem congr (hf : ComplexGaussianIntegrable μ Q f) (h : f =ᵐ[μ] g) :
    ComplexGaussianIntegrable μ Q g :=
  complexGaussianIntegrable_iff.2 <| hf.integrable.congr (h.mono fun x hx ↦ by simp only [hx])

theorem add (hf : ComplexGaussianIntegrable μ Q f) (hg : ComplexGaussianIntegrable μ Q g) :
    ComplexGaussianIntegrable μ Q (fun x ↦ f x + g x) := by
  simpa only [complexGaussianIntegrable_iff, smul_add] using hf.integrable.fun_add hg.integrable

theorem neg (hf : ComplexGaussianIntegrable μ Q f) :
    ComplexGaussianIntegrable μ Q (fun x ↦ -f x) := by
  simpa only [complexGaussianIntegrable_iff, smul_neg] using hf.integrable.fun_neg

theorem sub (hf : ComplexGaussianIntegrable μ Q f) (hg : ComplexGaussianIntegrable μ Q g) :
    ComplexGaussianIntegrable μ Q (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem const_smul (hf : ComplexGaussianIntegrable μ Q f) (c : ℂ) :
    ComplexGaussianIntegrable μ Q (fun x ↦ c • f x) := by
  simpa only [complexGaussianIntegrable_iff, smul_comm _ c] using hf.integrable.fun_smul c

end ComplexGaussianIntegrable

@[simp]
theorem complexGaussianIntegrable_zero (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    ComplexGaussianIntegrable μ Q (fun _ ↦ (0 : F)) := by
  simp [complexGaussianIntegrable_iff]

theorem complexGaussianIntegrable_finsetSum {α : Type*} {Q : E →L[ℝ] E →L[ℝ] ℂ} (t : Finset α)
    {f : α → E → F} (hf : ∀ i ∈ t, ComplexGaussianIntegrable μ Q (f i)) :
    ComplexGaussianIntegrable μ Q (fun x ↦ ∑ i ∈ t, f i x) := by
  simpa only [complexGaussianIntegrable_iff, Finset.smul_sum] using
    integrable_finsetSum t fun i hi ↦ (hf i hi).integrable

/-- `ν_Q` is additive on the functions integrable against it. -/
theorem complexGaussianIntegral_add {Q : E →L[ℝ] E →L[ℝ] ℂ} {f g : E → F}
    (hf : ComplexGaussianIntegrable μ Q f) (hg : ComplexGaussianIntegrable μ Q g) :
    complexGaussianIntegral μ Q (fun x ↦ f x + g x) =
      complexGaussianIntegral μ Q f + complexGaussianIntegral μ Q g := by
  simp_rw [complexGaussianIntegral, smul_add, integral_add hf.integrable hg.integrable, smul_add]

/-- `ν_Q` is subtractive on the functions integrable against it. -/
theorem complexGaussianIntegral_sub {Q : E →L[ℝ] E →L[ℝ] ℂ} {f g : E → F}
    (hf : ComplexGaussianIntegrable μ Q f) (hg : ComplexGaussianIntegrable μ Q g) :
    complexGaussianIntegral μ Q (fun x ↦ f x - g x) =
      complexGaussianIntegral μ Q f - complexGaussianIntegral μ Q g := by
  simp_rw [sub_eq_add_neg, complexGaussianIntegral_add hf hg.neg, complexGaussianIntegral_neg]

/-- `ν_Q` of a finite sum of functions integrable against it is the sum. -/
theorem complexGaussianIntegral_finsetSum {α : Type*} {Q : E →L[ℝ] E →L[ℝ] ℂ} (t : Finset α)
    {f : α → E → F} (hf : ∀ i ∈ t, ComplexGaussianIntegrable μ Q (f i)) :
    complexGaussianIntegral μ Q (fun x ↦ ∑ i ∈ t, f i x) =
      ∑ i ∈ t, complexGaussianIntegral μ Q (f i) := by
  simp_rw [complexGaussianIntegral, Finset.smul_sum,
    integral_finsetSum t fun i hi ↦ (hf i hi).integrable, Finset.smul_sum]

/-- A continuous linear map of a function integrable against `ν_Q` is integrable against `ν_Q`. -/
theorem _root_.ContinuousLinearMap.complexGaussianIntegrable_comp {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] (L : F →L[ℂ] F') {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {f : E → F} (hf : ComplexGaussianIntegrable μ Q f) :
    ComplexGaussianIntegrable μ Q fun x ↦ L (f x) := by
  simpa only [complexGaussianIntegrable_iff, map_smul] using L.integrable_comp hf.integrable

/-- **`ν_Q` commutes with continuous linear maps**: `∫ L ∘ f dν_Q = L (∫ f dν_Q)` for `f`
integrable against `ν_Q`. -/
theorem _root_.ContinuousLinearMap.complexGaussianIntegral_comp_comm [CompleteSpace F]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [CompleteSpace F']
    (L : F →L[ℂ] F') {Q : E →L[ℝ] E →L[ℝ] ℂ} {f : E → F} (hf : ComplexGaussianIntegrable μ Q f) :
    complexGaussianIntegral μ Q (fun x ↦ L (f x)) = L (complexGaussianIntegral μ Q f) := by
  rw [complexGaussianIntegral, complexGaussianIntegral, map_smul,
    ← L.integral_comp_comm hf.integrable]
  simp_rw [map_smul]

variable (μ)

/-- **The root scales inversely to the measure**: `root_{cμ}(Q) = c⁻¹ root_μ(Q)`. -/
theorem complexGaussianRoot_smul_measure (c : ENNReal) (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    complexGaussianRoot (c • μ) Q = (c.toReal : ℂ)⁻¹ * complexGaussianRoot μ Q := by
  rw [complexGaussianRoot, complexGaussianRoot, integral_smul_measure, Complex.real_smul, mul_inv]

/-- **`ν_Q` does not change when the measure is multiplied by a positive finite constant.** -/
theorem complexGaussianIntegral_smul_measure {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    (Q : E →L[ℝ] E →L[ℝ] ℂ) (f : E → F) :
    complexGaussianIntegral (c • μ) Q f = complexGaussianIntegral μ Q f := by
  have h : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast (ENNReal.toReal_pos hc hc').ne'
  rw [complexGaussianIntegral, complexGaussianRoot_smul_measure, integral_smul_measure,
    ← Complex.coe_smul, smul_smul, mul_comm, ← mul_assoc, mul_inv_cancel₀ h, one_mul,
    complexGaussianIntegral]

/-- **Integrability against `ν_Q` does not change when the measure is multiplied by a positive
finite constant.** -/
theorem complexGaussianIntegrable_smul_measure_iff {c : ENNReal} (hc : c ≠ 0) (hc' : c ≠ ⊤)
    {Q : E →L[ℝ] E →L[ℝ] ℂ} {f : E → F} :
    ComplexGaussianIntegrable (c • μ) Q f ↔ ComplexGaussianIntegrable μ Q f :=
  integrable_smul_measure hc hc'

/-- **Integrability against `ν_Q` does not depend on the additive Haar measure.** -/
theorem complexGaussianIntegrable_addHaar_iff [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {f : E → F} : ComplexGaussianIntegrable μ Q f ↔ ComplexGaussianIntegrable ν Q f := by
  have hc := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, ENNReal.smul_def,
    complexGaussianIntegrable_smul_measure_iff _ (by simpa using hc) ENNReal.coe_ne_top]

/-- **`ν_Q` does not depend on the additive Haar measure**: any two are proportional. -/
theorem complexGaussianIntegral_addHaar_eq [BorelSpace E] [FiniteDimensional ℝ E]
    (ν : Measure E) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (Q : E →L[ℝ] E →L[ℝ] ℂ)
    (f : E → F) : complexGaussianIntegral μ Q f = complexGaussianIntegral ν Q f := by
  have hc := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν).ne'
  rw [Measure.isAddLeftInvariant_eq_smul μ ν, ENNReal.smul_def,
    complexGaussianIntegral_smul_measure _ (by simpa using hc) ENNReal.coe_ne_top]

/-- **The root at a real form** `Q(A, A) = M(A)` is the real number `(∫ e^{-M/2} dμ)⁻¹`. -/
theorem complexGaussianRoot_of_real {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) :
    complexGaussianRoot μ Q = ((∫ x, Real.exp (-M x / 2) ∂μ)⁻¹ : ℝ) := by
  simp_rw [complexGaussianRoot, cexp_neg_apply_self_div_two_of_real hQM, integral_complex_ofReal,
    Complex.ofReal_inv]

/-- **At a real form `ν_Q` is the measure `μ` tilted by `-Q/2`**: if `Q(A, A) = M(A)` for a real
quadratic form `M`, then `∫ f dν_Q = ∫ f d(μ.tilted (-M/2))`.  No hypothesis on `M`: both sides
vanish when `e^{-M/2}` is not integrable. -/
theorem complexGaussianIntegral_eq_integral_tilted {Q : E →L[ℝ] E →L[ℝ] ℂ}
    {M : QuadraticForm ℝ E} (hQM : ∀ x, Q x x = M x) (f : E → F) :
    complexGaussianIntegral μ Q f = ∫ x, f x ∂μ.tilted fun x ↦ -M x / 2 := by
  simp_rw [complexGaussianIntegral, complexGaussianRoot_of_real μ hQM, integral_tilted,
    cexp_neg_apply_self_div_two_of_real hQM, Complex.coe_smul, div_eq_inv_mul, mul_smul,
    integral_smul]

/-- **The integral of the Gaussian density** in terms of `ν_Q`:
`∫ e^{-Q(A, A)/2} f(A) dμ(A) = det(Q/2π)^{-1/2} ∫ f dν_Q`, where the root does not vanish. -/
theorem integral_cexp_smul_eq_inv_smul_complexGaussianIntegral {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : complexGaussianRoot μ Q ≠ 0) (f : E → F) :
    ∫ x, cexp (-Q x x / 2) • f x ∂μ =
      (complexGaussianRoot μ Q)⁻¹ • complexGaussianIntegral μ Q f := by
  rw [complexGaussianIntegral, smul_smul, inv_mul_cancel₀ hQ, one_smul]

/-- **The root is positive at a real positive definite form** `Q(A, A) = M(A)`, for an additive
Haar measure (`lem:complex-gaussian`). -/
theorem complexGaussianRoot_pos_of_real [BorelSpace E] [FiniteDimensional ℝ E]
    [μ.IsAddHaarMeasure]
    {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E} (hM : M.PosDef) (hQM : ∀ x, Q x x = M x) :
    ∃ s : ℝ, 0 < s ∧ complexGaussianRoot μ Q = s :=
  ⟨_, inv_pos.2 (hM.integral_exp_neg_half_pos μ),
    complexGaussianRoot_of_real μ hQM⟩

end Integral

section GaussianOfForm

variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **At a real form `ν_Q` is the Gaussian measure** (`lem:complex-gaussian`, "`ν_Q` is the
Gaussian probability measure of the covariance `Q⁻¹` for real `Q`"): if `Q(A, A) = M(A)` for a
real quadratic form `M`, then `∫ f dν_Q = ∫ f dμ_M`, `μ_M = gaussianOfForm M`, for every additive
Haar measure `μ`.  No hypothesis on `M`: both sides vanish when `e^{-M/2}` is not integrable. -/
theorem complexGaussianIntegral_eq_integral_gaussianOfForm (μ : Measure E)
    [μ.IsAddHaarMeasure] {Q : E →L[ℝ] E →L[ℝ] ℂ} {M : QuadraticForm ℝ E}
    (hQM : ∀ x, Q x x = M x) (f : E → F) :
    complexGaussianIntegral μ Q f = ∫ x, f x ∂gaussianOfForm M := by
  rw [complexGaussianIntegral_eq_integral_tilted μ hQM, tilted_eq_gaussianOfForm]

end GaussianOfForm

end ProbabilityTheory
