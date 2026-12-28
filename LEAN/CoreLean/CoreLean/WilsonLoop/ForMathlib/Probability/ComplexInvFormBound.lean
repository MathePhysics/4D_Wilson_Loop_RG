module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormSqForm
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian

/-!
# Bounds of the inverse of a complex form

Let `Q` be a symmetric complex form on a finite-dimensional real normed space `E` whose real part
is positive definite (`ProbabilityTheory.complexGaussianForms`), and `⟨v, Q⁻¹v⟩`
(`ContinuousLinearMap.complexInvForm`) its inverse form at the complex functionals `v` on `E`, the
exponent of the complex Gaussian integral `∫ e^{-⟨A, v⟩} dν_Q(A) = e^{⟨v, Q⁻¹v⟩/2}`.  This file
compares the inverse forms of two such forms, and `Re⟨v, Q⁻¹v⟩` with `⟨Re v, R⁻¹ Re v⟩` for a real
form `R` close to `Re Q`.

In the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:activity-term`,
step E) the bound of a conditioned Gaussian integral has the exponent
`𝓔(v) = ½⟨v₁, (Re Q - α)⁻¹v₁⟩ - ½ Re⟨v, Q⁻¹v⟩`, `v = v₁ + iv₂`, which is small with `α`,
`‖Im Q‖` and `v₂`.

## Main statements

* `ContinuousLinearMap.complexInvForm_sub_complexInvForm`: **the resolvent identity**
  `⟨v, Q⁻¹v⟩ - ⟨v, Q'⁻¹v⟩ = (Q' - Q)^c(Q'⁻¹v, Q⁻¹v)`.
* `ContinuousLinearMap.sq_mul_norm_sq_add_le_of_complexDualMap_eq`: `q ‖Q⁻¹v‖ ≤ ‖v‖` if
  `Re Q ≥ q`.
* `ContinuousLinearMap.abs_re_complexInvForm_sub_le`: the comparison of the real parts of two
  inverse forms.
* `QuadraticMap.PosDef.re_complexInvForm_complexForm`: for a real form,
  `Re⟨v, M⁻¹v⟩ = ⟨v₁, M⁻¹v₁⟩ - ⟨v₂, M⁻¹v₂⟩`; `QuadraticMap.PosDef.invBilinDual_apply_self_le`:
  `⟨ℓ, M⁻¹ℓ⟩ ≤ ‖ℓ‖²/q` if `M ≥ q`.
* `ContinuousLinearMap.invBilinDual_re_sub_re_complexInvForm_le`: **the comparison of
  `Re⟨v, Q⁻¹v⟩` with a real form** `R` with `|Re Q - R| ≤ α`, `|Im Q| ≤ η`;
  `ContinuousLinearMap.half_invBilinDual_re_sub_half_re_complexInvForm_le`: for `R = Re Q - α`
  on a Euclidean space, the Core's bound of `𝓔(v)`.

## Implementation notes

* **The norm** of `E` is any norm, and the norms of `v₁ = Re v`, `v₂ = Im v` are the dual ones
  (`‖reCLM ∘L v‖`, `‖imCLM ∘L v‖`).  An element of `E^c` is a pair `w = (w₁, w₂)`, as in
  `complexInvForm`, measured by `‖w₁‖² + ‖w₂‖²`.  On a Euclidean space these are the norms of the
  Core.  Only real parts are compared: for a general norm the modulus would cost a constant.

## References

* Core, `lem:activity-term` (the proof, step E), `lem:data-mean`(iii), `lem:complex-gaussian`.
-/

@[expose] public section

open Complex ProbabilityTheory

noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Two forms -/

/-- **The resolvent identity for the inverse forms**: `⟨v, Q⁻¹v⟩ - ⟨v, Q'⁻¹v⟩ = (Q' - Q)^c(w', w)`
for `w = Q⁻¹v`, `w' = Q'⁻¹v`, that is `Q^c(·, w) = v = Q'^c(·, w')` (Core, `lem:activity-term`,
step E, where it reads `Q⁻¹ - Q₁⁻¹ = -Q⁻¹ iQ₂ Q₁⁻¹`). -/
theorem complexInvForm_sub_complexInvForm {Q Q' : E →L[ℝ] E →L[ℝ] ℂ} (hs' : Q'.IsSymmForm)
    (hQ : Q.complexDualMap.IsInvertible) (hQ' : Q'.complexDualMap.IsInvertible) {v : E →L[ℝ] ℂ}
    {w w' : E × E} (hw : Q.complexDualMap w = v) (hw' : Q'.complexDualMap w' = v) :
    Q.complexInvForm v - Q'.complexInvForm v =
      (Q' - Q).complexDualMap w w'.1 + I * (Q' - Q).complexDualMap w w'.2 := by
  rw [complexInvForm_eq_of_isInvertible hQ hw, complexInvForm_eq_of_isInvertible hQ' hw']
  have h1 : ∀ x, v x = Q' x w'.1 + I * Q' x w'.2 := fun x ↦ by rw [← hw', complexDualMap_apply]
  have h2 : ∀ x, v x = Q x w.1 + I * Q x w.2 := fun x ↦ by rw [← hw, complexDualMap_apply]
  rw [h1 w.1, h1 w.2, h2 w'.1, h2 w'.2, hs' w.1, hs' w.1, hs' w.2, hs' w.2]
  simp only [complexDualMap_apply, sub_apply]
  ring

/-- **The bound of `Q⁻¹v`**: if `Re Q(x, x) ≥ q‖x‖²` and `w = w₁ + iw₂` with `Q^c(·, w) = v`, then
`q²(‖w₁‖² + ‖w₂‖²) ≤ ‖Re v‖² + ‖Im v‖²`, by `Re Q(w₁, w₁) + Re Q(w₂, w₂) = Re v^c(w̄)`. -/
theorem sq_mul_norm_sq_add_le_of_complexDualMap_eq {Q : E →L[ℝ] E →L[ℝ] ℂ} (hs : Q.IsSymmForm)
    {q : ℝ} (hq : 0 ≤ q) (hQq : ∀ x, q * ‖x‖ ^ 2 ≤ (Q x x).re) {v : E →L[ℝ] ℂ} {w : E × E}
    (hw : Q.complexDualMap w = v) :
    q ^ 2 * (‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ≤ ‖reCLM ∘L v‖ ^ 2 + ‖imCLM ∘L v‖ ^ 2 := by
  have h1 : (Q w.1 w.1).re + (Q w.2 w.2).re = (v w.1).re + (v w.2).im := by
    simp [← hw, hs w.2 w.1]
  have h2 : (v w.1).re ≤ ‖reCLM ∘L v‖ * ‖w.1‖ := (le_abs_self _).trans ((reCLM ∘L v).le_opNorm _)
  have h3 : (v w.2).im ≤ ‖imCLM ∘L v‖ * ‖w.2‖ := (le_abs_self _).trans ((imCLM ∘L v).le_opNorm _)
  have h4 := hQq w.1
  have h5 := hQq w.2
  nlinarith [sq_nonneg (‖reCLM ∘L v‖ - q * ‖w.1‖), sq_nonneg (‖imCLM ∘L v‖ - q * ‖w.2‖)]

/-- **The comparison of two inverse forms**: for `Q, Q' ∈ 𝒬` with `Re Q ≥ q`, `Re Q' ≥ q'`,
`|Re(Q' - Q)| ≤ α` and `|Im(Q' - Q)| ≤ η`,
`|Re⟨v, Q⁻¹v⟩ - Re⟨v, Q'⁻¹v⟩| ≤ (α + η)/(qq') (‖Re v‖² + ‖Im v‖²)`. -/
theorem abs_re_complexInvForm_sub_le [FiniteDimensional ℝ E] {Q Q' : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (hQ' : Q' ∈ complexGaussianForms E) {q q' α η : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hQq : ∀ x, q * ‖x‖ ^ 2 ≤ (Q x x).re)
    (hQq' : ∀ x, q' * ‖x‖ ^ 2 ≤ (Q' x x).re)
    (hα₀ : 0 ≤ α) (hη₀ : 0 ≤ η) (hα : ∀ x y, |(Q' x y).re - (Q x y).re| ≤ α * ‖x‖ * ‖y‖)
    (hη : ∀ x y, |(Q' x y).im - (Q x y).im| ≤ η * ‖x‖ * ‖y‖) (v : E →L[ℝ] ℂ) :
    |(Q.complexInvForm v).re - (Q'.complexInvForm v).re| ≤
      (α + η) / (q * q') * (‖reCLM ∘L v‖ ^ 2 + ‖imCLM ∘L v‖ ^ 2) := by
  have hi := isInvertible_complexDualMap hQ.1 hQ.2
  have hi' := isInvertible_complexDualMap hQ'.1 hQ'.2
  set w := Q.complexDualMap.inverse v
  set w' := Q'.complexDualMap.inverse v
  have hw : Q.complexDualMap w = v := hi.self_apply_inverse v
  have hw' : Q'.complexDualMap w' = v := hi'.self_apply_inverse v
  have h := sq_mul_norm_sq_add_le_of_complexDualMap_eq hQ.1 hq.le hQq hw
  have h' := sq_mul_norm_sq_add_le_of_complexDualMap_eq hQ'.1 hq'.le hQq' hw'
  set V := ‖reCLM ∘L v‖ ^ 2 + ‖imCLM ∘L v‖ ^ 2
  rw [← Complex.sub_re, complexInvForm_sub_complexInvForm hQ'.1 hi hi' hw hw']
  have e : ((Q' - Q).complexDualMap w w'.1 + I * (Q' - Q).complexDualMap w w'.2).re =
      ((Q' w'.1 w.1).re - (Q w'.1 w.1).re) - ((Q' w'.2 w.2).re - (Q w'.2 w.2).re) -
        (((Q' w'.1 w.2).im - (Q w'.1 w.2).im) + ((Q' w'.2 w.1).im - (Q w'.2 w.1).im)) := by
    simp
    ring
  -- the Euclidean norms `a`, `a'` of `w`, `w'` in `E × E`
  set a := √(‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
  set a' := √(‖w'.1‖ ^ 2 + ‖w'.2‖ ^ 2)
  have ha : a ^ 2 = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha' : a' ^ 2 = ‖w'.1‖ ^ 2 + ‖w'.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0 : 0 ≤ a := Real.sqrt_nonneg _
  have h0' : 0 ≤ a' := Real.sqrt_nonneg _
  have hcs : ∀ x y : ℝ, x ^ 2 + y ^ 2 = a ^ 2 → ‖w'.1‖ * x + ‖w'.2‖ * y ≤ a' * a := fun x y hxy ↦
    le_of_sq_le_sq (by rw [mul_pow, ha', ← hxy]; nlinarith [sq_nonneg (‖w'.1‖ * y - ‖w'.2‖ * x)])
      (by positivity)
  have h1 := hcs ‖w.1‖ ‖w.2‖ ha.symm
  have h2 := hcs ‖w.2‖ ‖w.1‖ (by rw [ha, add_comm])
  have hV : q * q' * (a' * a) ≤ V := by
    rw [← ha] at h
    rw [← ha'] at h'
    nlinarith [sq_nonneg (q * a - q' * a')]
  have hle : |((Q' - Q).complexDualMap w w'.1 + I * (Q' - Q).complexDualMap w w'.2).re| ≤
      (α + η) * (a' * a) := by
    have b1 := abs_le.1 (hα w'.1 w.1)
    have b2 := abs_le.1 (hα w'.2 w.2)
    have b3 := abs_le.1 (hη w'.1 w.2)
    have b4 := abs_le.1 (hη w'.2 w.1)
    have c1 := mul_le_mul_of_nonneg_left h1 hα₀
    have c2 := mul_le_mul_of_nonneg_left h2 hη₀
    rw [e, abs_le]
    constructor <;> linarith
  refine hle.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hV (add_nonneg hα₀ hη₀)]

end ContinuousLinearMap

namespace QuadraticMap

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : QuadraticForm ℝ E} {q : ℝ}

/-- **The inverse form of a real form at a complex functional** `v = v₁ + iv₂`:
`Re⟨v, M⁻¹v⟩ = ⟨v₁, M⁻¹v₁⟩ - ⟨v₂, M⁻¹v₂⟩` (Core, `lem:activity-term`, step E). -/
theorem PosDef.re_complexInvForm_complexForm (hM : M.PosDef) (v : E →L[ℝ] ℂ) :
    (M.complexForm.complexInvForm v).re =
      M.invBilinDual (reCLM ∘L v) (reCLM ∘L v) - M.invBilinDual (imCLM ∘L v) (imCLM ∘L v) := by
  have h := hM.nondegenerate_associated
  rw [complexInvForm_eq M.isSymmForm_complexForm hM.isRePosDef_complexForm
    (w := (M.associatedInv (reCLM ∘L v), M.associatedInv (imCLM ∘L v)))]
  · simp [sub_eq_add_neg]
  · ext x
    simp only [complexDualMap_apply, complexForm_apply, associated_isSymm ℝ M x,
      associated_associatedInv h]
    rw [mul_comm]
    exact Complex.re_add_im (v x)

/-- **The bound of the inverse form** `⟨ℓ, M⁻¹ℓ⟩ ≤ ‖ℓ‖²/q` of a form `M ≥ q > 0`. -/
theorem PosDef.invBilinDual_apply_self_le (hM : M.PosDef) (hq : 0 < q)
    (hMq : ∀ x, q * ‖x‖ ^ 2 ≤ M x) (ℓ : StrongDual ℝ E) : M.invBilinDual ℓ ℓ ≤ ‖ℓ‖ ^ 2 / q := by
  have h1 := hMq (M.associatedInv ℓ)
  rw [← invBilinDual_apply_self hM.nondegenerate_associated, invBilinDual_apply] at h1
  have h2 := (le_abs_self _).trans (ℓ.le_opNorm (M.associatedInv ℓ))
  rw [invBilinDual_apply, le_div_iff₀ hq]
  set n := ‖M.associatedInv ℓ‖
  nlinarith [sq_nonneg (‖ℓ‖ - q * n), norm_nonneg ℓ]

end QuadraticMap

namespace ContinuousLinearMap

open QuadraticMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : E →L[ℝ] E →L[ℝ] ℂ} {q r α η : ℝ}

/-- **The comparison of `Re⟨v, Q⁻¹v⟩` with a real form** (Core, `lem:activity-term`, step E): for
`Q ∈ 𝒬` with `Re Q ≥ q` and `|Im Q| ≤ η`, and a real form `R ≥ r > 0` with `|Re Q - R| ≤ α`,
`⟨v₁, R⁻¹v₁⟩ - Re⟨v, Q⁻¹v⟩ ≤ α/(rq) ‖v₁‖² + η/q² (‖v₁‖² + ‖v₂‖²) + ‖v₂‖²/q`, `v = v₁ + iv₂`.  As in
the Core, `R⁻¹` and `Q⁻¹` are both compared with `(Re Q)⁻¹`. -/
theorem invBilinDual_re_sub_re_complexInvForm_le (hQ : Q ∈ complexGaussianForms E)
    {R : QuadraticForm ℝ E} (hq : 0 < q) (hr : 0 < r) (hQq : ∀ x, q * ‖x‖ ^ 2 ≤ (Q x x).re)
    (hRr : ∀ x, r * ‖x‖ ^ 2 ≤ R x) (hα₀ : 0 ≤ α) (hη₀ : 0 ≤ η)
    (hα : ∀ x y, |(Q x y).re - associated R x y| ≤ α * ‖x‖ * ‖y‖)
    (hη : ∀ x y, |(Q x y).im| ≤ η * ‖x‖ * ‖y‖) (v : E →L[ℝ] ℂ) :
    R.invBilinDual (reCLM ∘L v) (reCLM ∘L v) - (Q.complexInvForm v).re ≤
      α / (r * q) * ‖reCLM ∘L v‖ ^ 2 +
        η / q ^ 2 * (‖reCLM ∘L v‖ ^ 2 + ‖imCLM ∘L v‖ ^ 2) + ‖imCLM ∘L v‖ ^ 2 / q := by
  have hR : R.PosDef := fun x hx ↦ (hRr x).trans_lt' (by have := norm_pos_iff.2 hx; positivity)
  have hM : Q.reForm.PosDef := hQ.2.posDef_reForm
  have hMq : ∀ x, q * ‖x‖ ^ 2 ≤ (Q.reForm.complexForm x x).re := fun x ↦
    (hQq x).trans_eq (by rw [complexForm_apply_self, Complex.ofReal_re, reForm_apply])
  have h1 := (abs_le.1 (abs_re_complexInvForm_sub_le hM.complexForm_mem_complexGaussianForms hQ
    hq hq hMq hQq le_rfl hη₀
    (fun x y ↦ by simp [hQ.1.associated_reForm]) (fun x y ↦ by simpa using hη x y) v)).2
  have h2 := (abs_le.1 (abs_re_complexInvForm_sub_le hR.complexForm_mem_complexGaussianForms
    hM.complexForm_mem_complexGaussianForms hr hq
    (fun x ↦ (hRr x).trans_eq (by rw [complexForm_apply_self, Complex.ofReal_re])) hMq hα₀ le_rfl
    (fun x y ↦ by simpa [hQ.1.associated_reForm] using hα x y) (fun x y ↦ by simp)
    (ofRealCLM ∘L reCLM ∘L v))).2
  have e1 : reCLM ∘L ofRealCLM ∘L reCLM ∘L v = reCLM ∘L v := by ext; simp
  have e2 : imCLM ∘L ofRealCLM ∘L reCLM ∘L v = 0 := by ext; simp
  rw [hR.re_complexInvForm_complexForm, hM.re_complexInvForm_complexForm, e1, e2] at h2
  rw [hM.re_complexInvForm_complexForm] at h1
  have h3 := hM.invBilinDual_apply_self_le hq hQq (imCLM ∘L v)
  simp only [map_zero, norm_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h2
  rw [zero_add, ← _root_.sq] at h1
  linarith

/-- **The Core's bound of `𝓔(v)`** (`lem:activity-term`, step E): on a Euclidean space, for `Q ∈ 𝒬`
with `Re Q ≥ q`, `|Im Q| ≤ η` and `0 ≤ α ≤ q/2`,
`½⟨v₁, (Re Q - α)⁻¹v₁⟩ - ½ Re⟨v, Q⁻¹v⟩ ≤ (α + η/2)/q² (‖v₁‖² + ‖v₂‖²) + ‖v₂‖²/(2q)`.  At
`q = γ_f/4` the constants are the Core's, `(16α + 8η)γ_f⁻²` and `2γ_f⁻¹`. -/
theorem half_invBilinDual_re_sub_half_re_complexInvForm_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Q : V →L[ℝ] V →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms V) (hq : 0 < q) (hQq : ∀ x, q * ‖x‖ ^ 2 ≤ (Q x x).re)
    (hα₀ : 0 ≤ α) (hαq : α ≤ q / 2) (hη₀ : 0 ≤ η) (hη : ∀ x y, |(Q x y).im| ≤ η * ‖x‖ * ‖y‖)
    (v : V →L[ℝ] ℂ) :
    1 / 2 * (Q.reForm - α • LinearMap.BilinMap.toQuadraticMap (innerₗ V)).invBilinDual
        (reCLM ∘L v) (reCLM ∘L v) - 1 / 2 * (Q.complexInvForm v).re ≤
      (α + η / 2) / q ^ 2 * (‖reCLM ∘L v‖ ^ 2 + ‖imCLM ∘L v‖ ^ 2) +
        ‖imCLM ∘L v‖ ^ 2 / (2 * q) := by
  have hr : 0 < q - α := by linarith
  have h := invBilinDual_re_sub_re_complexInvForm_le hQ
    (R := Q.reForm - α • LinearMap.BilinMap.toQuadraticMap (innerₗ V)) hq hr hQq
    (fun x ↦ ?_) hα₀ hη₀ (fun x y ↦ ?_) hη v
  · set a := ‖reCLM ∘L v‖ ^ 2
    set b := ‖imCLM ∘L v‖ ^ 2
    have ha : 0 ≤ a := by positivity
    have hb : 0 ≤ b := by positivity
    have h1 : α / ((q - α) * q) * a ≤ 2 * (α / q ^ 2 * a) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ ha
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hα₀ hq.le) (sub_nonneg.2 hαq)]
    have h2 : 0 ≤ α / q ^ 2 * b := by positivity
    have e1 : (α + η / 2) / q ^ 2 * (a + b) =
        α / q ^ 2 * a + α / q ^ 2 * b + 1 / 2 * (η / q ^ 2 * (a + b)) := by ring
    have e2 : b / (2 * q) = 1 / 2 * (b / q) := by ring
    rw [e1, e2]
    linarith
  · have := hQq x
    simp only [sub_apply, smul_apply, reForm_apply,
      InnerProductSpace.toQuadraticMap_innerₗ_apply, smul_eq_mul]
    linarith
  · rw [map_sub, map_smul, InnerProductSpace.associated_toQuadraticMap_innerₗ]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, hQ.1.associated_reForm, smul_eq_mul,
      innerₗ_apply_apply, sub_sub_cancel, abs_mul, abs_of_nonneg hα₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) hα₀

end ContinuousLinearMap
