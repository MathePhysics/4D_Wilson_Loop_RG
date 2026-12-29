module

public import CoreLean.WilsonLoop.Core.ExponentIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.Deriv.Slope
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.HolomorphicAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianPhase

/-!
# The form of the second order at complex outer fields

Core `prop:box-denominator`, "The extension": the exponent `F_w = Φ_w - Ψ_w` of the box is
holomorphic in the outer field `w`, and its form of the second order `H₂(w) = D²F_w(0)` is real and
positive at `w = 0`.  By the lemma of Schwarz `H₂(w)` is close to `H₂(0)` for small `w`, so that its
real part keeps half of the lower bound and its imaginary part is small.  The source writes
"`H₂` is the sum of a real symmetric form and of `E_H`, `‖E_H‖ ≤ η_H`".

## Main definitions

* `CoreLean.WilsonLoop.IsSmallPhaseForm`: a complex form with `κ ‖x‖₂² ≤ Re Q(x, x) ≤ C ‖x‖₂²` and
  `|Im Q(x, x)| ≤ τ Re Q(x, x)`.

## Main statements

* `CoreLean.WilsonLoop.differentiableOn_complexSecondOrderForm`: `H₂(w)` is holomorphic in `w`.
* `CoreLean.WilsonLoop.norm_complexSecondOrderForm_sub_le`: the estimate by the lemma of Schwarz.
* `CoreLean.WilsonLoop.isSmallPhaseForm_complexSecondOrderForm`: the bounds of `H₂(w)` for
  `‖w‖ < θ ε`, where `θ` depends only on the numbers of the exponent.
* `CoreLean.WilsonLoop.exists_formRatio`: there is such a `θ`, the same for all sets with a bounded
  number of bonds and for all radii `ε`.

## Implementation notes

* The outer field is a point `w` of a complex normed space `W`, and the exponent a map
  `F : W → (ι → E) → ℂ`, as in `Label.IsBoxExponentFamily`.
* `θ` is chosen before the radius `ε` of the outer fields: in the application `ε` is a multiple of
  `α_{0,n} + α_{1,n}` by a factor which must be large in terms of `θ`.

## References

* Core, `prop:box-denominator` ("The exponent", "The extension").
-/

@[expose] public section

open Metric Module

namespace CoreLean.WilsonLoop

/-- **A complex form with a small phase**, on the functions `ι → V`:
`κ ‖x‖₂² ≤ Re Q(x, x) ≤ C ‖x‖₂²` and `|Im Q(x, x)| ≤ τ Re Q(x, x)` for a symmetric form `Q`.  These
are the properties of `H₂` at the complex outer fields (Core `prop:box-denominator`, "The
extension"). -/
structure IsSmallPhaseForm {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℂ) (κ C τ : ℝ) : Prop where
  isSymmForm : Q.IsSymmForm
  le_re : ∀ x, κ * ∑ b, ‖x b‖ ^ 2 ≤ (Q x x).re
  re_le : ∀ x, (Q x x).re ≤ C * ∑ b, ‖x b‖ ^ 2
  abs_im_le : ∀ x, |(Q x x).im| ≤ τ * (Q x x).re

theorem IsSmallPhaseForm.mono_right {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℂ} {κ C C' τ : ℝ}
    (h : IsSmallPhaseForm Q κ C τ) (hC : C ≤ C') : IsSmallPhaseForm Q κ C' τ :=
  { h with re_le := fun x ↦ (h.re_le x).trans (by gcongr) }

theorem IsSmallPhaseForm.isRePosDef {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Q : (ι → V) →L[ℝ] (ι → V) →L[ℝ] ℂ} {κ C τ : ℝ}
    (h : IsSmallPhaseForm Q κ C τ) (hκ : 0 < κ) : Q.IsRePosDef := fun x hx ↦ by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
  have : 0 < ∑ b, ‖x b‖ ^ 2 := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨b, Finset.mem_univ b, pow_pos (norm_pos_iff.2 hb) 2⟩
  exact (mul_pos hκ this).trans_le (h.le_re x)

variable {W ι E V : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {j : V →L[ℝ] E}

/-- **The form of the second order is holomorphic in the outer field** (Core
`prop:box-denominator`, "The extension"). -/
theorem differentiableOn_complexSecondOrderForm [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    {F : W → (ι → E) → ℂ} {ε r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ (Function.uncurry F) (ball 0 ε ×ˢ ball 0 r)) (δ δ' : ι → V) :
    DifferentiableOn ℂ (fun w ↦ complexSecondOrderForm (F w) j δ δ') (ball 0 ε) := by
  intro w hw
  have h := (hF.analyticOnNhd_of_finiteDimensional (isOpen_ball.prod isOpen_ball) (w, 0)
    ⟨hw, mem_ball_self hr⟩).fderiv_curry_right.fderiv_curry_right_curry_left.differentiableAt
  exact ((h.clm_apply (differentiableAt_const _)).clm_apply
    (differentiableAt_const _)).differentiableWithinAt

/-- **The form of the second order is real** if the function is real at the small real fields. -/
theorem complexSecondOrderForm_im_eq_zero {F : (ι → E) → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ B : ι → V, (∀ b, ‖j (B b)‖ ≤ r) → (F fun b ↦ j (B b)).im = 0) (δ : ι → V) :
    (complexSecondOrderForm F j δ δ).im = 0 := by
  have h := fderiv_fderiv_apply_mem_of_eventually_ofReal_smul_mem (f := F)
    (S := (Complex.imCLM : ℂ →L[ℝ] ℝ).ker) (x := 0) (Complex.imCLM.isClosed_ker)
    (fun b ↦ j (δ b)) ?_
  · exact h
  have hc : Filter.Tendsto (fun t : ℝ ↦ ‖fun b ↦ j (t • δ b)‖) (nhds 0) (nhds 0) := by
    have : Continuous fun t : ℝ ↦ ‖fun b ↦ j (t • δ b)‖ := by fun_prop
    have h₀ := this.tendsto 0
    simp_rw [zero_smul, map_zero] at h₀
    rwa [show ‖fun _ : ι ↦ (0 : E)‖ = 0 from norm_zero] at h₀
  filter_upwards [hc.eventually_lt_const hr] with t ht
  have := hF (fun b ↦ t • δ b) fun b ↦
    (norm_le_pi_norm (fun b ↦ j (t • δ b)) b).trans ht.le
  have he : ((t : ℂ) • fun b ↦ j (δ b)) = fun b ↦ j (t • δ b) :=
    funext fun b ↦ (algebraMap_smul ℂ t _).trans (map_smul j t _).symm
  rw [LinearMap.mem_ker, zero_add, he]
  exact this

variable [DecidableEq ι]

/-- **The bound of the complex form of the second order**, uniformly in the outer field, for an
embedding `j` of norm at most `a`. -/
theorem IsExponentSplitting.norm_complexSecondOrderForm_le {Φ Ψ : (ι → E) → ℂ}
    {r α C_G C κ a : ℝ} (h : IsExponentSplitting Φ Ψ r α C_G C κ) (hC : C * κ ≤ C_G)
    (hr : α + r ≤ 1) (hj : ∀ v, ‖j v‖ ≤ a * ‖v‖) (δ : ι → V) :
    ‖complexSecondOrderForm (fun B ↦ Φ B - Ψ B) j δ δ‖ ≤
      2 * C_G * a ^ 2 * Fintype.card ι / r * ∑ b, ‖δ b‖ ^ 2 := by
  have hr₀ := h.radius_pos
  have hG := h.left_nonneg
  have hs : ∑ b, ‖j (δ b)‖ ^ 2 ≤ a ^ 2 * ∑ b, ‖δ b‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hj _) 2).trans_eq (mul_pow _ _ _)
  refine (h.norm_fderiv_fderiv_sub_le _).trans ?_
  calc
    _ ≤ 2 * C_G * Fintype.card ι / r * (a ^ 2 * ∑ b, ‖δ b‖ ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (h.gradient_le hC hr)
        (Nat.cast_nonneg _)) hr₀.le) hs (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    _ = _ := by ring

variable {Φ Ψ : W → (ι → E) → ℂ} {ε r α C_G C κ a : ℝ}

/-- **The form of the second order at a complex outer field** (Core `prop:box-denominator`, "The
extension"), by the lemma of Schwarz: `|(H₂(w) - H₂(0))(δ, δ)| ≤ 4 C_G a² D r⁻¹ (‖w‖/ε) ‖δ‖₂²`. -/
theorem norm_complexSecondOrderForm_sub_le [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    (hF : DifferentiableOn ℂ (Function.uncurry fun w B ↦ Φ w B - Ψ w B) (ball 0 ε ×ˢ ball 0 r))
    (h : ∀ w, ‖w‖ < ε → IsExponentSplitting (Φ w) (Ψ w) r α C_G C κ) (hC : C * κ ≤ C_G)
    (hr : α + r ≤ 1) (hj : ∀ v, ‖j v‖ ≤ a * ‖v‖) {w : W} (hw : ‖w‖ < ε) (δ : ι → V) :
    ‖complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) j δ δ -
        complexSecondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ δ‖ ≤
      4 * C_G * a ^ 2 * Fintype.card ι / r * (‖w‖ / ε) * ∑ b, ‖δ b‖ ^ 2 := by
  have hb (w : W) (hw : w ∈ ball 0 ε) :=
    (h w (mem_ball_zero_iff.1 hw)).norm_complexSecondOrderForm_le hC hr hj δ
  have hw' := mem_ball_zero_iff.2 hw
  have hs := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le
    (differentiableOn_complexSecondOrderForm (j := j) (h w hw).radius_pos hF δ δ)
    ((norm_nonneg w).trans_lt hw) hb (ball_subset_closedBall hw') (hb w hw')
  refine hs.trans_eq ?_
  rw [sub_zero]
  ring

/-- **The form `H₂` at the complex outer fields has a small phase** (Core `prop:box-denominator`,
"The extension").  Let `H₂` be real at the outer field `0`, with
`κ₂ ‖δ‖₂² ≤ H₂(δ, δ) ≤ C_H ‖δ‖₂²`, and let `θ` be small in terms of `κ₂`, of the bounds of the
exponent and of the dimension.  Then for `‖w‖ < θ ε` the form `H₂(w)` has the bounds `κ₂/2` and
`C_H + κ₂/2`, and its phase `τ` satisfies `τ dim / 2 ≤ 1/8`. -/
theorem isSmallPhaseForm_complexSecondOrderForm [FiniteDimensional ℂ W] [FiniteDimensional ℂ E]
    (hF : DifferentiableOn ℂ (Function.uncurry fun w B ↦ Φ w B - Ψ w B) (ball 0 ε ×ˢ ball 0 r))
    (h : ∀ w, ‖w‖ < ε → IsExponentSplitting (Φ w) (Ψ w) r α C_G C κ) (hC : C * κ ≤ C_G)
    (hr : α + r ≤ 1) (hj : ∀ v, ‖j v‖ ≤ a * ‖v‖)
    (hre : ∀ B : ι → V, (∀ b, ‖j (B b)‖ ≤ r) →
      (Φ 0 (fun b ↦ j (B b)) - Ψ 0 fun b ↦ j (B b)).im = 0)
    {κ₂ C_H : ℝ} (hκ₂ : 0 < κ₂)
    (hl : ∀ δ, κ₂ * ∑ b, ‖δ b‖ ^ 2 ≤ secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ)
    (hu : ∀ δ, secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ ≤ C_H * ∑ b, ‖δ b‖ ^ 2)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hθ : 8 * (4 * C_G * a ^ 2 * Fintype.card ι / r * θ) * (finrank ℝ (ι → V) + 1) ≤ κ₂)
    {w : W} (hw : ‖w‖ < θ * ε) :
    IsSmallPhaseForm (complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) j) (κ₂ / 2) (C_H + κ₂ / 2)
      (1 / (4 * (finrank ℝ (ι → V) + 1))) := by
  have hε : 0 < ε := pos_of_mul_pos_right ((norm_nonneg w).trans_lt hw) hθ₀
  have hwε : ‖w‖ < ε := hw.trans_le (mul_le_of_le_one_left hε.le hθ₁)
  have h₀ := h w hwε
  have hr₀ := h₀.radius_pos
  have hG := h₀.left_nonneg
  set K : ℝ := 4 * C_G * a ^ 2 * Fintype.card ι / r with hK
  have hK₀ : 0 ≤ K := by positivity
  set m : ℝ := (finrank ℝ (ι → V) : ℝ) with hm
  have hm₀ : 0 ≤ m := Nat.cast_nonneg _
  have hη : 0 ≤ K * θ := by positivity
  have hηm : 8 * (K * θ) ≤ κ₂ := (le_mul_of_one_le_right (by positivity) (by linarith)).trans hθ
  have hs (δ : ι → V) : 0 ≤ ∑ b, ‖δ b‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd (δ : ι → V) : ‖complexSecondOrderForm (fun B ↦ Φ w B - Ψ w B) j δ δ -
      (secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ : ℂ)‖ ≤ K * θ * ∑ b, ‖δ b‖ ^ 2 := by
    have hQ : (secondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ : ℂ) =
        complexSecondOrderForm (fun B ↦ Φ 0 B - Ψ 0 B) j δ δ :=
      Complex.ext rfl (complexSecondOrderForm_im_eq_zero hr₀ hre δ).symm
    rw [hQ]
    refine (norm_complexSecondOrderForm_sub_le hF h hC hr hj hwε δ).trans ?_
    have := (div_le_iff₀ hε).2 hw.le
    have := hs δ
    gcongr
  have hc (δ : ι → V) := Complex.abs_im_le_mul_re_of_norm_sub_ofReal_le hκ₂ (hs δ) hη
    (by linarith) (hl δ) (hd δ)
  refine ⟨isSymmForm_complexSecondOrderForm
    (h₀.analyticOnNhd_sub 0 (mem_closedBall_self hr₀.le)) j, fun δ ↦ ?_, fun δ ↦ ?_, fun δ ↦ ?_⟩
  · exact (hc δ).1
  · have h₁ := (Complex.abs_re_le_norm _).trans (hd δ)
    rw [Complex.sub_re, Complex.ofReal_re] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (show K * θ ≤ κ₂ / 2 by linarith) (hs δ)
    linarith [le_of_abs_le h₁, hu δ]
  · refine (hc δ).2.trans (mul_le_mul_of_nonneg_right ?_
      (le_trans (mul_nonneg (by positivity) (hs δ)) (hc δ).1))
    rw [div_le_div_iff₀ hκ₂ (by positivity)]
    linarith

/-- **The ratio `θ` of the radii** (Core `prop:box-denominator`, "The extension"): for given bounds
of the exponent, a lower bound `κ₂` of the form and a bound of the number of bonds there is a `θ` as
in `isSmallPhaseForm_complexSecondOrderForm`.  It does not depend on the radius of the outer
fields. -/
theorem exists_formRatio (C_G a r : ℝ) (D₀ d : ℕ) {κ₂ : ℝ} (hκ₂ : 0 < κ₂) (hG : 0 ≤ C_G)
    (hr : 0 < r) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ D : ℕ, D ≤ D₀ →
      8 * (4 * C_G * a ^ 2 * D / r * θ) * ((D * d : ℕ) + 1) ≤ κ₂ := by
  set T : ℝ := 8 * (4 * C_G * a ^ 2 * D₀ / r) * ((D₀ * d : ℕ) + 1) with hT
  have hT₀ : 0 ≤ T := by positivity
  refine ⟨min 1 (κ₂ / (T + 1)), lt_min one_pos (by positivity), min_le_left _ _, fun D hD ↦ ?_⟩
  calc
    _ ≤ 8 * (4 * C_G * a ^ 2 * D₀ / r * (κ₂ / (T + 1))) * ((D₀ * d : ℕ) + 1) := by
      have : 0 ≤ min 1 (κ₂ / (T + 1)) := le_min zero_le_one (by positivity)
      gcongr
      exact min_le_right _ _
    _ = κ₂ * (T / (T + 1)) := by rw [hT]; ring
    _ ≤ κ₂ := mul_le_of_le_one_right hκ₂.le ((div_le_one (by positivity)).2 (by linarith))

end CoreLean.WilsonLoop
