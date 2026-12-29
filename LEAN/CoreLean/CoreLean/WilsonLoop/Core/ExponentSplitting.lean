module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.PolydiscBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TaylorRemainder

/-!
# The Taylor expansion of an exponent with small gradient

Core `prop:box-denominator`, "The exponent", expands `F = Φ - Φ_{1-ζ}` at `0`, for two holomorphic
functions on a polydisc over `D` bonds.  The expansion uses only the bounds of the two derivatives
in the direction of one bond, and `DΦ(0) = 0`.  This file states these properties as a structure and
deduces the estimates of the linear term, of the second derivative and of the cubic remainder.

## Main definitions

* `CoreLean.WilsonLoop.IsExponentSplitting`: the properties of `Φ` and `Ψ = Φ_{1-ζ}`, with the
  radius `r`, the size `α` of the base, the constants `C_G` and `C` of the two gradients and the
  factor `κ = e^{-3δ₂ M R_n}` of the second one.

## Main statements

In the namespace `CoreLean.WilsonLoop.IsExponentSplitting`, with `F = Φ - Ψ`:

* `norm_sub_le`: `|F(B)| ≤ (C_G + C κ) (α + r) D ‖B‖_∞`, in the Core `2 C_G D r`, which follows for
  `C κ ≤ C_G` and `α + r ≤ 1`.
* `norm_fderiv_sub_zero_le`: `|DF(0)[δ]| ≤ C α κ D^{1/2} ‖δ‖₂`.
* `norm_fderiv_fderiv_right_le`: `|D²Ψ(0)[δ, δ]| ≤ C (α + r) κ D r⁻¹ ‖δ‖₂²`.
* `norm_fderiv_fderiv_sub_le`: `|D²F(0)[δ, δ]| ≤ (C_G + C κ) (α + r) D r⁻¹ ‖δ‖₂²`.
* `norm_remainder_le`: the cubic remainder is at most `2 (C_G + C κ) (α + r) D r (‖B‖_∞ / r)³`, in
  the Core `4 C_G D r (‖B‖_∞ / r)³` (`norm_remainder_le_four_mul`).

## Implementation notes

The functions are defined on `ι → E` with the sup norm, `ι` the set of the bonds and `E = 𝔤^c`.  The
norm is `‖δ‖₂² = ∑_b ‖δ(b)‖²`.  It has no volume factor `ε⁴`, which the norms of Core
`def:norms`(iv) have for functions on a lattice `ε ℤ⁴`, but not for data and their variations; and
it is formed with the norm of `E`.  For `E = 𝔤^c` this is the operator norm, on `𝔤` at most `√N`
times the norm of the Core (`GaugeGroup.LieSpace.norm_val_le`), a factor which goes into the
constants.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`(ii), `def:norms`(iv).
-/

@[expose] public section

open Metric

namespace CoreLean.WilsonLoop

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **An exponent `Φ - Ψ` with small gradient** (Core `prop:box-denominator`, "The exponent", with
`Ψ = Φ_{1-ζ}`): on the closed polydisc of radius `r` both functions are holomorphic, vanish at `0`,
and have derivatives of size `α + ‖B‖_∞` in the direction of one bond, that of `Ψ` with the factor
`κ`.  The derivative of `Φ` at `0` is zero. -/
structure IsExponentSplitting (Φ Ψ : (ι → E) → ℂ) (r α C_G C κ : ℝ) : Prop where
  radius_pos : 0 < r
  size_nonneg : 0 ≤ α
  left_nonneg : 0 ≤ C_G
  right_nonneg : 0 ≤ C
  factor_nonneg : 0 ≤ κ
  analytic_left : AnalyticOnNhd ℂ Φ (closedBall 0 r)
  analytic_right : AnalyticOnNhd ℂ Ψ (closedBall 0 r)
  apply_zero_left : Φ 0 = 0
  apply_zero_right : Ψ 0 = 0
  /-- `|DΦ(B)[w]| ≤ C_G (α + ‖B‖_∞) ‖w‖`, `lem:data-action`(ii). -/
  norm_fderiv_left_le : ∀ B, ‖B‖ ≤ r → ∀ b w,
    ‖fderiv ℂ Φ B (Pi.single b w)‖ ≤ C_G * (α + ‖B‖) * ‖w‖
  /-- `|DΨ(B)[w]| ≤ C (α + ‖B‖_∞) κ ‖w‖`. -/
  norm_fderiv_right_le : ∀ B, ‖B‖ ≤ r → ∀ b w,
    ‖fderiv ℂ Ψ B (Pi.single b w)‖ ≤ C * (α + ‖B‖) * κ * ‖w‖
  /-- `DΦ(0) = 0`, from `prop:box-background`(iii). -/
  fderiv_left_zero : fderiv ℂ Φ 0 = 0

namespace IsExponentSplitting

variable {Φ Ψ : (ι → E) → ℂ} {r α C_G C κ : ℝ} (h : IsExponentSplitting Φ Ψ r α C_G C κ)
  {B δ : ι → E}
include h

theorem analyticOnNhd_sub : AnalyticOnNhd ℂ (fun B ↦ Φ B - Ψ B) (closedBall 0 r) :=
  h.analytic_left.sub h.analytic_right

private theorem fderiv_sub_apply (hB : ‖B‖ ≤ r) :
    fderiv ℂ (fun B ↦ Φ B - Ψ B) B = fderiv ℂ Φ B - fderiv ℂ Ψ B :=
  fderiv_fun_sub (h.analytic_left B (mem_closedBall_zero_iff.2 hB)).differentiableAt
    (h.analytic_right B (mem_closedBall_zero_iff.2 hB)).differentiableAt

/-- The derivative of `F` in the direction of one bond (Core `prop:box-denominator`, "The
exponent"): `|DF(B)[w]| ≤ (C_G + C κ) (α + ‖B‖_∞) ‖w‖`. -/
theorem norm_fderiv_sub_single_le (hB : ‖B‖ ≤ r) (b : ι) (w : E) :
    ‖fderiv ℂ (fun B ↦ Φ B - Ψ B) B (Pi.single b w)‖ ≤ (C_G + C * κ) * (α + ‖B‖) * ‖w‖ := by
  rw [h.fderiv_sub_apply hB, sub_apply]
  exact (norm_sub_le_of_le (h.norm_fderiv_left_le B hB b w)
    (h.norm_fderiv_right_le B hB b w)).trans_eq (by ring)

private theorem norm_fderiv_sub_single_le_radius (hB : ‖B‖ ≤ r) (b : ι) (w : E) :
    ‖fderiv ℂ (fun B ↦ Φ B - Ψ B) B (Pi.single b w)‖ ≤ (C_G + C * κ) * (α + r) * ‖w‖ := by
  have := h.left_nonneg
  have := mul_nonneg h.right_nonneg h.factor_nonneg
  exact (h.norm_fderiv_sub_single_le hB b w).trans (by gcongr)

private theorem gradient_nonneg : 0 ≤ (C_G + C * κ) * (α + r) :=
  mul_nonneg (add_nonneg h.left_nonneg (mul_nonneg h.right_nonneg h.factor_nonneg))
    (add_nonneg h.size_nonneg h.radius_pos.le)

/-- **The bound of the exponent** (Core `prop:box-denominator`, "The exponent"), by integration of
`DF` along the segment from `0`. -/
theorem norm_sub_le (hB : ‖B‖ ≤ r) :
    ‖Φ B - Ψ B‖ ≤ (C_G + C * κ) * (α + r) * Fintype.card ι * ‖B‖ := by
  have := (convex_closedBall (0 : ι → E) r).norm_image_sub_le_of_norm_fderiv_single_le (𝕜 := ℂ)
    (fun y hy ↦ (h.analyticOnNhd_sub y hy).differentiableAt) h.gradient_nonneg
    (fun y hy ↦ h.norm_fderiv_sub_single_le_radius (mem_closedBall_zero_iff.1 hy))
    (mem_closedBall_self h.radius_pos.le) (mem_closedBall_zero_iff.2 hB)
  simpa only [h.apply_zero_left, h.apply_zero_right, sub_zero] using this

/-- **The linear term is that of `Ψ`** (Core `prop:box-denominator`, "The exponent"), as
`DΦ(0) = 0`. -/
theorem fderiv_sub_zero : fderiv ℂ (fun B ↦ Φ B - Ψ B) 0 = -fderiv ℂ Ψ 0 := by
  rw [h.fderiv_sub_apply (by simpa using h.radius_pos.le), h.fderiv_left_zero, zero_sub]

/-- **The linear term is small** (Core `prop:box-denominator`, "The exponent"):
`|DF(0)[δ]| ≤ C α κ D^{1/2} ‖δ‖₂`. -/
theorem norm_fderiv_sub_zero_le (δ : ι → E) :
    ‖fderiv ℂ (fun B ↦ Φ B - Ψ B) 0 δ‖ ≤
      C * α * κ * Real.sqrt (Fintype.card ι) * Real.sqrt (∑ b, ‖δ b‖ ^ 2) := by
  have hc : 0 ≤ C * α * κ :=
    mul_nonneg (mul_nonneg h.right_nonneg h.size_nonneg) h.factor_nonneg
  rw [h.fderiv_sub_zero, neg_apply, norm_neg]
  refine (ContinuousLinearMap.norm_apply_le_mul_sqrt_card_of_single
    (u := fun b ↦ C * α * κ * ‖δ b‖) fun b ↦ ?_).trans_eq ?_
  · simpa using h.norm_fderiv_right_le 0 (by simpa using h.radius_pos.le) b (δ b)
  · simp_rw [mul_pow _ ‖_‖, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    ring

/-- **The second derivative of the exponent** is the difference of those of `Φ` and `Ψ`. -/
theorem fderiv_fderiv_sub_zero :
    fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 =
      fderiv ℂ (fderiv ℂ Φ) 0 - fderiv ℂ (fderiv ℂ Ψ) 0 := by
  have h₀ : (0 : ι → E) ∈ closedBall 0 r := mem_closedBall_self h.radius_pos.le
  have he : fderiv ℂ (fun B ↦ Φ B - Ψ B) =ᶠ[nhds 0] fun B ↦ fderiv ℂ Φ B - fderiv ℂ Ψ B :=
    Filter.eventually_of_mem (closedBall_mem_nhds 0 h.radius_pos)
      fun B hB ↦ h.fderiv_sub_apply (mem_closedBall_zero_iff.1 hB)
  rw [he.fderiv_eq]
  exact fderiv_fun_sub (h.analytic_left 0 h₀).fderiv.differentiableAt
    (h.analytic_right 0 h₀).fderiv.differentiableAt

omit h in
/-- Cauchy's estimate for the second derivative at the centre of a polydisc, on the diagonal in the
norm `‖δ‖₂² = ∑_b ‖δ(b)‖²`, from a bound of the derivative in the direction of one bond. -/
private theorem norm_fderiv_fderiv_diag_le {f : (ι → E) → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) (hr : 0 < r) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ B, ‖B‖ ≤ r → ∀ b w, ‖fderiv ℂ f B (Pi.single b w)‖ ≤ c * ‖w‖) (δ : ι → E) :
    ‖fderiv ℂ (fderiv ℂ f) 0 δ δ‖ ≤ c * Fintype.card ι / r * ∑ b, ‖δ b‖ ^ 2 := by
  have hD := (hf.mono ball_subset_closedBall).norm_fderiv_fderiv_le_of_single hr hc
    fun y hy ↦ h y (mem_ball_zero_iff.1 hy).le
  have hδ : ‖δ‖ ^ 2 ≤ ∑ b, ‖δ b‖ ^ 2 := by
    rw [← Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b ↦ Real.le_sqrt_of_sq_le <|
      Finset.single_le_sum (f := fun b ↦ ‖δ b‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
  calc
    _ ≤ ‖fderiv ℂ (fderiv ℂ f) 0‖ * ‖δ‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
    _ = ‖fderiv ℂ (fderiv ℂ f) 0‖ * ‖δ‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul hD hδ (sq_nonneg _) (by positivity)

/-- **The second derivative of the boundary term is small** (Core `prop:box-denominator`, "The
exponent"), by Cauchy's estimate from the bound of `DΨ` on the polydisc:
`|D²Ψ(0)[δ, δ]| ≤ C (α + r) κ D r⁻¹ ‖δ‖₂²`. -/
theorem norm_fderiv_fderiv_right_le (δ : ι → E) :
    ‖fderiv ℂ (fderiv ℂ Ψ) 0 δ δ‖ ≤
      C * (α + r) * κ * Fintype.card ι / r * ∑ b, ‖δ b‖ ^ 2 := by
  have hr := h.radius_pos
  have hC := h.right_nonneg
  have hκ := h.factor_nonneg
  have hα := h.size_nonneg
  exact norm_fderiv_fderiv_diag_le h.analytic_right hr (by positivity)
    (fun B hB b w ↦ (h.norm_fderiv_right_le B hB b w).trans (by gcongr)) δ

/-- **The bound of the second derivative of the exponent** (Core `prop:box-denominator`, "The
exponent"): `|D²F(0)[δ, δ]| ≤ (C_G + C κ) (α + r) D r⁻¹ ‖δ‖₂²`.  It is uniform in the outer field,
and gives by Schwarz's lemma the continuity of the form in the outer field ("The extension"). -/
theorem norm_fderiv_fderiv_sub_le (δ : ι → E) :
    ‖fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 δ δ‖ ≤
      (C_G + C * κ) * (α + r) * Fintype.card ι / r * ∑ b, ‖δ b‖ ^ 2 :=
  norm_fderiv_fderiv_diag_le h.analyticOnNhd_sub h.radius_pos h.gradient_nonneg
    (fun _ hB ↦ h.norm_fderiv_sub_single_le_radius hB) δ

/-- **The cubic remainder** (Core `prop:box-denominator`, "The exponent"): for `‖B‖_∞ ≤ r/2`, the
error of the expansion of `F` to second order at `0`. -/
theorem norm_remainder_le (hB : ‖B‖ ≤ r / 2) :
    ‖(Φ B - Ψ B) - fderiv ℂ (fun B ↦ Φ B - Ψ B) 0 B -
        (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 B B‖ ≤
      2 * ((C_G + C * κ) * (α + r) * Fintype.card ι * r) * (‖B‖ / r) ^ 3 := by
  have hc := mul_nonneg h.gradient_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  have := (h.analyticOnNhd_sub.mono ball_subset_closedBall).norm_taylor_remainder_two_le_of_ball
    h.radius_pos (fun y hy ↦ (h.norm_sub_le (mem_ball_zero_iff.1 hy).le).trans
      (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hy).le hc)) hB
  simpa only [zero_add, h.apply_zero_left, h.apply_zero_right, sub_zero] using this

/-- The constant of the gradient on the polydisc. -/
theorem gradient_le (hC : C * κ ≤ C_G) (hr : α + r ≤ 1) :
    (C_G + C * κ) * (α + r) ≤ 2 * C_G := by
  have := mul_nonneg h.right_nonneg h.factor_nonneg
  have := h.left_nonneg
  exact (mul_le_of_le_one_right (by positivity) hr).trans (by linarith)

/-- **`|R₃(B)| ≤ 4 C_G D r (‖B‖_∞ / r)³`** (Core `prop:box-denominator`, "The exponent"), when
`C κ ≤ C_G` and `α + r ≤ 1`, which hold for small couplings. -/
theorem norm_remainder_le_four_mul (hC : C * κ ≤ C_G) (hr : α + r ≤ 1) (hB : ‖B‖ ≤ r / 2) :
    ‖(Φ B - Ψ B) - fderiv ℂ (fun B ↦ Φ B - Ψ B) 0 B -
        (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ fun B ↦ Φ B - Ψ B) 0 B B‖ ≤
      4 * C_G * Fintype.card ι * r * (‖B‖ / r) ^ 3 := by
  have hr₀ := h.radius_pos
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.gradient_le hC hr)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))) hr₀.le
  exact (h.norm_remainder_le hB).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc zero_le_two) (by positivity)).trans_eq (by ring))

end IsExponentSplitting

end CoreLean.WilsonLoop
