module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLipschitz

/-!
# Holomorphic functions of two variables which vanish on both axes

Let `Φ(x, y)` be holomorphic and bounded by `B` for `x` and `y` in the balls of radius `s` about
zero, with `Φ(x, 0) = 0 = Φ(0, y)`. The lemma of Schwarz in each variable gives
`‖Φ(x, y)‖ ≤ (B / s²) ‖x‖ ‖y‖`, and with the estimate of Cauchy `Φ` is Lipschitz on smaller balls,
with a constant which is small with the other variable.

The example is the defect `Φ(X, Y) = Ψ(X, Y) - X - Y` of a product `Ψ` with `Ψ(X, 0) = X` and
`Ψ(0, Y) = Y`, such as `Ψ(X, Y) = -i log(e^{iX} e^{iY})`.

## Main definitions

* `Complex.IsProductDefect Φ s B`: the hypotheses on `Φ` above.

## Main statements

* `Complex.IsProductDefect.of_product`: the defect of a bounded product with the unit `0`.
* `Complex.IsProductDefect.norm_le_mul`: the bilinear bound.
* `Complex.IsProductDefect.norm_sub_le_left`, `Complex.IsProductDefect.norm_sub_le`: the
  Lipschitz bounds.

## Implementation notes

The Lipschitz bound is `Complex.norm_sub_le_of_eq_zero_snd` in each variable. For the logarithm of
a product of exponentials of matrices it is the argument of Core, `lem:product`,
`eq:product-lipschitz`, and of the Supplement, `lem:product-field`.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), the proof of `lem:product-field`.
* Core (`BALABAN_CORE.tex`), `lem:product`.
-/

public section

open Metric Set

namespace Complex

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- `Φ` is holomorphic and bounded by `B` on the product of the balls of radius `s` about zero, and
vanishes when one of its arguments does. -/
structure IsProductDefect (Φ : E × E' → F) (s B : ℝ) : Prop where
  differentiableOn : DifferentiableOn ℂ Φ (ball 0 s ×ˢ ball 0 s)
  norm_le : ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E') s, ‖Φ (x, y)‖ ≤ B
  zero_right : ∀ x ∈ ball (0 : E) s, Φ (x, 0) = 0
  zero_left : ∀ y ∈ ball (0 : E') s, Φ (0, y) = 0

namespace IsProductDefect

variable {Φ : E × E' → F} {s B : ℝ}

/-- The defect `Ψ(x, y) - x - y` of a holomorphic product `Ψ` with the unit `0`, bounded by `C`. -/
theorem of_product {Ψ : E × E → E} {C : ℝ}
    (hd : DifferentiableOn ℂ Ψ (ball 0 s ×ˢ ball 0 s))
    (hC : ∀ x ∈ ball (0 : E) s, ∀ y ∈ ball (0 : E) s, ‖Ψ (x, y)‖ ≤ C)
    (hr : ∀ x ∈ ball (0 : E) s, Ψ (x, 0) = x) (hl : ∀ y ∈ ball (0 : E) s, Ψ (0, y) = y) :
    IsProductDefect (fun w ↦ Ψ w - w.1 - w.2) s (C + 2 * s) where
  differentiableOn := (hd.sub differentiableOn_fst).sub differentiableOn_snd
  norm_le x hx y hy := by
    have h₁ := norm_sub_le (Ψ (x, y) - x) y
    have h₂ := norm_sub_le (Ψ (x, y)) x
    have := hC x hx y hy
    rw [mem_ball_zero_iff] at hx hy
    dsimp only
    linarith
  zero_right x hx := by simp [hr x hx]
  zero_left y hy := by simp [hl y hy]

/-- The conditions are symmetric in the two arguments. -/
theorem swap (h : IsProductDefect Φ s B) : IsProductDefect (Φ ∘ Prod.swap) s B where
  differentiableOn := h.differentiableOn.comp
    (differentiable_snd.prodMk differentiable_fst).differentiableOn fun _ hw ↦ ⟨hw.2, hw.1⟩
  norm_le y hy x hx := h.norm_le x hx y hy
  zero_right := h.zero_left
  zero_left := h.zero_right

/-- The bound `B` is nonnegative if the balls are not empty. -/
theorem nonneg (h : IsProductDefect Φ s B) (hs : 0 < s) : 0 ≤ B :=
  (norm_nonneg _).trans (h.norm_le 0 (mem_ball_self hs) 0 (mem_ball_self hs))

/-- **The bilinear bound** `‖Φ(x, y)‖ ≤ (B / s²) ‖x‖ ‖y‖`, by the lemma of Schwarz in each
variable. -/
theorem norm_le_mul (h : IsProductDefect Φ s B) {x : E} {y : E'} (hx : ‖x‖ < s) (hy : ‖y‖ < s) :
    ‖Φ (x, y)‖ ≤ B / s ^ 2 * (‖x‖ * ‖y‖) := by
  have hy' : y ∈ ball 0 s := mem_ball_zero_iff.2 hy
  -- the lemma of Schwarz in `y`
  have h₁ : ∀ z ∈ ball (0 : E) s, ‖Φ (z, y)‖ ≤ B / s * ‖y‖ := fun z hz ↦ by
    simpa [h.zero_right z hz] using dist_le_div_mul_dist_of_mapsTo_ball
      (f := fun y ↦ Φ (z, y)) (R₂ := B)
      (h.differentiableOn.comp ((differentiable_const z).prodMk differentiable_id).differentiableOn
        fun y hy ↦ ⟨hz, hy⟩)
      (fun y hy ↦ by simpa [h.zero_right z hz] using h.norm_le z hz y hy) hy'
  -- the lemma of Schwarz in `x`
  have h₂ := dist_le_div_mul_dist_of_mapsTo_ball (f := fun x ↦ Φ (x, y)) (R₂ := B / s * ‖y‖)
    (h.differentiableOn.comp (differentiable_id.prodMk (differentiable_const y)).differentiableOn
      fun x hx ↦ ⟨hx, hy'⟩)
    (fun x hx ↦ by simpa [h.zero_left y hy'] using h₁ x hx) (mem_ball_zero_iff.2 hx)
  simp only [h.zero_left y hy', dist_zero_right] at h₂
  exact h₂.trans_eq (by ring)

/-- **The Lipschitz bound in the first variable** on the closed balls of radius `R`, for
`R + r = s`. -/
theorem norm_sub_le_left {R r : ℝ} (h : IsProductDefect Φ (R + r) B) (hr : 0 < r) {x x' : E}
    {y : E'} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖Φ (x', y) - Φ (x, y)‖ ≤ B / (r * (R + r)) * (‖y‖ * ‖x' - x‖) := by
  simpa [mul_assoc] using norm_sub_le_of_eq_zero_snd hr h.differentiableOn
    (fun w hw ↦ h.norm_le w.1 hw.1 w.2 hw.2) h.zero_right (mem_closedBall_zero_iff.2 hx)
    (mem_closedBall_zero_iff.2 hx') (mem_ball_zero_iff.2 (hy.trans_lt (by linarith)))

/-- **The Lipschitz bound** on the closed balls of radius `R`, for `R + r = s`:
`‖Φ(x', y') - Φ(x, y)‖ ≤ (B / (r s)) (‖y'‖ ‖x' - x‖ + ‖x‖ ‖y' - y‖)`. -/
theorem norm_sub_le {R r : ℝ} (h : IsProductDefect Φ (R + r) B) (hr : 0 < r) {x x' : E}
    {y y' : E'} (hx : ‖x‖ ≤ R) (hx' : ‖x'‖ ≤ R) (hy : ‖y‖ ≤ R) (hy' : ‖y'‖ ≤ R) :
    ‖Φ (x', y') - Φ (x, y)‖ ≤
      B / (r * (R + r)) * (‖y'‖ * ‖x' - x‖ + ‖x‖ * ‖y' - y‖) :=
  calc ‖Φ (x', y') - Φ (x, y)‖
      ≤ ‖Φ (x', y') - Φ (x, y')‖ + ‖Φ (x, y') - Φ (x, y)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ B / (r * (R + r)) * (‖y'‖ * ‖x' - x‖) + B / (r * (R + r)) * (‖x‖ * ‖y' - y‖) :=
        add_le_add (h.norm_sub_le_left hr hx hx' hy') (h.swap.norm_sub_le_left hr hy hy' hx)
    _ = _ := (mul_add ..).symm

end IsProductDefect

end Complex
