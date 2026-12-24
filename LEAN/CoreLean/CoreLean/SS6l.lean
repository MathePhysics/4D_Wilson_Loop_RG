module

public import CoreLean.SS6k
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

/-! # `prop:space-stability`(ii), SS6l: the lemma of Schwarz

Proof of (ii), "The lemma of Schwarz": "The function `φ(λ) ≔ ℓ(P(Rλ) − P(0))/(2C_stε₁(a₀/a_m)²)` is holomorphic on the
unit disc, bounded by `1` there by `eq:stability-crude`, and vanishes at `0`; by the lemma of Schwarz,
`|φ(1/R)| ≤ 1/R`. Taking the supremum over `ℓ`, `|P(1) − P(0)| ≤ (2C_stε₁/R)(a₀/a_m)²` [...] The same argument with the
operator norm in the place of `|·|` gives `a_m³‖I(1) − I(0)‖ ≤ ½λ_mα₀`." A function holomorphic on the disc `|τ| < R`,
`R > 1`, with values of norm at most `b`, maps the disc into the closed ball of radius `2b` about its value at `0`, so
the lemma of Schwarz in the form `Complex.dist_le_div_mul_dist_of_mapsTo_ball` gives `‖f(1) − f(0)‖ ≤ 2b/R`
(`schwarz_diff`; no functionals `ℓ` are needed). For the Hilbert–Schmidt norm, `hs ≤ ‖·‖ ≤ √N hs` gives
`hs(f(1) − f(0)) ≤ 2√Nb/R` (`schwarz_hs`).
* `schwarz_diff`, `schwarz_hs`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The lemma of Schwarz for a bounded holomorphic function on the disc `|τ| < R`.** -/
theorem schwarz_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) {R b : ℝ} (hR : 1 < R)
    (hf : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ f τ) (hb : ∀ τ : ℂ, ‖τ‖ < R → ‖f τ‖ ≤ b) :
    ‖f 1 - f 0‖ ≤ 2 * b / R := by
  have hd : DifferentiableOn ℂ f (ball 0 R) := fun τ hτ =>
    (hf τ (mem_ball_zero_iff.1 hτ)).differentiableAt.differentiableWithinAt
  have h0 : ‖(0 : ℂ)‖ < R := by rw [norm_zero]; linarith
  have hmaps : MapsTo f (ball 0 R) (closedBall (f 0) (2 * b)) := fun τ hτ => by
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hb τ (mem_ball_zero_iff.1 hτ)
    have h2 := hb 0 h0
    have h3 := norm_sub_le (f τ) (f 0)
    linarith only [h1, h2, h3]
  have hz : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps hz
  rw [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h
  exact h

/-- **The lemma of Schwarz for the Hilbert–Schmidt norm.** -/
theorem schwarz_hs (f : ℂ → Mat) {R b : ℝ} (hR : 1 < R) (hf : ∀ τ : ℂ, ‖τ‖ < R → AnalyticAt ℂ f τ)
    (hb : ∀ τ : ℂ, ‖τ‖ < R → hs (f τ) ≤ b) : hs (f 1 - f 0) ≤ 2 * (Real.sqrt N * b) / R := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h := schwarz_diff f hR hf fun τ hτ =>
    (opNorm_le_sqrt_mul_hs (f τ)).trans (mul_le_mul_of_nonneg_left (hb τ hτ) hsq)
  exact (hs_le_opNorm hN _).trans h

end RetainedSmallField
end CoreLean

end
