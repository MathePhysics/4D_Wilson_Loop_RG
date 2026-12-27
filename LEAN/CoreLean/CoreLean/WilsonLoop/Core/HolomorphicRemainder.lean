module

public import CoreLean.HolomorphicEstimates

/-!
# Variation of the quadratic Taylor tail on a product of balls

## Main definitions

* `CoreLean.WilsonLoop.quadraticTail` is the part of a map of two variables of order at least
  two in its second variable.

## Main statements

* `CoreLean.WilsonLoop.norm_quadraticTail_sub_le` bounds its variation in the first variable.
  This is the estimate of Core `cor:label-data-orders`(ii) with two arbitrary radii and two
  points of the first half ball.

## Implementation notes

Subtract the value at zero in the second variable.  The resulting map has norm at most
`2 S` and its derivative in that variable is unchanged.  Upstream's
`CoreLean.RelativeAverage.remainder_lip` then gives the factor `8`.

## References

* Core, `cor:label-data-orders`(ii), `lem:holomorphic-estimates`(iv).
-/

@[expose] public section

open Metric

noncomputable section

namespace CoreLean.WilsonLoop

variable {E F H : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The terms of order at least two in `x`**, denoted by `Φ_{≥2}(c; x)` in Core
`cor:label-data-orders`(ii). -/
def quadraticTail (Φ : E × F → H) (c : E) (x : F) : H :=
  Φ (c, x) - Φ (c, 0) - fderiv ℂ (fun y ↦ Φ (c, y)) 0 x

@[simp] theorem quadraticTail_zero (Φ : E × F → H) (c : E) : quadraticTail Φ c 0 = 0 := by
  simp [quadraticTail]

variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Variation of the quadratic tail** (Core, `cor:label-data-orders`(ii)).  For a holomorphic
map on a product of open balls with oscillation from its central value at most `S`, the variation
on the first half ball is Lipschitz with constant `8 S (‖x‖ / r)² / R`.  This holds on the entire
second ball, for maps with values in any complex normed space. -/
theorem norm_quadraticTail_sub_le {Φ : E × F → H} {R r S : ℝ}
    (hR : 0 < R) (hr : 0 < r)
    (hΦ : DifferentiableOn ℂ Φ (ball 0 R ×ˢ ball 0 r))
    (hS : ∀ p ∈ ball 0 R ×ˢ ball 0 r, ‖Φ p - Φ 0‖ ≤ S)
    {c d : E} (hc : ‖c‖ ≤ R / 2) (hd : ‖d‖ ≤ R / 2) {x : F} (hx : ‖x‖ < r) :
    ‖quadraticTail Φ c x - quadraticTail Φ d x‖ ≤
      8 * S * (‖x‖ / r) ^ 2 * ‖c - d‖ / R := by
  have hz : (0 : F) ∈ ball 0 r := mem_ball_self hr
  have hsub : DifferentiableOn ℂ (fun p : E × F ↦ Φ p - Φ (p.1, 0)) (ball 0 R ×ˢ ball 0 r) :=
    hΦ.sub (hΦ.comp (differentiableOn_fst.prodMk (differentiableOn_const 0))
      fun _ hp ↦ ⟨hp.1, hz⟩)
  have hbound (a : E) (ha : a ∈ ball 0 R) (y : F) (hy : y ∈ ball 0 r) :
      ‖Φ (a, y) - Φ (a, 0)‖ ≤ 2 * S := by
    rw [← sub_sub_sub_cancel_right _ _ (Φ 0), two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hS _ ⟨ha, hy⟩) (hS _ ⟨ha, hz⟩))
  have h := RelativeAverage.remainder_lip hR hr hsub hbound (fun _ ↦ sub_self _)
    hc hd (mem_ball_zero_iff.2 hx)
  simp only [fderiv_sub_const] at h
  exact h.trans_eq (by ring)

end CoreLean.WilsonLoop
