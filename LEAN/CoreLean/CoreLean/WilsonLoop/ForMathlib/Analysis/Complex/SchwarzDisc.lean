module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville

/-!
# The lemma of Schwarz on a disc of radius `R / x`, including `x = 0`

A function `f` which vanishes at the origin, is complex differentiable at the points `z` with
`‖z‖ x < R` and bounded by `S` there, satisfies `‖f w‖ ≤ (x / R) S ‖w‖` at these points.  For
`x > 0` this is the lemma of Schwarz on the ball of radius `R / x`; for `x = 0` the function is
entire and bounded, hence zero by Liouville's theorem, which is the limit `R / x → ∞` of the
same estimate.

## Main statements

* `Complex.norm_le_div_mul_mul_norm_of_forall_norm_mul_lt`: the estimate above.
* `Complex.norm_le_div_mul_of_exists_eq_zero_of_norm_mul_lt`: the form in which [WL] uses it:
  a vector `y` with `‖y‖ ≤ S`, which for `x < R` is the value at `1` (in norm) of such a function,
  has `‖y‖ ≤ (x / R) S`; for `x ≥ R` the bound `S` already gives it.

## References

* [WL] `prop:new-deviation` (the proof, "The trivial case" and "The gauge and the function").
-/

@[expose] public section

open Metric Set

namespace Complex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {x R S : ℝ}

/-- **The lemma of Schwarz on the disc of radius `R / x`**: if `f` vanishes at `0` and is complex
differentiable and bounded by `S` at the points `z` with `‖z‖ x < R`, then
`‖f w‖ ≤ (x / R) S ‖w‖` at each of these points.  For `x = 0` the function is entire and bounded,
hence zero (Liouville's theorem). -/
theorem norm_le_div_mul_mul_norm_of_forall_norm_mul_lt (hx : 0 ≤ x) (hR : 0 < R) (h0 : f 0 = 0)
    (hf : ∀ z, ‖z‖ * x < R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ S) {w : E} (hw : ‖w‖ * x < R) :
    ‖f w‖ ≤ x / R * S * ‖w‖ := by
  rcases hx.eq_or_lt with rfl | hx
  · have hz (z : E) : ‖z‖ * 0 < R := by rwa [mul_zero]
    have hd : Differentiable ℂ f := fun z ↦ (hf z (hz z)).1
    have hb : Bornology.IsBounded (range f) :=
      isBounded_iff_forall_norm_le.2 ⟨S, forall_mem_range.2 fun z ↦ (hf z (hz z)).2⟩
    rw [hd.apply_eq_apply_of_bounded hb w 0, h0]
    simp
  have hball (z : E) (hz : z ∈ ball 0 (R / x)) : ‖z‖ * x < R :=
    (lt_div_iff₀ hx).1 (mem_ball_zero_iff.1 hz)
  have hw' : w ∈ ball (0 : E) (R / x) := mem_ball_zero_iff.2 ((lt_div_iff₀ hx).2 hw)
  have := norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall (R₂ := S)
    (fun z hz ↦ (hf z (hball z hz)).1.differentiableWithinAt)
    (fun z hz ↦ by simpa only [h0, sub_zero] using (hf z (hball z hz)).2)
    (ball_subset_closedBall hw') (by simpa only [h0, sub_zero] using (hf w hw).2)
  rw [h0, sub_zero, sub_zero, div_div_eq_mul_div] at this
  exact this.trans_eq (by ring)

/-- **The lemma of Schwarz at `1`, with the trivial case** ([WL] `prop:new-deviation`, the
proof): let `0 ≤ x`, `0 < R` and `‖y‖ ≤ S`, and suppose that for `x < R` there is a function
`f : ℂ → F` with `f 0 = 0` and `‖f 1‖ = ‖y‖` which is complex differentiable and bounded by `S` at
the points `z` with `‖z‖ x < R`.  Then `‖y‖ ≤ (x / R) S`. -/
theorem norm_le_div_mul_of_exists_eq_zero_of_norm_mul_lt {V : Type*} [SeminormedAddGroup V]
    {y : V} (hx : 0 ≤ x) (hR : 0 < R) (hy : ‖y‖ ≤ S)
    (hf : x < R → ∃ f : ℂ → F, f 0 = 0 ∧ ‖f 1‖ = ‖y‖ ∧
      ∀ z : ℂ, ‖z‖ * x < R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ S) :
    ‖y‖ ≤ x / R * S := by
  rcases lt_or_ge x R with hxR | hxR
  · obtain ⟨f, h0, h1, hf⟩ := hf hxR
    rw [← h1]
    simpa using norm_le_div_mul_mul_norm_of_forall_norm_mul_lt hx hR h0 hf
      (w := (1 : ℂ)) (by simpa using hxR)
  · exact hy.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hy) ((one_le_div hR).2 hxR))

end Complex
