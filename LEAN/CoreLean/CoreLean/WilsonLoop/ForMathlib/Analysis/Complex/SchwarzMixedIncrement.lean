module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzLipschitz

/-!
# The mixed increment of a bounded holomorphic function of two variables

Let `T(x, w)` be holomorphic for `x` in a ball of the radius `R + r` about `o` and `w` in a ball of
the radius `s` about `b`, with values within `M` of a fixed `v`.  The increment of `T` in the first
variable between two points `x, y` of the closed ball of the radius `R` changes, when the second
variable moves from `b` to `z`, by at most `(2M / (r s)) ‖z - b‖ ‖y - x‖`: apply
`Complex.norm_sub_le_of_eq_zero_snd` to `T(u, w) - T(u, b)`, which vanishes for `w = b` and is
bounded by `2M`.  In particular, if `T(x, b) = T(y, b)`, then
`‖T(y, z) - T(x, z)‖ ≤ (2M / (r s)) ‖z - b‖ ‖y - x‖`: the equality is asked only at the two
evaluated points, not on the whole slice `w = b`.

This is the "mixed derivative bound" of the Supplement, the cancellation before
`eq:gauge-exp-change` (§ `sec:two-run-density-operation`): there `T(R, P)` is the mean transport of
the reconstructed field with reference `R` and fluctuation `P`, and `T(R, 0) = 1` holds at the two
axial references only.

## Main statements

* `Complex.norm_mixedIncrement_le`: the bound of the mixed increment.
* `Complex.norm_sub_le_of_eq_at_snd_zero`: the increment at `z` when the values at `w = 0` agree.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

public section

open Metric Set

namespace Complex

variable {E P F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The mixed increment.** If `T` is holomorphic on `ball o (R + r) ×ˢ ball b s` with values
within `M` of `v`, then for `x, y` in the closed ball of the radius `R` and `z ∈ ball b s`,
`‖(T(y, z) - T(x, z)) - (T(y, b) - T(x, b))‖ ≤ (2M / (r s)) ‖z - b‖ ‖y - x‖`
(Supplement, the mixed derivative bound before `eq:gauge-exp-change`). -/
theorem norm_mixedIncrement_le {T : E × P → F} {o : E} {b : P} {v : F} {R r s M : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hT : DifferentiableOn ℂ T (ball o (R + r) ×ˢ ball b s))
    (hM : ∀ u ∈ ball o (R + r) ×ˢ ball b s, ‖T u - v‖ ≤ M) {x y : E} {z : P}
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ ball b s) :
    ‖(T (y, z) - T (x, z)) - (T (y, b) - T (x, b))‖ ≤
      2 * M / (r * s) * ‖z - b‖ * ‖y - x‖ := by
  have hb : b ∈ ball b s := mem_ball_self hs
  -- the increment `T(u, w) - T(u, b)` in the second variable vanishes at `w = b`
  have hf : DifferentiableOn ℂ (fun u : E × P ↦ T u - T (u.1, b)) (ball o (R + r) ×ˢ ball b s) :=
    hT.sub (hT.comp (differentiable_fst.prodMk (differentiable_const b)).differentiableOn
      fun u hu ↦ ⟨hu.1, hb⟩)
  have hB : ∀ u ∈ ball o (R + r) ×ˢ ball b s, ‖T u - T (u.1, b)‖ ≤ 2 * M := fun u hu ↦
    calc ‖T u - T (u.1, b)‖ = ‖(T u - v) - (T (u.1, b) - v)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ M + M := (norm_sub_le _ _).trans (add_le_add (hM u hu) (hM _ ⟨hu.1, hb⟩))
      _ = 2 * M := (two_mul M).symm
  rw [sub_sub_sub_comm]
  exact norm_sub_le_of_eq_zero_snd hr hf hB (fun _ _ ↦ sub_self _) hx hy hz

/-- **The increment at two points which agree at `w = 0`.** If `T` is holomorphic on
`ball o (R + r) ×ˢ ball 0 s` with values within `M` of `v`, and `T(x, 0) = T(y, 0)` for two points
`x, y` of the closed ball of the radius `R`, then `‖T(y, z) - T(x, z)‖ ≤ (2M / (r s)) ‖z‖ ‖y - x‖`
(Supplement, the cancellation before `eq:gauge-exp-change`, with `T(R, 0) = 1` at the two axial
references). -/
theorem norm_sub_le_of_eq_at_snd_zero {T : E × P → F} {o : E} {v : F} {R r s M : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hT : DifferentiableOn ℂ T (ball o (R + r) ×ˢ ball 0 s))
    (hM : ∀ u ∈ ball o (R + r) ×ˢ ball (0 : P) s, ‖T u - v‖ ≤ M) {x y : E} {z : P}
    (hx : x ∈ closedBall o R) (hy : y ∈ closedBall o R) (hz : z ∈ ball (0 : P) s)
    (heq : T (x, 0) = T (y, 0)) :
    ‖T (y, z) - T (x, z)‖ ≤ 2 * M / (r * s) * ‖z‖ * ‖y - x‖ := by
  simpa [heq] using norm_mixedIncrement_le hr hs hT hM hx hy hz

end Complex
