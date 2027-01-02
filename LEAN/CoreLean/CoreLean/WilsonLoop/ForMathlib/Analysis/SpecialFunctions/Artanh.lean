module

public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The inverse hyperbolic tangent: addition formula and a linear bound

`artanh x + artanh y = artanh ((x + y) / (1 + x * y))` on `(-1, 1)`, and `artanh x ≤ 2 * x` on
`[0, 1/2]`.  The first turns the inequality of Schwarz and Pick into a triangle inequality, the
second sums it along a chain of maps (Supplement, the paragraph before `eq:boundary-radius`).

Mathlib candidates, for `Mathlib/Analysis/SpecialFunctions/Artanh.lean`.
-/

public section

open Set

namespace Real

variable {x y : ℝ}

/-- **The addition formula for `artanh`** on `(-1, 1)`. -/
theorem artanh_add_artanh (hx : x ∈ Ioo (-1) 1) (hy : y ∈ Ioo (-1) 1) :
    artanh x + artanh y = artanh ((x + y) / (1 + x * y)) := by
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  have hxy : 0 < 1 + x * y := by nlinarith
  have hmem : (x + y) / (1 + x * y) ∈ Icc (-1) 1 :=
    ⟨by rw [le_div_iff₀ hxy]; nlinarith, by rw [div_le_iff₀ hxy]; nlinarith⟩
  have hx' : 0 < (1 + x) / (1 - x) := div_pos (by linarith) (by linarith)
  have hy' : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have hquot : (1 + (x + y) / (1 + x * y)) / (1 - (x + y) / (1 + x * y)) =
      (1 + x) / (1 - x) * ((1 + y) / (1 - y)) := by
    have h₁ : 1 + (x + y) / (1 + x * y) = (1 + x) * (1 + y) / (1 + x * y) := by
      field_simp
      ring
    have h₂ : 1 - (x + y) / (1 + x * y) = (1 - x) * (1 - y) / (1 + x * y) := by
      field_simp
      ring
    rw [h₁, h₂, div_div_div_cancel_right₀ hxy.ne', mul_div_mul_comm]
  rw [artanh_eq_half_log ⟨hx₁.le, hx₂.le⟩, artanh_eq_half_log ⟨hy₁.le, hy₂.le⟩,
    artanh_eq_half_log hmem, hquot, log_mul hx'.ne' hy'.ne', mul_add]

/-- `artanh x ≤ x / (1 - x)` for `0 ≤ x < 1`, from `log u ≤ u - 1`. -/
theorem artanh_le_div_one_sub (hx₀ : 0 ≤ x) (hx₁ : x < 1) : artanh x ≤ x / (1 - x) := by
  have h : 0 < 1 - x := by linarith
  have hlog := log_le_sub_one_of_pos (show 0 < (1 + x) / (1 - x) by positivity)
  have hsub : (1 + x) / (1 - x) - 1 = 2 * (x / (1 - x)) := by
    field_simp
    ring
  rw [artanh_eq_half_log ⟨by linarith, hx₁.le⟩]
  linarith

/-- `artanh x ≤ 2 * x` for `0 ≤ x ≤ 1/2`. -/
theorem artanh_le_two_mul (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) : artanh x ≤ 2 * x := by
  refine (artanh_le_div_one_sub hx₀ (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Real
