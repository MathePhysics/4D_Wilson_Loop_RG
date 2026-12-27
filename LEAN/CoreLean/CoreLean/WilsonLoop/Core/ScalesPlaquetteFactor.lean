module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# The factor `(a₀/a_n)²` of the bounds on plaquettes

The Core states its bounds on the plaquettes of a fine field at the scale `n` in the form
`|U(∂p) - 1| ≤ β (a₀/a_n)²` (`def:regular-fields`(i), `prop:regular-averages`,
`prop:history-regular`(ii)), and reads them in the units of the scale `n` as
`(a_n/a₀)² |U(∂p) - 1| ≤ β`, with `(a₀/a_n)² = L^{-2n}` (`Scales.spacing_zero_div_sq_mul_pow`).
This file gives the conversions between the two forms.

## Main statements

* `CoreLean.WilsonLoop.Scales.le_mul_spacing_zero_div_sq_iff`:
  `x ≤ β (a₀/a_n)² ↔ (L²)ⁿ x ≤ β`, and `le_mul_spacing_zero_div_sq_iff'` with `(Lⁿ)²`.
* `CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_eq_inv`: `(a₀/a_n)² = ((L²)ⁿ)⁻¹`.
* `CoreLean.WilsonLoop.Scales.mul_spacing_zero_div_sq_mul_pow`: `β (a₀/a_n)² (L²)ⁿ = β`.
* `CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_eq_pow_mul`: the factors of two scales,
  `(a₀/a_j)² = L^{-2(j-i)} (a₀/a_i)²`.

## Implementation notes

The lemmas belong next to `Scales.spacing_zero_div_sq_mul_pow` in `Core/Scales.lean`; they are in
a file of their own to spare the dependents of that file, upstream's among them, a rebuild.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:regular-fields`(i),
  `prop:regular-averages`, `prop:history-regular`(ii).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

namespace Scales

variable (S : Scales)

/-- `(a₀/a_n)² = L^{-2n}`, as the inverse of `(L²)ⁿ`. -/
theorem spacing_zero_div_sq_eq_inv (n : ℕ) :
    (S.spacing 0 / S.spacing n) ^ 2 = (((S.L : ℝ) ^ 2) ^ n)⁻¹ :=
  eq_inv_of_mul_eq_one_left (S.spacing_zero_div_sq_mul_pow n)

/-- `β (a₀/a_n)² (L²)ⁿ = β`: a bound `β (a₀/a_n)²` at the scale `n` is `β` in its units. -/
theorem mul_spacing_zero_div_sq_mul_pow (β : ℝ) (n : ℕ) :
    β * (S.spacing 0 / S.spacing n) ^ 2 * ((S.L : ℝ) ^ 2) ^ n = β := by
  rw [mul_assoc, S.spacing_zero_div_sq_mul_pow, mul_one]

/-- **A bound `β (a₀/a_n)²` is the bound `β` in the units of the scale `n`**:
`x ≤ β (a₀/a_n)² ↔ (L²)ⁿ x ≤ β`. -/
theorem le_mul_spacing_zero_div_sq_iff {x β : ℝ} (n : ℕ) :
    x ≤ β * (S.spacing 0 / S.spacing n) ^ 2 ↔ ((S.L : ℝ) ^ 2) ^ n * x ≤ β := by
  have hL : (0 : ℝ) < ((S.L : ℝ) ^ 2) ^ n := by
    have : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
    positivity
  rw [S.spacing_zero_div_sq_eq_inv, ← div_eq_mul_inv, le_div_iff₀ hL, mul_comm]

/-- **A bound `β (a₀/a_n)²` is the bound `β` in the units of the scale `n`**, with the factor
`(a_n/a₀)² = (Lⁿ)²` of `A_n(U)` (Core `prop:history-regular`(ii)):
`x ≤ β (a₀/a_n)² ↔ (Lⁿ)² x ≤ β`. -/
theorem le_mul_spacing_zero_div_sq_iff' {x β : ℝ} (n : ℕ) :
    x ≤ β * (S.spacing 0 / S.spacing n) ^ 2 ↔ ((S.L : ℝ) ^ n) ^ 2 * x ≤ β := by
  rw [S.le_mul_spacing_zero_div_sq_iff, pow_right_comm]

/-- **The scale factor of the plaquettes between two orders**: `(a₀/a_j)² = L^{-2(j-i)} (a₀/a_i)²`
for `i ≤ j` (Core, `def:regular-fields`(i)). -/
theorem spacing_zero_div_sq_eq_pow_mul {i j : ℕ} (hij : i ≤ j) :
    (S.spacing 0 / S.spacing j) ^ 2 =
      (((S.L : ℝ) ^ 2)⁻¹) ^ (j - i) * (S.spacing 0 / S.spacing i) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [S.spacing_zero_div_sq_eq_inv, S.spacing_zero_div_sq_eq_inv, Nat.add_sub_cancel_left,
    pow_add, mul_inv, inv_pow, mul_comm]

end Scales

end WilsonLoop

end CoreLean
