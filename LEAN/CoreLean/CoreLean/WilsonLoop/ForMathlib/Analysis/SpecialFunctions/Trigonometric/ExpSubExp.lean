module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.LinearCombination

/-!
# The difference of two exponentials as a sine

The sum-to-product formula for the exponential on the imaginary axis:

`e^{ix} - e^{iy} = 2i e^{i(x + y)/2} sin((x - y)/2)`

(`Complex.exp_mul_I_sub_exp_mul_I`), for all complex `x`, `y`.  For real `x`, `y` it writes the
difference of two phases as a phase times a real number; it is how the lattice vertices of the
one-loop bubbles become sines in their midpoint phases.

## Main statements

* `Complex.exp_mul_I_sub_exp_mul_I`: `e^{ix} - e^{iy} = 2i e^{i(x + y)/2} sin((x - y)/2)`.
-/

@[expose] public section

namespace Complex

/-- **The difference of two exponentials on the imaginary axis**:
`e^{ix} - e^{iy} = 2i e^{i(x + y)/2} sin((x - y)/2)`, from `2 sin z = (e^{-iz} - e^{iz}) i`
(`Complex.two_sin`). -/
theorem exp_mul_I_sub_exp_mul_I (x y : ℂ) :
    exp (x * I) - exp (y * I) = 2 * I * exp ((x + y) / 2 * I) * sin ((x - y) / 2) := by
  have h := two_sin ((x - y) / 2)
  have hx : exp (x * I) = exp ((x + y) / 2 * I) * exp ((x - y) / 2 * I) := by
    rw [← exp_add]
    ring_nf
  have hy : exp (y * I) = exp ((x + y) / 2 * I) * exp (-((x - y) / 2) * I) := by
    rw [← exp_add]
    ring_nf
  rw [hx, hy]
  linear_combination (-(I * exp ((x + y) / 2 * I))) * h -
    exp ((x + y) / 2 * I) * (exp (-((x - y) / 2) * I) - exp ((x - y) / 2 * I)) * I_sq

end Complex
