module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Cosine and sine through the phases `exp (I * z)`

The cosine and the sine written with the phases `e^{iz} = exp (I * z)`, in the order of the
factors used by the lattice symbols (`Complex.exp (Complex.I * x)`), rather than the order
`exp (z * I)` of `Complex.cos` and `Complex.two_cos`:

`cos z = (e^{iz} + e^{-iz}) / 2`, `sin z = -i (e^{iz} - e^{-iz}) / 2`.

They turn a trigonometric identity into an identity of Laurent polynomials in the phases, which
`field_simp` and `ring` decide (the tactic `phase_ring`, `ForMathlib/Tactic/PhaseRing.lean`).

## Main statements

* `Complex.cos_eq_exp_I_mul`, `Complex.sin_eq_exp_I_mul`.
* `Complex.exp_I_mul_ofReal_eq_sq`: `e^{ix} = (e^{ix/2})²`, which brings the phases of the
  momenta and of the half momenta to the same variables.
-/

@[expose] public section

namespace Complex

/-- `cos z = (e^{iz} + e^{-iz}) / 2`, with the phases `exp (I * z)`. -/
theorem cos_eq_exp_I_mul (z : ℂ) : cos z = (exp (I * z) + exp (-(I * z))) / 2 := by
  rw [cos, neg_mul, mul_comm z]

/-- `sin z = -i (e^{iz} - e^{-iz}) / 2`, with the phases `exp (I * z)`. -/
theorem sin_eq_exp_I_mul (z : ℂ) : sin z = -(I * (exp (I * z) - exp (-(I * z)))) / 2 := by
  rw [sin, neg_mul, mul_comm z]
  ring

/-- `e^{ix} = (e^{ix/2})²`.  As a `simp` lemma after `push_cast` it does not loop: its right side
has the phase of `↑x / 2`, not of the cast of a real number. -/
theorem exp_I_mul_ofReal_eq_sq (x : ℝ) : exp (I * x) = exp (I * (x / 2)) ^ 2 := by
  rw [← exp_nat_mul]
  ring_nf

end Complex
