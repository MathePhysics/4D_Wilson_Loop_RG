module

public import CoreLean.MomentumFibre
public import CoreLean.MomentumPhi

/-!
# The symbols of the differences under the shifts by `2πl`

## Main statements

* `MomentumSymbols.d1sym_shift`, `MomentumSymbols.Del0_shift`: upstream's symbols `∂¹` and `Δ₀`
  of the differences are invariant under the shifts of the lattice angles by `2πl`.

## Implementation notes

The periodicity on Euclidean momentum space is in `Core/MomentumPeriodicShift.lean`; it needs the
fibre symbols of the operators on the tori, which the bounds of the minimal symbol do not.

## References

Core `def:symbols`, Supplement `S-sec:symbols`.
-/

@[expose] public section

namespace CoreLean.MomentumSymbols

/-- `e^{i(x + 2πm)} = e^{ix}`. -/
theorem exp_I_mul_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) (μ : Fin 4) :
    Complex.exp (Complex.I * shift p l μ) = Complex.exp (Complex.I * p μ) := by
  rw [show Complex.I * (shift p l μ : ℂ) = Complex.I * p μ + l μ * (2 * Real.pi * Complex.I) by
    simp only [shift]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **`∂¹` is `2π`-periodic**: `∂¹(p + 2πl) = ∂¹(p)`. -/
@[simp]
theorem d1sym_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : d1sym (shift p l) = d1sym p := by
  funext μ
  simp only [d1sym, exp_I_mul_shift]

/-- **`Δ₀` is `2π`-periodic**: `Δ₀(p + 2πl) = Δ₀(p)`. -/
@[simp]
theorem Del0_shift (p : Fin 4 → ℝ) (l : Fin 4 → ℤ) : Del0 (shift p l) = Del0 p := by
  simp only [Del0, exp_I_mul_shift]

end CoreLean.MomentumSymbols
