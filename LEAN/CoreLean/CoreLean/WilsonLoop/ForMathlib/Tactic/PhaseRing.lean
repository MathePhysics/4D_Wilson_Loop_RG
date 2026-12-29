module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.ExpIMul

/-!
# `phase_ring`: identities of trigonometric polynomials through the phases

The tactic `phase_ring` decides an identity between complex expressions built from real numbers
`x`, their halves `x / 2`, the phases `e^{ix} = exp (I * x)`, and the cosines and sines of real
numbers: the symbols of lattice operators at plane waves, and their vertices.

It writes the cosines and sines as phases (`Complex.cos_eq_exp_I_mul`,
`Complex.sin_eq_exp_I_mul`), the phases of sums and differences as products and quotients, the
phase of a real number as the square of the phase of its half (`Complex.exp_I_mul_ofReal_eq_sq`),
so that every phase is a power of the phase of a half; then `field_simp` clears the denominators
(the phases do not vanish) and `ring` decides the identity of polynomials, with `I² = -1`.

## Main declarations

* `phase_ring`.

## Implementation notes

The phases must have the form `exp (I * x)`, with the factor `I` on the left, as in the lattice
symbols of this library; the half of a real number `x` must appear as `↑x / 2` after `push_cast`.
-/

@[expose] public section

/-- Decides an identity of trigonometric polynomials of real numbers and their halves, through the
phases `exp (I * x)`: cosines and sines become phases, the phases of sums become products, the
phase of a real number becomes the square of the phase of its half, and `field_simp`, `ring`
decide the identity of Laurent polynomials in the phases of the halves, with `I² = -1`. -/
macro "phase_ring" : tactic => `(tactic| (
  push_cast
  simp only [Complex.cos_eq_exp_I_mul, Complex.sin_eq_exp_I_mul, add_div, sub_div, mul_add,
    mul_sub, mul_neg, neg_add, neg_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_neg,
    Complex.exp_I_mul_ofReal_eq_sq]
  field_simp <;> ring_nf <;> (try simp only [Complex.I_sq]) <;> ring1))
