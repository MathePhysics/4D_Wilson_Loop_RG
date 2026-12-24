module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.Spectrum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Chord
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

@[expose] public section

/-!
# The spectral angles and the argument of a unitary near `1`

Let `u` be a unitary of a unital C⋆-algebra with `‖u - 1‖ ≤ 1`.  Every point `z` of its spectrum
lies on the unit circle, and within `‖u - 1‖` of `1` (`spectrum.norm_sub_one_le_norm_sub_one`, for
any element of a complete normed algebra), so that its angle is bounded by
`|arg z| ≤ (π/3) ‖u - 1‖` (`Complex.abs_arg_le_pi_div_three_mul_norm_sub_one`).  The argument
`arg u = Unitary.argSelfAdjoint u` of the continuous functional calculus, the principal logarithm
`log u = i arg u`, obeys the same bound, `‖arg u‖ ≤ (π/3) ‖u - 1‖`.  For matrices with the operator
norm (`Matrix.Norms.L2Operator`), the points of the spectrum are the eigenvalues `e^{iω_j}`,
`ω_j ∈ (-π, π]`, and these are the bounds `|ω_j| ≤ 1.05 h` and `‖X‖ ≤ 1.05 h` of [WL]
(`π/3 < 1.05`): the proof of `lem:near-one`, and the principal logarithm
`X_{a,b} = -i log U(L_{a,b})` of `sec:shape-term`.

## Main statements

* `Unitary.abs_arg_le_of_mem_spectrum`: `|arg z| ≤ (π/3) ‖u - 1‖` for `z ∈ σ(u)`, if
  `‖u - 1‖ ≤ 1`.
* `Unitary.norm_argSelfAdjoint_le_pi_div_three_mul`: `‖arg u‖ ≤ (π/3) ‖u - 1‖`, if
  `‖u - 1‖ ≤ 1`.

## Implementation notes

The bound on the spectrum is `spectrum.norm_sub_one_le_norm_sub_one`; the norm of
the argument is Mathlib's `Unitary.two_mul_one_sub_cos_norm_argSelfAdjoint`,
`2 (1 - cos ‖arg u‖) = ‖u - 1‖²`, which says that `‖u - 1‖` is the chord of the angle
`‖arg u‖ ∈ [0, π]`.  Both reduce to the scalar bound
`Real.abs_le_pi_div_three_mul_norm_exp_I_mul_ofReal_sub_one`.

A Mathlib candidate, for `Mathlib/Analysis/CStarAlgebra/Unitary/Connected.lean`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), proof of `lem:near-one`, and `sec:shape-term`.
-/

open Complex Real

namespace Unitary

variable {A : Type*} [CStarAlgebra A]

/-- **The spectral angles of a unitary near `1`** ([WL], proof of `lem:near-one`): if
`‖u - 1‖ ≤ 1`, every `z ∈ σ(u)` has `|arg z| ≤ (π/3) ‖u - 1‖`. -/
theorem abs_arg_le_of_mem_spectrum {u : A} (hu : u ∈ unitary A) (h : ‖u - 1‖ ≤ 1) {z : ℂ}
    (hz : z ∈ spectrum ℂ u) : |arg z| ≤ π / 3 * ‖u - 1‖ := by
  have : Nontrivial A := by
    by_contra hA
    rw [not_nontrivial_iff_subsingleton] at hA
    simp [spectrum.of_subsingleton] at hz
  have hz₁ := spectrum.norm_sub_one_le_norm_sub_one hz
  calc |arg z| ≤ π / 3 * ‖z - 1‖ :=
        abs_arg_le_pi_div_three_mul_norm_sub_one (spectrum.norm_eq_one_of_unitary hu hz)
          (hz₁.trans h)
    _ ≤ π / 3 * ‖u - 1‖ := by gcongr

/-- **The argument of a unitary near `1`** ([WL] `sec:shape-term`): if `‖u - 1‖ ≤ 1`, the
argument `arg u` of the continuous functional calculus (so that `log u = i arg u`) has
`‖arg u‖ ≤ (π/3) ‖u - 1‖`. -/
theorem norm_argSelfAdjoint_le_pi_div_three_mul (u : unitary A) (h : ‖(u - 1 : A)‖ ≤ 1) :
    ‖argSelfAdjoint u‖ ≤ π / 3 * ‖(u - 1 : A)‖ := by
  set θ := ‖argSelfAdjoint u‖
  have hθ : |θ| ≤ π := by rw [abs_norm]; exact norm_argSelfAdjoint_le_pi u
  have hchord : ‖cexp (I * θ) - 1‖ = ‖(u - 1 : A)‖ := by
    have h₁ : ‖cexp (I * θ)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I θ
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_one_sq_eq_of_norm_eq_one h₁,
      ← two_mul_one_sub_cos_norm_argSelfAdjoint (h.trans_lt one_lt_two), mul_comm I,
      exp_ofReal_mul_I_re]
  have := abs_le_pi_div_three_mul_norm_exp_I_mul_ofReal_sub_one hθ (hchord ▸ h)
  rwa [hchord, abs_norm] at this

end Unitary
