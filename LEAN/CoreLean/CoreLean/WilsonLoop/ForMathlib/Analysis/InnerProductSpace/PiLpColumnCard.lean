module

public import Mathlib.Algebra.Order.Chebyshev
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumn

/-!
# The `ℓ¹` norm of an operator by its `ℓ²` norm

An operator `T` between the `ℓ²` functions on two finite sets `D` and `D'` has on the `ℓ¹`
functions at most the norm `|D'|^{1/2} ‖T‖`, by the inequality of Cauchy and Schwarz on `D'` and
`‖f‖₂ ≤ ‖f‖₁` on `D`.
-/

@[expose] public section

open Finset

namespace PiLp

variable {D D' V W : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup V] [NormedAddCommGroup W]

/-- The `ℓ¹` norm on a finite set is at most `|D|^{1/2}` times the `ℓ²` norm. -/
theorem norm_toLp_one_le_sqrt_card_mul (f : PiLp 2 fun _ : D ↦ V) :
    ‖(WithLp.toLp 1 f.ofLp : PiLp 1 fun _ : D ↦ V)‖ ≤ √(Fintype.card D) * ‖f‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun d ↦ ‖f d‖))

/-- The `ℓ²` norm on a finite set is at most the `ℓ¹` norm. -/
theorem norm_toLp_two_le_norm (f : PiLp 1 fun _ : D ↦ V) :
    ‖(WithLp.toLp 2 f.ofLp : PiLp 2 fun _ : D ↦ V)‖ ≤ ‖f‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.2 ⟨sum_nonneg fun _ _ ↦ norm_nonneg _,
    sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩

variable [InnerProductSpace ℂ V] [InnerProductSpace ℂ W]

/-- **The norm of an operator on the `ℓ¹` functions is at most `|D'|^{1/2}` times that on the `ℓ²`
functions.** -/
theorem norm_columnL_le_sqrt_card_mul (T : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :
    ‖columnL T‖ ≤ √(Fintype.card D') * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  calc ‖columnL T f‖ ≤ √(Fintype.card D') * ‖T (WithLp.toLp 2 f.ofLp)‖ :=
        norm_toLp_one_le_sqrt_card_mul (T (WithLp.toLp 2 f.ofLp))
    _ ≤ √(Fintype.card D') * (‖T‖ * ‖f‖) := by
        gcongr
        exact (T.le_opNorm _).trans (by gcongr; exact norm_toLp_two_le_norm f)
    _ = _ := (mul_assoc _ _ _).symm

end PiLp
