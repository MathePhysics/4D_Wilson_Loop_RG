module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.Algebra
public import CoreLean.Norms

@[expose] public section

/-!
# The normalised trace of a unitary matrix

The normalised trace `tr = N⁻¹ Tr` of the Core (`def:group`; upstream's `CoreLean.ntr`) of a
unitary matrix has modulus at most one: each diagonal entry of a unitary matrix has modulus at
most one (`Matrix.entry_norm_bound_of_unitary`).  Hence `re tr v ≤ 1` for every element `v` of the
gauge group, so that the terms `1 - re tr v` of the Wilson action and of the gauge-fixing function
(Core, `eq:gauge-fixing-function`) are nonnegative.

## Main statements

* `CoreLean.norm_ntr_le_one`: `|tr U| ≤ 1` for a unitary matrix `U`.
* `CoreLean.GaugeGroup.re_ntr_le_one`: `re tr v ≤ 1` for `v ∈ G`.
-/

open Matrix

namespace CoreLean

variable {N : ℕ}

/-- **The normalised trace of a unitary matrix has modulus at most one**: `|N⁻¹ Tr U| ≤ 1`, each
diagonal entry having modulus at most one.  For `N = 0` the normalised trace is `0`. -/
theorem norm_ntr_le_one {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ) :
    ‖ntr U‖ ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [ntr]
  have htr : ‖U.trace‖ ≤ N := (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun i _ ↦ entry_norm_bound_of_unitary hU i i).trans_eq (by simp)
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [ntr, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left htr (inv_nonneg.2 hN'.le)).trans_eq (inv_mul_cancel₀ hN'.ne')

/-- **`re tr v ≤ 1` for `v ∈ G`** (`norm_ntr_le_one`), the trace `tr` being normalised. -/
theorem GaugeGroup.re_ntr_le_one {G : GaugeGroup N} (v : G.carrier) :
    (ntr ((v : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_ntr_le_one (G.unitary v v.2))

end CoreLean
