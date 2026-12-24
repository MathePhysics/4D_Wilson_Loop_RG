module

public import CoreLean.Norms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# The continuity of the normalised Hilbert–Schmidt norm

Upstream's `CoreLean.Norms` defines the normalised trace `ntr X = N⁻¹ tr X`, the square
`hs2 X = Re ntr (X* X)` and the normalised Hilbert–Schmidt norm `hs X = √(hs2 X)` of the
matrices.  This file proves that `hs2` and `hs` are continuous, as `fun_prop` lemmas.

## Implementation notes

Upstream proves the continuity of `hs` in a private lemma (`continuous_hs_matrix`), which the
results built on it cannot use.
-/

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The square `hs2 X = Re ntr (X* X)` of the normalised Hilbert–Schmidt norm is continuous. -/
@[fun_prop]
theorem continuous_hs2 : Continuous (hs2 : Mat → ℝ) := by
  have hm := ((continuous_id (X := Mat)).matrix_conjTranspose.matrix_mul
    (continuous_id (X := Mat))).matrix_trace
  unfold hs2 ntr
  exact Complex.continuous_re.comp (continuous_const.mul hm)

/-- The normalised Hilbert–Schmidt norm `hs X = √(hs2 X)` is continuous. -/
@[fun_prop]
theorem continuous_hs : Continuous (hs : Mat → ℝ) :=
  Real.continuous_sqrt.comp continuous_hs2

end CoreLean
