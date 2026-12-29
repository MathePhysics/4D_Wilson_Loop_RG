module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix

/-!
# The unitary and special unitary groups of matrices are compact

## Main statements

* `Matrix.isCompact_unitaryGroup`, `Matrix.isCompact_specialUnitaryGroup`: `U(n)` and `SU(n)`
  over `ℝ` or `ℂ` are compact subsets of `Matrix n n 𝕜`, with the corresponding `CompactSpace`
  instances.

## Implementation notes

`U(n)` is closed (`isClosed_unitary`), and the entries of a unitary matrix have norm at most `1`
(`Matrix.entry_norm_bound_of_unitary`), so `U(n)` lies in the compact set of matrices with entries
in the closed unit ball.  No norm on matrices is chosen.
-/

@[expose] public section

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- **The unitary group `U(n)` is compact.** -/
theorem isCompact_unitaryGroup : IsCompact (unitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  (isCompact_closedBall (0 : 𝕜) 1).matrix.of_isClosed_subset isClosed_unitary
    fun _ hU i j ↦ mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hU i j)

/-- The special unitary group `SU(n)` is closed: it is the set of unitary matrices of
determinant one. -/
theorem isClosed_specialUnitaryGroup :
    IsClosed (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isClosed_unitary.inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- **The special unitary group `SU(n)` is compact.** -/
theorem isCompact_specialUnitaryGroup :
    IsCompact (specialUnitaryGroup n 𝕜 : Set (Matrix n n 𝕜)) :=
  isCompact_unitaryGroup.of_isClosed_subset isClosed_specialUnitaryGroup
    specialUnitaryGroup_le_unitaryGroup

instance : CompactSpace (unitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.1 isCompact_unitaryGroup

instance : CompactSpace (specialUnitaryGroup n 𝕜) :=
  isCompact_iff_compactSpace.1 isCompact_specialUnitaryGroup

end Matrix
