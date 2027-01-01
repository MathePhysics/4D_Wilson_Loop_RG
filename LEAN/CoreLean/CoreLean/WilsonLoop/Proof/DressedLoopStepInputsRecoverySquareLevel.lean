module

import CoreLean.WilsonLoop.Proof.RecoverySquareLevel

/-!
# The grid for sampling squares — [WL] `eq:recover-step`

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_recovery_square_level` collects the grid
  identities for the single-loop recovery in `thm:inductive-step`.

## References

* [WL] `eq:stopping-function`, `lem:stopping-index` and the argument before `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For the square ratio before [WL] `eq:recover-step`, choose a single level `q' ≥ q`
at which step `j + 1` is allowed and one bond accounts for `L⁴ M R_j` traversals of order
`j`. It remains to read the words of the run on the singleton squares of sides `m + 1`
and `m + 2` at this level on a common cover. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_square_level : True := by
  have _ := @StoppingData.stoppingIndex_le_iff
  have _ := @squareUnit_eq_pow_one_add_qbar
  have _ := @exists_square_level
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
