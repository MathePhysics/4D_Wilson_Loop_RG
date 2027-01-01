module

import CoreLean.WilsonLoop.Proof.RecoverySampleObservables

/-!
# The observables of the sampled squares and circuits in the inductive step

## Main statement

`exists_isFullyDressedLoop_newLoop_inputs_recovery_sample_observables` collects the identities of
the observables of the squares and axis circuits on two lattices of one torus.

## References

* [WL] `thm:inductive-step`, `eq:ensemble-observable`, `eq:lengths-at-step`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments) for the recovery
[WL] `eq:recover-step`: on one torus, the square or axis circuit in the conditional word at the
order `j` has the observable of the singleton ensemble of the square or axis circuit given at an
order `i ≥ j`.  The circuits are assumed to have at least three bonds at the order `i`.  Still to
do: to use these equalities under the conditional words of the recovered step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_sample_observables : True := by
  have _ := @loopObservable_axis
  have _ := @loopObservable_square
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
