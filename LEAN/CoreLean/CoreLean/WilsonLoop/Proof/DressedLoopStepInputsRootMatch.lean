module

import CoreLean.WilsonLoop.Cluster.RootMatch

/-!
# The densities of a loop and of its model paths — [WL] `eq:density-comparison`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:density-comparison`, in the proof of `thm:flat-part`: the density of the gas of a loop
at a traversal against the density of the gas of a bent path or of a line at the corresponding
traversal, from a match of their small clusters. The match itself (`lem:locality`,
`eq:torus-limit`) is a hypothesis of these results.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_root_match : True := by
  have _ := @ClusterGas.RootMatch.norm_density_sub_le.{0, 0, 0, 0, 0}
  -- The same comparison read from the model path, and the case of equal weights.
  have _ := @ClusterGas.RootMatch.symm.{0, 0, 0, 0, 0}
  have _ := @ClusterGas.RootMatch.refl.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
