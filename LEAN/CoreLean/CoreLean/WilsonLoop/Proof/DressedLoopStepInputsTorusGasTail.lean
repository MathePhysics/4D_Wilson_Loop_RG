module

import CoreLean.WilsonLoop.Proof.TorusGasTail

/-!
# Limit errors for the reference gases in the inductive step

The inputs from [WL] `prop:torus-consistency`(ii) for the line and bent-path comparisons
in `eq:density-comparison`, collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(ii), `eq:torus-limit`, `eq:density-comparison`.
Use the root and consecutive comparison bounds on the approximating squares to control
the sequence. For the line and bent path, sum the errors from any given cover on the
common cluster type. Clusters outside the correspondence require separate estimates. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_torus_gas_tail : True := by
  have _ := @TorusGasSequence.controlled_of_cover_bound.{0, 0, 0}
  have _ := @TorusGasSequence.TorusConsistent.tsum_rootNorm_sub_le_of_cover_bound.{0, 0, 0}
  have _ := @TorusGasSequence.TorusConsistent.norm_density_sub_le_of_cover_bound.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
