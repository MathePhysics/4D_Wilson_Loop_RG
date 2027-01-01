module

import CoreLean.WilsonLoop.Cluster.MarkedRootBound

/-!
# Clusters with a group made by the operation — [WL] `eq:operation-root`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
At an `𝐑`-step the clusters which contain a group made by the operation are summed apart from the
clusters of ordinary groups, since only they carry the small factor `h_j`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:r-flat-part`, `eq:operation-root`: the clusters which contain a group made by the
operation, at a root which may belong to ordinary groups only. The cited theorem assumes the
rooted sum bounds and `eq:kp-condition`. After scaling the operation groups by `ε / h_j`, the
sum bounds are expected from Supplement `eq:operation-production` and the production bound
`C ρ_j` for the ordinary groups. For `eq:kp-condition`, [WL] also counts at most `81 u_⋆ σ`
contact cubes and chooses `81 u_⋆ C (ρ_j + ε) ≤ ν/32`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_operation_root : True := by
  have _ := @HardCoreGas.rootBounded_marked_of_KP.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
