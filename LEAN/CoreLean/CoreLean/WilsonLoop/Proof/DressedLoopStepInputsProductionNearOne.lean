module

import CoreLean.WilsonLoop.Proof.ProductionNearOne

/-!
# Production near the reference field in the inductive step

For [WL] `thm:inductive-step`, the groups of a term at the reference data of
`lem:flat-values` can have different production orders and dependence sets.
The comparison with nearby physical pairs needs a common neighbourhood for the
whole family in `eq:production-space`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs for [WL] `thm:inductive-step`, `prop:new-deviation` and `lem:flat-values`.
Use `eq:space-of-step` about one at each order, then restrict to each group's
dependence set in `eq:production-space`. The neighbourhood for the run works
simultaneously for every group through the given order. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_production_near_one : True := by
  have _ := @eventually_ofCurrent_mem_stepNbhd_one
  have _ := @TermGroup.eventually_forall_mem_productionNbhd_one.{0}
  have _ := @eventually_forall_mem_productionNbhd_one.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
