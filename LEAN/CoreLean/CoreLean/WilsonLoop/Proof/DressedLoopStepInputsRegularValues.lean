module

import CoreLean.WilsonLoop.Proof.CoreRunRegularValues

/-!
# The first regular family in the upper bound for a term

Inputs to [WL] `eq:term-majorant` from [WL] `thm:densities`(iii) and Core
`def:regular-terms`(iv), `eq:theorem-two`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- The covariance and first-family bounds used in [WL] `prop:large-field-weight`
for the density on the selected run. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_regular_values : True := by
  have _ := @Density.IsDensity.isCovariantFamily
  have _ := @exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
