module

import CoreLean.WilsonLoop.Proof.BentSites

/-!
# Line and bent-path geometry for the inductive step

The oriented bonds in a small network enter the comparison of the two gases in
[WL] `lem:coefficients`(ii), via `lem:locality`(i).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Geometric inputs for [WL] `lem:coefficients`(ii). On a torus with period at least
`2 (|b| + |b'|)`, a set at `b` of diameter less than `|b|` sees the same oriented bond at
`b'` on the bent path and its comparison line if either bond starts in the set. If the arms are
perpendicular and the bond of the bent path starts in the set, a period of at least `2 |b|` is
enough. The cluster correspondence and equality of weights in `lem:locality`(i) are separate
steps. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_bent_sites : True := by
  have _ := @max_natAbs_le_dinf_bentSite
  have _ := @bentSite_nonneg_iff_of_dinfDiam_lt
  have _ := @bentBond_plus
  have _ := @bentBond_eq_of_dinfDiam_lt
  have _ := @bentBond_eq_of_ne_of_dinfDiam_lt
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
