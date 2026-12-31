module

public import CoreLean.WilsonLoop.Core.AvgLoopsLtIn
public import CoreLean.WilsonLoop.Core.RealUnitAverage
public import CoreLean.WilsonLoop.Core.UnitAverageBondBridge
public import CoreLean.WilsonLoop.Core.UnitLocalOperators

/-!
# The maps of the unit average at two log radii

Where the loops lie strictly inside both balls, the derivatives of Core
`def:unit-average` agree with their holomorphic versions. The lift, the projection
and the central factor of `eq:jacobian` only require this on the chosen bonds; for the
central derivative this is upstream's `unitQc_eq_of_avgLoopsLtAt`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L m : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {r r' : ℝ}
  {V : Config N (L * m)}

/-- The derivative in Core `def:unit-average`(i) agrees on the common open domain. -/
theorem unitQ_congr_radius (hL : Odd L) (h : V.AvgLoopsLtIn r L)
    (h' : V.AvgLoopsLtIn r' L) : unitQ r L V = unitQ r' L V := by
  refine ContinuousLinearMap.ext fun B ↦ funext fun μ ↦ funext fun y ↦ ?_
  rw [unitQ_apply_eq_Qpl hL (h μ y), unitQ_apply_eq_Qpl hL (h' μ y)]

section Loops

variable {cs : Finset (Fin 4 × Site m)} (hL : Odd L)
  (h : ∀ c ∈ cs, V.AvgLoopsLtAt r L c.1 c.2)
  (h' : ∀ c ∈ cs, V.AvgLoopsLtAt r' L c.1 c.2)

include hL h h'

/-- The central lift of Core `def:unit-average`(ii) agrees on the common open domain. -/
theorem unitH_congr_radius : unitH r L V cs = unitH r' L V cs := by
  refine ContinuousLinearMap.ext fun X ↦ ?_
  rw [unitH_apply_eq_sum_iotaC hL h, unitH_apply_eq_sum_iotaC hL h']

/-- The projection of Core `def:unit-average`(iii) only reads the loops at bonds in `cs`. -/
theorem unitProj_congr_radius : unitProj r L V cs = unitProj r' L V cs := by
  refine ContinuousLinearMap.ext fun B ↦ ?_
  rw [unitProj_apply, unitProj_apply, unitH_congr_radius hL h h']
  refine congrArg (B - ·) (unitH_congr fun c hc ↦ ?_)
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    unitQ_apply_eq_Qpl hL (h c hc), unitQ_apply_eq_Qpl hL (h' c hc)]

/-- The central determinant factor of Core `eq:jacobian` agrees at both radii. -/
theorem centralFactor_congr_radius (hG : G.LieInput) :
    centralFactor hG r L V cs = centralFactor hG r' L V cs := by
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  rw [unitQcLie, unitQcLie, unitQc_eq_of_avgLoopsLtAt hL (h c hc) (h' c hc)]

end Loops

end CoreLean.WilsonLoop
