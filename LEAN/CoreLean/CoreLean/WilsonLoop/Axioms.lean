module

public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.MainTheorem
public import CoreLean.WilsonLoop.NegativeControl
public import CoreLean.WilsonLoop.Sanity.Gauge
public import CoreLean.WilsonLoop.Sanity.Limit
public import CoreLean.WilsonLoop.Sanity.Measure
public import CoreLean.WilsonLoop.Sanity.Square
public import CoreLean.WilsonLoop.Sanity.SpecialUnitary

@[expose] public section

/-!
# Axioms used

The RG construction and the results derived from it depend on `sorryAx`. The statement
checks are proved from the three standard axioms of Lean and Mathlib.
Each `#guard_msgs` below fails the build if the list of axioms of
the declaration changes.
-/

/--
info: 'CoreLean.WilsonLoop.boundAndLimit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundAndLimit

/--
info: 'CoreLean.WilsonLoop.blockingConstant_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockingConstant_four

/--
info: 'CoreLean.WilsonLoop.monotoneOn_blockingThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.monotoneOn_blockingThreshold

/--
info: 'CoreLean.WilsonLoop.blockingConstant_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockingConstant_pos

/--
info: 'CoreLean.WilsonLoop.two_pow_le_blockingThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.two_pow_le_blockingThreshold

/--
info: 'CoreLean.WilsonLoop.trivialCoupling_zpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.trivialCoupling_zpow

/--
info: 'CoreLean.WilsonLoop.logKappa_growingCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.logKappa_growingCoefficients

/--
info: 'CoreLean.WilsonLoop.norm_renormExpect_growing_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_renormExpect_growing_le

/--
info: 'CoreLean.WilsonLoop.le_list_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_list_prod

/--
info: 'CoreLean.WilsonLoop.RGConstruction.normalisation_eq_kappa' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.normalisation_eq_kappa

/--
info: 'CoreLean.WilsonLoop.existentialBoundAndLimit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.existentialBoundAndLimit

/--
info: 'CoreLean.WilsonLoop.boundAndLimit_specialUnitary' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundAndLimit_specialUnitary

/--
info: 'CoreLean.WilsonLoop.existentialBoundAndLimit_specialUnitary' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.existentialBoundAndLimit_specialUnitary

/-- info: 'CoreLean.WilsonLoop.boundOnly_trivial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundOnly_trivial

/--
info: 'CoreLean.WilsonLoop.ExistentialBoundAndLimit.boundOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ExistentialBoundAndLimit.boundOnly

/--
info: 'CoreLean.WilsonLoop.Ensemble.observable_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.observable_gauge

/--
info: 'CoreLean.WilsonLoop.Loop.character_hol_rotate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.character_hol_rotate

/--
info: 'CoreLean.WilsonLoop.MainBound.exists_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MainBound.exists_limit

/--
info: 'CoreLean.WilsonLoop.isProbabilityMeasure_haarField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isProbabilityMeasure_haarField

/--
info: 'CoreLean.WilsonLoop.Irrep.IsDifferential.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Irrep.IsDifferential.unique

/--
info: 'CoreLean.WilsonLoop.unitSquare_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitSquare_separation

/--
info: 'CoreLean.WilsonLoop.unitSquare_isolationRatio' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitSquare_isolationRatio

/--
info: 'CoreLean.WilsonLoop.unitSquare_chordArcLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitSquare_chordArcLE
