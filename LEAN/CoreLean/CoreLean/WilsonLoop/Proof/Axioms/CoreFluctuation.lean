import CoreLean.WilsonLoop.Core.CoordinateSetting

/-!
# Axiom guards: the fluctuation field of a step

The results on the fluctuation field of a step of the Core (`sec:fluctuation-field`): the
setting of the coordinates and the linearising transformation (`def:coordinate-setting`,
`prop:unit-linearising`).  The results resting on the parts of `lem:unit-average-bond` stated with
a `sorry` in `Core/UnitAverageEstimates.lean` record `sorryAx`.  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.CoordinateSetting` -/

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_starBonds

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.starBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.starBonds_subset

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_fine_or_mem_fixedBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_fine_or_mem_fixedBonds

/--
info: 'CoreLean.WilsonLoop.unitH_apply_of_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_of_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.unitH_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_congr

/--
info: 'CoreLean.WilsonLoop.unitC_sub_unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_sub_unitH_apply

/--
info: 'CoreLean.WilsonLoop.unitD_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitLinearising_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitLinearising_apply

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitQ_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitQ_apply_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_unitC' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le_unitFixedRadius' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le_unitFixedRadius

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_of_unitC' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_of_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.differentiableOn_unitD_apply' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.differentiableOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitH_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitH_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitQ_unitLinearising_add_unitC' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitQ_unitLinearising_add_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.injOn_unitLinearising' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.injOn_unitLinearising

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.exists_unitLinearising_eq' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.exists_unitLinearising_eq

