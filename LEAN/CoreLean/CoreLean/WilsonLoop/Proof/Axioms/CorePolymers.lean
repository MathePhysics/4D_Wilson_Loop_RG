import CoreLean.WilsonLoop.Core.PolymerExpansion

/-!
# Axiom guards: the polymer expansion

The results on the polymer sum and its logarithm on the grids of cubes of the Core (`def:polymers`,
`eq:polymer-sum`, `eq:polymer-logarithm`, `thm:polymer-logarithm`), with the holomorphy in
parameters of a complex normed space.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.PolymerExpansion` -/

/--
info: 'CoreLean.TreeGraph.differentiableOn_polymer_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.differentiableOn_polymer_log

/--
info: 'CoreLean.WilsonLoop.Cubes.isConn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isConn_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerSum_eq_sum_sequences' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerSum_eq_sum_sequences

/--
info: 'CoreLean.WilsonLoop.Cubes.polymerLog_eq_zero_of_not_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.polymerLog_eq_zero_of_not_subset

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_eq_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_eq_of_continuousOn

/--
info: 'CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_holomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.polymer_logarithm_holomorphic
