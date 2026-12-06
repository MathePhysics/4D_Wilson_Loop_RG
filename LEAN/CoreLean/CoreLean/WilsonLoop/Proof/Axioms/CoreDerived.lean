import CoreLean.WilsonLoop.Core.CubeSystemSeqDom

/-!
# Axiom guards: CoreDerived

The guards of the condition (iv) of `def:pair-space` on the derived minimisers
(`def:derived-minimiser`):

* the torus of a cube system as upstream's sequence of domains (`Core/CubeSystemSeqDom.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.CubeSystemSeqDom` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_L

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_k

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_mT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_mT

/--
info: 'CoreLean.WilsonLoop.CubeSystem.seqDom_mM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.seqDom_mM

/--
info: 'CoreLean.WilsonLoop.CubeSystem.size_eq_N0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.size_eq_N0

/--
info: 'CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.fineSet_toTorus

/--
info: 'CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.eqOn_bondsOf_cast
