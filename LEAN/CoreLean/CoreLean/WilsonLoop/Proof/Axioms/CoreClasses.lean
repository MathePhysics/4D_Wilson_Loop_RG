import CoreLean.WilsonLoop.Core.BoundaryGeometry
import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.LatticeTransport

/-!
# Axiom guards: CoreClasses

The guards of the classes of the terms of an effective action of the Core and of their
covariance: the transport of pairs along the symmetries of the lattice and the action of these
symmetries on the unions of cubes of a grid (`Core/LatticeTransport.lean`; Core
`def:grid-maps`(iii), `def:regular-terms`(v), (vi), `def:other-terms`(i)).  The guards are grouped
by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.BoundaryGeometry` -/

/--
info: 'CoreLean.WilsonLoop.CubeGrid.subset_unionSites_meeting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.subset_unionSites_meeting

/--
info: 'CoreLean.WilsonLoop.CubeGrid.meeting_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.meeting_mono

/--
info: 'CoreLean.WilsonLoop.CubeSystem.anchorConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.anchorConst_pos

/--
info: 'CoreLean.WilsonLoop.Label.enlargeIter_subset_boundarySupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.enlargeIter_subset_boundarySupport

/--
info: 'CoreLean.WilsonLoop.Label.boundaryFieldReach_subset_boundarySupport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryFieldReach_subset_boundarySupport

/--
info: 'CoreLean.WilsonLoop.Label.disjoint_farPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.disjoint_farPart

/-! ### `Core.EffectiveTerms` -/

/--
info: 'CoreLean.WilsonLoop.anchorBound_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.anchorBound_one

/--
info: 'CoreLean.WilsonLoop.PairOn.EqOff.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.EqOff.refl

/--
info: 'CoreLean.WilsonLoop.BoundaryGeometry.boundaryBondsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryGeometry.boundaryBondsIn_mono

/--
info: 'CoreLean.WilsonLoop.BoundaryGeometry.FieldsEqOff.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryGeometry.FieldsEqOff.refl

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.zero_pendingFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.zero_pendingFree

/-! ### `Core.LatticeTransport` -/

/--
info: 'CoreLean.GaugeGroup.neg_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.neg_mem_lieC

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.preBond_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.preBond_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_add_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_add_unit

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_snd

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_trivial

/--
info: 'CoreLean.WilsonLoop.PairOn.IsReal.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.IsReal.transport

/--
info: 'CoreLean.WilsonLoop.PairOn.MemComplexified.transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.MemComplexified.transport

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_gauge

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_translation

/--
info: 'CoreLean.WilsonLoop.blockIdx_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_neg

/--
info: 'CoreLean.WilsonLoop.CubeGrid.liftSymm_signedPerm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.liftSymm_signedPerm

/--
info: 'CoreLean.WilsonLoop.CubeGrid.cubeOf_liftSymm_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.cubeOf_liftSymm_site

/--
info: 'CoreLean.WilsonLoop.CubeGrid.centre_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.centre_site

/--
info: 'CoreLean.WilsonLoop.CubeGrid.unionSites_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.unionSites_image_site

/--
info: 'CoreLean.WilsonLoop.Cubes.near_site_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.near_site_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.enlargeIter_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlargeIter_image_site
