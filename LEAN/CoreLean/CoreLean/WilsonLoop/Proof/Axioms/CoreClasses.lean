import CoreLean.WilsonLoop.Core.BoundaryGeometry
import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.LatticeTransport
import CoreLean.WilsonLoop.Core.VanishingTerms

/-!
# Axiom guards: CoreClasses

The guards of the classes of the terms of an effective action of the Core and of their
covariance: the transport of pairs along the symmetries of the lattice and the action of these
symmetries on the unions of cubes of a grid (`Core/LatticeTransport.lean`; Core
`def:grid-maps`(iii), `def:regular-terms`(v), (vi), `def:other-terms`(i)); the sets of a label
which the boundary terms read, its bonds `𝖲_i` and the marked cubes (`Core/BoundaryGeometry.lean`);
and the vanishing families which witness that the classes are satisfiable
(`Core/VanishingTerms.lean`).  The guards are grouped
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
info: 'CoreLean.WilsonLoop.Label.disjoint_farPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.disjoint_farPart

/--
info: 'CoreLean.WilsonLoop.Label.subset_boundarySupport_of_mem_boundaryFieldReach' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.subset_boundarySupport_of_mem_boundaryFieldReach

/--
info: 'CoreLean.WilsonLoop.Label.reachBondsIn_subset_boundaryBondsIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.reachBondsIn_subset_boundaryBondsIn

/--
info: 'CoreLean.WilsonLoop.Site.lexKey_injective' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Site.lexKey_injective

/--
info: 'CoreLean.WilsonLoop.CubeGrid.exists_isLexFirst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.exists_isLexFirst

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsLexFirst.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsLexFirst.unique

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_empty

/--
info: 'CoreLean.WilsonLoop.Label.boundaryBonds_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryBonds_of_one_le

/--
info: 'CoreLean.WilsonLoop.Label.boundaryBonds_subset_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryBonds_subset_starBonds

/--
info: 'CoreLean.WilsonLoop.Label.boundaryBonds_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryBonds_of_lt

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

/--
info: 'CoreLean.WilsonLoop.BoundaryGeometry.reachBondsIn_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryGeometry.reachBondsIn_subset

/--
info: 'CoreLean.WilsonLoop.BoundaryGeometry.mem_reachBondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryGeometry.mem_reachBondsIn

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.pendingFree_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.pendingFree_of_forall

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.anchoredRotations_eq_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.anchoredRotations_eq_univ

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.mem_anchoredRotations_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.mem_anchoredRotations_iff

/--
info: 'CoreLean.WilsonLoop.BoundaryGeometry.fieldBondsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryGeometry.fieldBondsIn_mono

/--
info: 'CoreLean.WilsonLoop.RegularFamily.translationCovariant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.translationCovariant_zero

/--
info: 'CoreLean.WilsonLoop.RegularFamily.permutationCovariant_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.permutationCovariant_zero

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

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.preBond_imageBond' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.preBond_imageBond

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.imageBond_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.imageBond_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.PairOn.preBondIn_imageBondIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.preBondIn_imageBondIn

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_injective

/--
info: 'CoreLean.WilsonLoop.PairOn.translate_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.translate_injective

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_preBond_of_sign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_preBond_of_sign

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.site_preBond_of_not_sign' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.site_preBond_of_not_sign

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.invSite_translation' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.invSite_translation

/--
info: 'CoreLean.WilsonLoop.CubeGrid.blockIdx_eps_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.blockIdx_eps_mul

/--
info: 'CoreLean.WilsonLoop.Cubes.enlarge_image_site' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlarge_image_site

/-! ### `Core.VanishingTerms` -/

/--
info: 'CoreLean.WilsonLoop.PairOn.trivial_mem_trivialOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.trivial_mem_trivialOrbit

/--
info: 'CoreLean.WilsonLoop.PairOn.gauge_mem_trivialOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.gauge_mem_trivialOrbit

/--
info: 'CoreLean.WilsonLoop.PairOn.translate_mem_trivialOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.translate_mem_trivialOrbit_iff

/--
info: 'CoreLean.WilsonLoop.PairOn.transport_mem_trivialOrbit_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.transport_mem_trivialOrbit_iff

/--
info: 'CoreLean.WilsonLoop.RTermFamily.isBounded_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.isBounded_vanishing

/--
info: 'CoreLean.WilsonLoop.BoundaryRadii.IsValid.margin_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryRadii.IsValid.margin_pos

/--
info: 'CoreLean.WilsonLoop.adBound_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.adBound_of_mem

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.vanishing_pendingFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.vanishing_pendingFree

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.vanishing_isRealOnReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.vanishing_isRealOnReal

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.isBoundaryShape_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.isBoundaryShape_vanishing

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.isBounded_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.isBounded_vanishing

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.isRelicTerm_vanishing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.isRelicTerm_vanishing
