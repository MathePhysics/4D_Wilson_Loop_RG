import CoreLean.WilsonLoop.Core.AxialGauge
import CoreLean.WilsonLoop.Core.AxialMinimiser
import CoreLean.WilsonLoop.Core.AxialMinimiserCovariance
import CoreLean.WilsonLoop.Core.AxialTransport
import CoreLean.WilsonLoop.Core.DensityAxialBackground

/-!
# Axiom guards: the axial gauge of the Core (`Core/AxialGauge.lean`)

Guards for the transport rules and the axial gauge of a sequence of domains (`def:transports`,
`def:axial-gauge`, `lem:axial-representative`, `Core/AxialGauge.lean`), the axial transport rule
(`Core/AxialTransport.lean`), the minimiser in the axial gauge (`thm:minimiser`(i), (ii),
`Core/AxialMinimiser.lean`) and the background of the densities in the axial gauge
(`Core/DensityAxialBackground.lean`).  The mean transport rule is guarded in
`Proof/Axioms/CoreMeanTransport.lean`.  All are proved from the three standard axioms.  Each guard
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.AxialGauge` -/

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_cubeOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_cubeOf

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cubeOf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cubeOf_zero

/--
info: 'CoreLean.WilsonLoop.TransportRule.chainStep_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.chainStep_gauge

/--
info: 'CoreLean.WilsonLoop.TransportRule.measurable_chainStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.measurable_chainStep

/--
info: 'CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.axialRep_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.axialRep_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isAxialGauge_gauge_axialRep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isAxialGauge_gauge_axialRep

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eq_axialRep_of_isAxialGauge_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eq_axialRep_of_isAxialGauge_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGauge_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGauge_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGauge

/--
info: 'CoreLean.WilsonLoop.Scales.isChainSteps_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isChainSteps_one

/--
info: 'CoreLean.WilsonLoop.TransportRule.isChainSteps_chainStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.isChainSteps_chainStep

/--
info: 'CoreLean.WilsonLoop.DomainSeq.measurableSet_hasChainSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.measurableSet_hasChainSteps

/--
info: 'CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGaugeOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.measurableSet_isAxialGaugeOf

/--
info: 'CoreLean.WilsonLoop.DomainSeq.axialRepTo_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.axialRepTo_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasChainSteps_gauge_axialRepTo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasChainSteps_gauge_axialRepTo

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eq_axialRepTo_of_hasChainSteps_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eq_axialRepTo_of_hasChainSteps_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.existsUnique_hasChainSteps_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.existsUnique_hasChainSteps_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.axialRepTo_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.axialRepTo_apply_congr

/--
info: 'CoreLean.WilsonLoop.DomainSeq.axialRepOf_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.axialRepOf_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOf_gauge_axialRepOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOf_gauge_axialRepOf

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eq_axialRepOf_of_isAxialGaugeOf_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eq_axialRepOf_of_isAxialGaugeOf_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGaugeOf_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.existsUnique_isAxialGaugeOf_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOf.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOf.gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.axialRepOf_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.axialRepOf_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gauge_gauge_axialRepOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gauge_gauge_axialRepOf

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGaugeOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gauge_eq_self_of_isAxialGaugeOf

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsAxialGauge.gauge

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_eq_centreChild' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_eq_centreChild

/--
info: 'CoreLean.WilsonLoop.Scales.parent_centreChild' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_centreChild

/--
info: 'CoreLean.WilsonLoop.Scales.parent_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_eq_self_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_eq_self_iff

/--
info: 'CoreLean.WilsonLoop.Scales.card_children_cells_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.card_children_cells_succ

/--
info: 'CoreLean.WilsonLoop.Scales.EqOnBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.EqOnBlock

/--
info: 'CoreLean.WilsonLoop.Scales.eqOnBlock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eqOnBlock_iff

/--
info: 'CoreLean.WilsonLoop.Scales.EqOnBlock.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.EqOnBlock.refl

/--
info: 'CoreLean.WilsonLoop.Scales.EqOnBlock.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.EqOnBlock.symm

/--
info: 'CoreLean.WilsonLoop.Scales.EqOnBlock.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.EqOnBlock.trans

/--
info: 'CoreLean.WilsonLoop.Scales.EqOnBlock.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.EqOnBlock.comp_left

/--
info: 'CoreLean.WilsonLoop.Scales.eqOnBlock_iff_of_parent_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eqOnBlock_iff_of_parent_eq

/--
info: 'CoreLean.WilsonLoop.Scales.eqOnBlock_blockCentre_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eqOnBlock_blockCentre_iff

/--
info: 'CoreLean.WilsonLoop.Scales.eqOnBlock_toConfig_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eqOnBlock_toConfig_iff

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.eqOnBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.eqOnBlock

/-! ### `Core.AxialMinimiser` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.apply_eq_one_of_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.apply_eq_one_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.extend_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.extend_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.containsΩOneBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.containsΩOneBonds

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.exists_isAxialGaugeOn_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.exists_isAxialGaugeOn_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.gauge_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsΩOneBonds.gauge_eq_self

/--
info: 'CoreLean.WilsonLoop.IsMinimal.gauge_of_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsMinimal.gauge_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.exists_isMinimal_isAxialGaugeOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimal_isAxialGaugeOn

/--
info: 'CoreLean.WilsonLoop.isMinimal_axialMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_axialMinimiser

/--
info: 'CoreLean.WilsonLoop.isAxialGaugeOn_axialMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isAxialGaugeOn_axialMinimiser

/--
info: 'CoreLean.WilsonLoop.eq_axialMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eq_axialMinimiser

/--
info: 'CoreLean.WilsonLoop.axialMinimiser_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialMinimiser_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.axialMinimiser_of_not_isRegularData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialMinimiser_of_not_isRegularData

/--
info: 'CoreLean.WilsonLoop.isClosed_minimiserGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_minimiserGraph

/--
info: 'CoreLean.WilsonLoop.mem_fiberArgmin_minimiserGraph_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fiberArgmin_minimiserGraph_iff

/--
info: 'CoreLean.WilsonLoop.measurableSet_isMinimal_isAxialGaugeOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurableSet_isMinimal_isAxialGaugeOn

/--
info: 'CoreLean.WilsonLoop.measurable_axialMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_axialMinimiser

/--
info: 'CoreLean.WilsonLoop.measurable_axialMinimiser_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_axialMinimiser_of_le

/--
info: 'CoreLean.WilsonLoop.constraintSet_subset_avgDomainOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.constraintSet_subset_avgDomainOn

/--
info: 'CoreLean.WilsonLoop.eq_axialMinimiser_of_isCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eq_axialMinimiser_of_isCritical

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsΩOneBonds_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsΩOneBonds_univ

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_univ

/-! ### `Core.AxialMinimiserCovariance` -/

/--
info: 'CoreLean.WilsonLoop.isMinimal_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_congr

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOn_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isAxialGaugeOn_congr

/--
info: 'CoreLean.WilsonLoop.axialMinimiser_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialMinimiser_gauge

/--
info: 'CoreLean.WilsonLoop.axialMinimiser_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.axialMinimiser_congr

/-! ### `Core.AxialTransport` -/

/--
info: 'CoreLean.WilsonLoop.Scales.parent_cells_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_cells_apply

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_apply

/--
info: 'CoreLean.WilsonLoop.Scales.cd_sub_blockCentre_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cd_sub_blockCentre_le

/--
info: 'CoreLean.WilsonLoop.Scales.parent_eq_of_cd_sub_blockCentre_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_eq_of_cd_sub_blockCentre_le

/--
info: 'CoreLean.WilsonLoop.Scales.ofs_axialOffset' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.ofs_axialOffset

/--
info: 'CoreLean.WilsonLoop.Scales.isPathFromTo_axialBlockPath' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isPathFromTo_axialBlockPath

/--
info: 'CoreLean.WilsonLoop.Scales.axialBlockPath_of_blockCentre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.axialBlockPath_of_blockCentre_eq

/--
info: 'CoreLean.WilsonLoop.Scales.parent_site_of_mem_axialBlockPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_site_of_mem_axialBlockPath

/--
info: 'CoreLean.WilsonLoop.Scales.parent_plus_of_mem_axialBlockPath' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_plus_of_mem_axialBlockPath

/--
info: 'CoreLean.WilsonLoop.TransportRule.ax' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.ax

/--
info: 'CoreLean.WilsonLoop.TransportRule.ax_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.ax_transport

/--
info: 'CoreLean.WilsonLoop.Scales.cd_sub_blockCentre_le_of_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cd_sub_blockCentre_le_of_partial

/--
info: 'CoreLean.WilsonLoop.Scales.parent_site_of_mem_stair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_site_of_mem_stair

/--
info: 'CoreLean.WilsonLoop.Scales.parent_plus_of_mem_stair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_plus_of_mem_stair

/--
info: 'CoreLean.WilsonLoop.Scales.hol_stair_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.hol_stair_congr

/--
info: 'CoreLean.WilsonLoop.Scales.parent_ofs_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_ofs_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_ofs_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_ofs_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.axialOffset_ofs_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.axialOffset_ofs_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_eq_cast_scaleSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_eq_cast_scaleSite

/--
info: 'CoreLean.WilsonLoop.Scales.parent_eq_of_mem_regB_blockCentre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.parent_eq_of_mem_regB_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.centre_mem_sites_parent_of_mem_regB_blockCentre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_mem_sites_parent_of_mem_regB_blockCentre

/-! ### `Core.DensityAxialBackground` -/

/--
info: 'CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.background_isMinimal

/--
info: 'CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.measurable_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.measurable_background

/--
info: 'CoreLean.WilsonLoop.CubeSystem.two_mul_L_le_mul_pow_eM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.two_mul_L_le_mul_pow_eM

/--
info: 'CoreLean.WilsonLoop.Label.containsΩOneBonds_supportPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.containsΩOneBonds_supportPlus
