import CoreLean.WilsonLoop.Core.AxialGauge
import CoreLean.WilsonLoop.Core.AxialTransport

/-!
# Axiom guards: the axial gauge of the Core (`Core/AxialGauge.lean`)

Guards for the transport rules and the axial gauge of a sequence of domains (`def:transports`,
`def:axial-gauge`, `lem:axial-representative`, `Core/AxialGauge.lean`), the axial transport rule
(`Core/AxialTransport.lean`), a compact gauge group as a Polish space (`Core/MeasurableData.lean`),
the minimiser in the axial gauge (`thm:minimiser`(i), (ii), `Core/AxialMinimiser.lean`) and the
background of the densities in the axial gauge (`Core/DensityAxialBackground.lean`).  Some
results on the minimiser in the axial gauge record `sorryAx` through the open leaf
`CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges` of the minimiser branch; the others
are proved from the three standard axioms.  Each guard fails the build if the list of axioms of
the declaration changes.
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
