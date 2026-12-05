import CoreLean.WilsonLoop.Core.BoundaryDataCovariance
import CoreLean.WilsonLoop.Core.BoundaryField
import CoreLean.WilsonLoop.Core.LabelBoundaryCovariance
import CoreLean.WilsonLoop.Core.LabelBoundaryField
import CoreLean.WilsonLoop.Core.LocalisedSequence

/-!
# Axiom guards: CoreBoundary

The guards of the boundary fields of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`): the localised sequences (`def:localised-sequence`,
`Core/LocalisedSequence.lean`), the boundary field `𝐇^{(n)}(𝐔)` of a step and its covariance
algebra (`Core/BoundaryField.lean`), the locality and covariance of the mixed data
(`Core/BoundaryDataCovariance.lean`), the boundary fields of a label and of a formation
(`def:other-terms`(ii), `Core/LabelBoundaryField.lean`), and their gauge covariance
(`lem:boundary-covariance`(i), `Core/LabelBoundaryCovariance.lean`), whose guards record `sorryAx`
where they rest on the minimiser branch (through `eq_axialMinimiser`).  The guards are grouped by
the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.BoundaryDataCovariance` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepCentre_centre_of_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepCentre_centre_of_succ_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_of_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_of_succ_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.background_boundaryData_gauge_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.background_boundaryData_gauge_apply

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedField_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedField_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_gauge

/--
info: 'CoreLean.WilsonLoop.dataPlaqField_succ_apply_congr_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dataPlaqField_succ_apply_congr_of_notMem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isAxialGauge_gauge_stepCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isAxialGauge_gauge_stepCentre

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply_of_mem_bondsMeeting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply_of_mem_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply_of_notMem_bondsMeeting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_gauge_apply_of_notMem_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedMinimiser_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedMinimiser_gauge

/-! ### `Core.BoundaryField` -/

/--
info: 'CoreLean.WilsonLoop.boundaryValue_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryValue_one_one

/--
info: 'CoreLean.WilsonLoop.boundaryValue_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boundaryValue_gauge

/--
info: 'CoreLean.WilsonLoop.mixedData_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mixedData_of_mem

/--
info: 'CoreLean.WilsonLoop.mixedData_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mixedData_of_notMem

/--
info: 'CoreLean.WilsonLoop.mixedData_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mixedData_empty

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundarySeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundarySeq_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundarySeq_Ω_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundarySeq_Ω_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_of_mem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.boundaryData_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.boundaryData_of_notMem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepTransport_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepTransport_of_mem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepTransport_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepTransport_of_notMem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_eq_boundaryFieldOfFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepCentre_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepCentre_of_mem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepCentre_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepCentre_of_notMem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepTransport_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepTransport_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_eq_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.covariantBoundaryField_eq_of_notMem

/-! ### `Core.LabelBoundaryCovariance` -/

/--
info: 'CoreLean.WilsonLoop.Label.dataPlaqField_boundaryData_gauge_apply_of_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.dataPlaqField_boundaryData_gauge_apply_of_iff

/--
info: 'CoreLean.WilsonLoop.Label.dataPlaqField_boundaryData_gauge_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.dataPlaqField_boundaryData_gauge_apply

/--
info: 'CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.isRegularData_boundaryData_gauge

/--
info: 'CoreLean.WilsonLoop.Label.boundaryData_gauge_apply_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryData_gauge_apply_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.background_boundaryData_gauge_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.background_boundaryData_gauge_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.eqOnProblem_boundaryData_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.eqOnProblem_boundaryData_gauge

/--
info: 'CoreLean.WilsonLoop.Label.localisedMinimiser_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.localisedMinimiser_gauge

/--
info: 'CoreLean.WilsonLoop.Label.covariantBoundaryField_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.covariantBoundaryField_gauge

/--
info: 'CoreLean.WilsonLoop.Label.stepBoundaryField_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stepBoundaryField_gauge

/-! ### `Core.LabelBoundaryField` -/

/--
info: 'CoreLean.WilsonLoop.BoundaryParams.eMc_le_eM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryParams.eMc_le_eM

/--
info: 'CoreLean.WilsonLoop.Label.mem_boundaryRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_boundaryRegion

/--
info: 'CoreLean.WilsonLoop.Label.boundaryRegion_eq_Z_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryRegion_eq_Z_sdiff

/--
info: 'CoreLean.WilsonLoop.Label.boundaryRegion_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryRegion_subset

/--
info: 'CoreLean.WilsonLoop.Label.disjoint_boundaryRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.disjoint_boundaryRegion

/--
info: 'CoreLean.WilsonLoop.Label.boundarySeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundarySeq_Ω

/--
info: 'CoreLean.WilsonLoop.Label.boundarySeq_Ω_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundarySeq_Ω_subset

/--
info: 'CoreLean.WilsonLoop.Label.boundaryData_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryData_of_mem

/--
info: 'CoreLean.WilsonLoop.Label.boundaryData_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryData_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.stepBoundaryField_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stepBoundaryField_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.stepBoundaryField_fineBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.stepBoundaryField_fineBond

/--
info: 'CoreLean.WilsonLoop.Label.distGE_step_Ω_sdiff_boundarySeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.distGE_step_Ω_sdiff_boundarySeq

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryBonds_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryBonds_zero

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryBonds_step_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryBonds_step_self

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryBonds_step_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryBonds_step_of_ne

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryBonds_operation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryBonds_operation

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_zero

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_step_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_step_self

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_step_of_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_step_of_ne

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_operation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_operation

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_eq_zero_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_eq_zero_of_notMem

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryBonds_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryBonds_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.Formation.boundaryFields_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Formation.boundaryFields_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.mem_step_Ω_iff_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_step_Ω_iff_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.Label.boundaryData_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundaryData_gauge

/--
info: 'CoreLean.WilsonLoop.Label.mem_boundaryRegion_of_mem_step_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_boundaryRegion_of_mem_step_Ω

/--
info: 'CoreLean.WilsonLoop.Label.boundarySeq_Ω_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.boundarySeq_Ω_of_lt

/-! ### `Core.LocalisedSequence` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_lt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset_minimalSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_subset_minimalSeq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_one_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_one_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_minimalΩAux_eq_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeq_Ω_of_minimalΩAux_eq_univ

/--
info: 'CoreLean.WilsonLoop.DomainSeq.localisedSeqSupport_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.localisedSeqSupport_sites
