import CoreLean.WilsonLoop.Core.BoundaryField
import CoreLean.WilsonLoop.Core.LocalisedSequence

/-!
# Axiom guards: CoreBoundary

The guards of the boundary fields of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`): the localised sequences (`def:localised-sequence`,
`Core/LocalisedSequence.lean`), and the boundary field `𝐇^{(n)}(𝐔)` of a step and its covariance
algebra (`Core/BoundaryField.lean`).  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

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
