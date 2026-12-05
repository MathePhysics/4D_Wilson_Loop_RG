import CoreLean.WilsonLoop.Core.LocalisedSequence

/-!
# Axiom guards: CoreBoundary

The guards of the boundary fields of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:boundary-field`), beginning with the localised sequences (`def:localised-sequence`,
`Core/LocalisedSequence.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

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
