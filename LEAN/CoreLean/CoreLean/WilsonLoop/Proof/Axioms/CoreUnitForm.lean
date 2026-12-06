import CoreLean.WilsonLoop.Core.PairConcreteBridge
import CoreLean.WilsonLoop.Core.SFCovBridge
import CoreLean.WilsonLoop.Core.SequenceMeanTransports

/-!
# Axiom guards: CoreUnitForm

The guards of the form of the unit lattice of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`): upstream's `symOp` as `symmCompOfNondegenerate` and `(Q G_1 Q^*)^{-1} - 𝖺`
(`Core/PairConcreteBridge.lean`); and the cone conditions on the transports read by the operators of
a sequence (`Core/SequenceMeanTransports.lean`) and their identification with upstream's
(`Core/SFCovBridge.lean`).  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.PairConcreteBridge` -/

/--
info: 'CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate

/--
info: 'CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate_of_isSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate_of_isSymm

/--
info: 'CoreLean.PairConcrete.H1_eq_blockFormInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.H1_eq_blockFormInverse

/--
info: 'CoreLean.PairConcrete.constraintOp_eq_comp_constraintMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.constraintOp_eq_comp_constraintMul

/-! ### `Core.SFCovBridge` -/

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_logM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_logM_iff

/-! ### `Core.SequenceMeanTransports` -/

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_zero

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_zero
