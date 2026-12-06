import CoreLean.WilsonLoop.Core.PairConcreteBridge
import CoreLean.WilsonLoop.Core.SFCovBridge
import CoreLean.WilsonLoop.Core.SequenceMeanTransports
import CoreLean.WilsonLoop.Core.UnitForm
import CoreLean.WilsonLoop.Core.UnitGaugeFixing

/-!
# Axiom guards: CoreUnitForm

The guards of the form of the unit lattice of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`): upstream's `symOp` as `symmCompOfNondegenerate` and `(Q G_1 Q^*)^{-1} - 𝖺`
(`Core/PairConcreteBridge.lean`); the cone conditions on the transports read by the operators of a
sequence (`Core/SequenceMeanTransports.lean`) and their identification with upstream's
(`Core/SFCovBridge.lean`); the transports of the blocks and the gauge-fixing form `𝐆^{(2)}`
(`Core/UnitGaugeFixing.lean`); and the form `Δ^{(n)}` (`Core/UnitForm.lean`).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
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

/-! ### `Core.UnitForm` -/

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_apply

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_self

/--
info: 'CoreLean.WilsonLoop.layerEmbed_apply_of_scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerEmbed_apply_of_scale_eq

/--
info: 'CoreLean.WilsonLoop.layerEmbed_apply_of_scale_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerEmbed_apply_of_scale_ne

/--
info: 'CoreLean.WilsonLoop.unitFormBlock_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormBlock_apply

/--
info: 'CoreLean.WilsonLoop.unitFormCurrent_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormCurrent_apply

/--
info: 'CoreLean.WilsonLoop.unitForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_apply

/--
info: 'CoreLean.WilsonLoop.unitForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_self

/--
info: 'CoreLean.WilsonLoop.unitForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_comm

/--
info: 'CoreLean.WilsonLoop.isSymm_unitForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSymm_unitForm

/-! ### `Core.UnitGaugeFixing` -/

/--
info: 'CoreLean.WilsonLoop.mem_blockPtsNonCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_blockPtsNonCentre

/--
info: 'CoreLean.WilsonLoop.unitTransport_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransport_def

/--
info: 'CoreLean.WilsonLoop.unitTransport_log_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransport_log_zero

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitTransportLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitTransportLin

/--
info: 'CoreLean.WilsonLoop.unitTransportLin_oneC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransportLin_oneC

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_apply

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_self

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_comm

/--
info: 'CoreLean.WilsonLoop.isSymm_unitGaugeForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSymm_unitGaugeForm

/--
info: 'CoreLean.Config.hasBlockMeanTransports_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hasBlockMeanTransports_gauge_iff
