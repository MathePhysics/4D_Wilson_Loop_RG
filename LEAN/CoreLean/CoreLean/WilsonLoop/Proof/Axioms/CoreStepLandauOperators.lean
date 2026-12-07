import CoreLean.RetainedBasePairSetting
import CoreLean.WalkDirichletRegularity
import CoreLean.WilsonLoop.Core.LandauOperatorsReal
import CoreLean.WilsonLoop.Core.ReblockInvariance
import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators
import CoreLean.WilsonLoop.Core.StepLandauOperators

/-!
# Axiom guards: `thm:landau-operators` at the fields of `𝔘(α)`

The results of `Core/StepLandauOperators.lean`, which apply upstream's `thm:landau-operators` to the
pair `(U, J(U))` of a field `U` of the set `𝔘(α)` of a sequence of domains, regarded with the block
size `M₁` (the step "The background" of the proof of `thm:unit-lattice` in the Core), and the
additions to upstream's API which they use (the transport of the current along a change of the
lattice size, the perturbation `0` as a regular covariant field, the projections of the reblocked
sequence), the results of `Core/ReblockInvariance.lean`: the operators of the Dirichlet
Landau-gauge chain and the conclusion of `thm:landau-operators` do not depend on the block size, and
those of `Core/LandauOperatorsReal.lean`: the Landau operators preserve `𝔤` at the regular gauge
fields (`thm:landau-operators`(iv)), and those of `Core/RegularFieldLandauOperators.lean`: both
conclusions at every regular field, for constants chosen once. The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Core.LandauOperatorsReal` -/

/--
info: 'CoreLean.WalkLocal.RetainedLandauRealAt.of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.RetainedLandauRealAt.of_isGField

/--
info: 'CoreLean.WalkLocal.exists_retainedLandauRealAt_of_regWide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.exists_retainedLandauRealAt_of_regWide

/--
info: 'CoreLean.WalkLocal.retainedLandauRealAt_retainedBaseReblock_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauRealAt_retainedBaseReblock_iff

/--
info: 'CoreLean.WalkLocal.retainedLandauRealAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauRealAt_iff

/-! ### `Core.ReblockInvariance` -/

/--
info: 'CoreLean.SFBounds.RsD_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFBounds.RsD_retainedBaseReblock

/--
info: 'CoreLean.SFBounds.DeltaAD_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFBounds.DeltaAD_retainedBaseReblock

/--
info: 'CoreLean.SFBounds.GsD_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFBounds.GsD_retainedBaseReblock

/--
info: 'CoreLean.PairConcrete.dirichletGpi_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.dirichletGpi_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.dirichletG1_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletG1_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.dirichletHpi_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletHpi_retainedBaseReblock

/--
info: 'CoreLean.SequenceAverages.QseqStar_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceAverages.QseqStar_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.dirichletH1_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletH1_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.dirichletDelta2_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletDelta2_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.retainedLandauGreenBounds_retainedBaseReblock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauGreenBounds_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.retainedLandauCurrentClauses_retainedBaseReblock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauCurrentClauses_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock

/--
info: 'CoreLean.WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff

/-! ### `Core.RegularFieldLandauOperators` -/

/--
info: 'CoreLean.Lattices.SeqDom.toDomSeq_truncate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.toDomSeq_truncate_k

/--
info: 'CoreLean.WilsonLoop.LandauOperatorsConstants.holdsAt_retainedBaseReblock_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LandauOperatorsConstants.holdsAt_retainedBaseReblock_iff

/--
info: 'CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField

/--
info: 'CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_holdsAt_and_retainedLandauRealAt_of_regularField

/-! ### `Core.StepLandauOperators` -/

/--
info: 'CoreLean.WilsonLoop.LandauOperatorsConstants.holdsAt_cast_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LandauOperatorsConstants.holdsAt_cast_congr

/--
info: 'CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.of_reblock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.of_reblock

/--
info: 'CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.oldSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.oldSeq

/--
info: 'CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.stepData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsOnRegularFields.stepData

/--
info: 'CoreLean.WilsonLoop.DomainSeq.regularFields_subset_of_Ω_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.regularFields_subset_of_Ω_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.regularFields_subset_truncate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.regularFields_subset_truncate

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepData_J_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepData_J_current

/--
info: 'CoreLean.WilsonLoop.exists_holdsOnRegularFieldsReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_holdsOnRegularFieldsReblock

/--
info: 'CoreLean.WilsonLoop.exists_holdsOnRegularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_holdsOnRegularFields

/-! ### `CoreLean.RetainedBasePairSetting` -/

/--
info: 'CoreLean.WalkLocal.retainedBaseReblock_R_mul_pow_mM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedBaseReblock_R_mul_pow_mM

/--
info: 'CoreLean.Lattices.SeqDom.toDomSeq_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.toDomSeq_retainedBaseReblock

/--
info: 'CoreLean.Lattices.SeqDom.toContSeq_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.toContSeq_retainedBaseReblock

/--
info: 'CoreLean.Lattices.SeqDom.ef_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.ef_retainedBaseReblock

/--
info: 'CoreLean.Lattices.SeqDom.dF_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.dF_retainedBaseReblock

/--
info: 'CoreLean.Lattices.SeqDom.sc_toDomSeq_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.sc_toDomSeq_retainedBaseReblock

/--
info: 'CoreLean.Lattices.SeqDom.blk_toDomSeq_retainedBaseReblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.blk_toDomSeq_retainedBaseReblock

/-! ### `CoreLean.WalkDirichletRegularity` -/

/--
info: 'CoreLean.WalkLocal.regCovFieldOn_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.regCovFieldOn_zero
