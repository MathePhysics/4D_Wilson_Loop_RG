import CoreLean.WilsonLoop.Core.ConeAveragesCongr
import CoreLean.WilsonLoop.Core.ConeMeanTransports
import CoreLean.WilsonLoop.Core.PairConcreteCongr

/-!
# Axiom guards: CorePairCongr

The congruence of the operators of a pair in the group mean of the averages: the locality of the
averages of a sequence on the cones (`Core/ConeAveragesCongr.lean`), the operators of a pair when
the averages agree on the cones of the layers (`Core/PairConcreteCongr.lean`), and the agreement of
the Core's averages with upstream's holomorphic ones on these cones, at the background of a step
(`Core/PairConeAverages.lean`, with `Core/AveragePlaquettes.lean` and `Core/StepUnitData.lean`),
and upstream's Dirichlet operators on the torus at such pairs (`Core/PairDirichletAverages.lean`).
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.ConeAveragesCongr` -/

/--
info: 'CoreLean.RelativeAverage.relLog_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.relLog_congr

/--
info: 'CoreLean.RelativeAverage.Qlin_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.Qlin_congr

/--
info: 'CoreLean.RelativeAverage.blockAvg_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.blockAvg_congr

/--
info: 'CoreLean.MultiscaleAverages.IsBlockClosed.coneClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.IsBlockClosed.coneClosed

/--
info: 'CoreLean.MultiscaleAverages.Qcomp_apply_congr_of_coneClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Qcomp_apply_congr_of_coneClosed

/--
info: 'CoreLean.PairConcrete.Bseq_apply_congr_of_coneClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Bseq_apply_congr_of_coneClosed

/--
info: 'CoreLean.SequenceOperators.Qpcomp_apply_congr_of_isBlockClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.Qpcomp_apply_congr_of_isBlockClosed

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.Qcomp_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.Qcomp_apply_eq

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.Bseq_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.Bseq_apply_eq

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.Qpcomp_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.Qpcomp_apply_eq

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.refl

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.symm

/--
info: 'CoreLean.MultiscaleAverages.AgreeCone.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.AgreeCone.mono

/-! ### `Core.ConeMeanTransports` -/

/--
info: 'CoreLean.MultiscaleAverages.IsBlockClosed.mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.IsBlockClosed.mono

/--
info: 'CoreLean.MultiscaleAverages.mem_of_inBoxB_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.mem_of_inBoxB_up

/-! ### `Core.PairConcreteCongr` -/

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Qseq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Qseq_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Qpseq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Qpseq_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.remMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.remMap_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.QseqStar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.QseqStar_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.constraintOp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.constraintOp_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.QpseqStar_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.QpseqStar_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.constraintOp0_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.constraintOp0_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.DeltaP_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.DeltaP_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.C2_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.C2_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Gp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Gp_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Ps_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Ps_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Rs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Rs_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.DeltaA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.DeltaA_eq

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.Gs_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.Gs_eq

/--
info: 'CoreLean.PairConcrete.Data.withAverages_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.withAverages_self

/--
info: 'CoreLean.PairConcrete.lamL_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.lamL_withAverages

/--
info: 'CoreLean.PairConcrete.gaugeDefect_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.gaugeDefect_withAverages

/--
info: 'CoreLean.PairConcrete.DeltaPi_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.DeltaPi_withAverages

/--
info: 'CoreLean.PairConcrete.DRD_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.DRD_withAverages

/--
info: 'CoreLean.PairConcrete.Pcal_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Pcal_withAverages

/--
info: 'CoreLean.PairConcrete.PcalT_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.PcalT_withAverages

/--
info: 'CoreLean.PairConcrete.DA_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.DA_withAverages

/--
info: 'CoreLean.PairConcrete.Gpi_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Gpi_withAverages

/--
info: 'CoreLean.PairConcrete.Hpi_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Hpi_withAverages

/--
info: 'CoreLean.PairConcrete.Delta2_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Delta2_withAverages

/--
info: 'CoreLean.PairConcrete.Delta2pi_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Delta2pi_withAverages

/--
info: 'CoreLean.PairConcrete.G1_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.G1_withAverages

/--
info: 'CoreLean.PairConcrete.H1_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.H1_withAverages

/--
info: 'CoreLean.PairConcrete.Pfrak_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Pfrak_withAverages

/--
info: 'CoreLean.PairConcrete.Gfrak_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Gfrak_withAverages

/--
info: 'CoreLean.PairConcrete.H0_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.H0_withAverages

/--
info: 'CoreLean.PairConcrete.Gc_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Gc_withAverages

/--
info: 'CoreLean.PairConcrete.Gtil_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Gtil_withAverages

/--
info: 'CoreLean.PairConcrete.blockFormInverse_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.blockFormInverse_withAverages

/--
info: 'CoreLean.PairConcrete.constraintMul_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.constraintMul_withAverages

/--
info: 'CoreLean.PairConcrete.blockOperator_withAverages' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.blockOperator_withAverages

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.refl

/--
info: 'CoreLean.WilsonLoop.AgreeOnLayerCones.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.AgreeOnLayerCones.symm
