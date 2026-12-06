import CoreLean.WilsonLoop.Core.ConeAveragesCongr
import CoreLean.WilsonLoop.Core.ConeMeanTransports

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
