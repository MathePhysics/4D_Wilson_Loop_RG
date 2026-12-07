import CoreLean.WilsonLoop.Core.StepCoordinateSetting
import CoreLean.WilsonLoop.Core.StepMeanTransports
import CoreLean.WilsonLoop.Core.StepPoint
import CoreLean.WilsonLoop.Core.StepPointNeBot
import CoreLean.WilsonLoop.Core.StepUnitData

/-!
# Axiom guards: CoreStepPoints

The guards of the data of the form of the unit lattice at a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`, `def:unit-form`): the data of the
form of a step, its background, and `V^{(n)} = M^n(U_{n+1})` (`Core/StepUnitData.lean`); the
setting and the points of a step, and the filters of the steps with small data
(`Core/StepPoint.lean`); `prop:unit-linearising`(iv), the gauge at a bond and the case of a step
(`Core/StepCoordinateSetting.lean`); and `lem:group-mean` at the background of a step
(`Core/StepMeanTransports.lean`).  The guards of the form `Δ^{(n)}` are in `CoreUnitForm.lean`.
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.StepCoordinateSetting` -/

/--
info: 'CoreLean.WilsonLoop.exists_isNearTrivialWith_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isNearTrivialWith_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepBackground

/--
info: 'CoreLean.WilsonLoop.localGaugeField_twoBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.localGaugeField_twoBlocks

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_isNearTrivialWith_stepData

/-! ### `Core.StepMeanTransports` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasBlockMeanTransports_stepBackground_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasBlockMeanTransports_stepBackground_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasBlockMeanTransports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasBlockMeanTransports

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasMeanTransports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_hasMeanTransports

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_pair_hasMeanTransports_of_le

/-! ### `Core.StepPoint` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mono_blockSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mono_blockSize

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.le_a₁v_of_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.le_a₁v_of_one_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.two_mul_L_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.two_mul_L_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isMinimal_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isMinimal_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.StepPoint.hasBasis_smallSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.hasBasis_smallSteps

/--
info: 'CoreLean.WilsonLoop.StepPoint.hasBasis_smallRegularSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.hasBasis_smallRegularSteps

/--
info: 'CoreLean.WilsonLoop.StepPoint.hasBasis_blockSmallSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.hasBasis_blockSmallSteps

/--
info: 'CoreLean.WilsonLoop.StepPoint.eventually_smallSteps_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.eventually_smallSteps_iff

/--
info: 'CoreLean.WilsonLoop.StepPoint.eventually_smallRegularSteps_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.eventually_smallRegularSteps_iff

/--
info: 'CoreLean.WilsonLoop.StepPoint.eventually_blockSmallSteps_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.eventually_blockSmallSteps_iff

/--
info: 'CoreLean.WilsonLoop.StepPoint.smallSteps_le_smallRegularSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.smallSteps_le_smallRegularSteps

/--
info: 'CoreLean.WilsonLoop.StepPoint.exists_eventually_blockSmallSteps_of_smallSteps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.exists_eventually_blockSmallSteps_of_smallSteps

/--
info: 'CoreLean.WilsonLoop.StepPoint.n_lt_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.n_lt_k

/--
info: 'CoreLean.WilsonLoop.StepPoint.n_le_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.n_le_k

/--
info: 'CoreLean.WilsonLoop.StepPoint.e_add_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.e_add_succ_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isAxialGauge_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isAxialGauge_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_max_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_max_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.StepPoint.backgroundData_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.backgroundData_eq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.nonneg

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.hasSmallPlaquettes_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.hasSmallPlaquettes_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.Scales.two_mul_L_le_mul_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_mul_L_le_mul_pow

/--
info: 'CoreLean.WilsonLoop.StepPoint.eventually_mem_regularFields_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.eventually_mem_regularFields_stepBackgroundField

/-! ### `Core.StepPointNeBot` -/

/--
info: 'CoreLean.WilsonLoop.StepPoint.exists_isStepSetting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.exists_isStepSetting

/--
info: 'CoreLean.WilsonLoop.StepPoint.smallSteps_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.smallSteps_neBot

/--
info: 'CoreLean.WilsonLoop.StepPoint.smallRegularSteps_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.smallRegularSteps_neBot

/--
info: 'CoreLean.WilsonLoop.StepPoint.blockSmallSteps_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.blockSmallSteps_neBot

/--
info: 'CoreLean.WilsonLoop.StepPoint.smallSteps_inf_rule_neBot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.smallSteps_inf_rule_neBot

/--
info: 'CoreLean.WilsonLoop.StepPoint.smallRegularSteps_inf_rule_neBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.smallRegularSteps_inf_rule_neBot

/--
info: 'CoreLean.WilsonLoop.StepPoint.blockSmallSteps_inf_rule_neBot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StepPoint.blockSmallSteps_inf_rule_neBot

/-! ### `Core.StepUnitData` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.coarse_stepCoordinateSets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.coarse_stepCoordinateSets

/--
info: 'CoreLean.WilsonLoop.DomainSeq.starBonds_stepCoordinateSets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.starBonds_stepCoordinateSets

/--
info: 'CoreLean.WilsonLoop.DomainSeq.config_stepData_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.config_stepData_stepBackground

/--
info: 'CoreLean.RetainedUnit.oldSeq_eq_truncate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.oldSeq_eq_truncate

/--
info: 'CoreLean.WilsonLoop.DomainSeq.oldSeq_toSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.oldSeq_toSeqDom

/--
info: 'CoreLean.WilsonLoop.DomainSeq.size_eq_N0_oldSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.size_eq_N0_oldSeq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.nn_toSeqDom_eq_L_mul_cellNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.nn_toSeqDom_eq_L_mul_cellNum

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackgroundData_eq
