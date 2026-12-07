import CoreLean.WilsonLoop.Proof.BlockAverage
import CoreLean.WilsonLoop.Proof.CentreSymmetry
import CoreLean.WilsonLoop.Proof.Coefficients
import CoreLean.WilsonLoop.Proof.ConjugateRep
import CoreLean.WilsonLoop.Proof.Construction
import CoreLean.WilsonLoop.Proof.ConstructionConstants
import CoreLean.WilsonLoop.Proof.CouplingFlow
import CoreLean.WilsonLoop.Proof.CouplingWindow
import CoreLean.WilsonLoop.Proof.Expectation
import CoreLean.WilsonLoop.Proof.FlatHolonomy
import CoreLean.WilsonLoop.Proof.FlowData
import CoreLean.WilsonLoop.Proof.Haar
import CoreLean.WilsonLoop.Proof.InverseSquare
import CoreLean.WilsonLoop.Proof.IteratedAverage
import CoreLean.WilsonLoop.Proof.LatticeInvariance
import CoreLean.WilsonLoop.Proof.LogBound
import CoreLean.WilsonLoop.Proof.Normalisation
import CoreLean.WilsonLoop.Proof.Observable
import CoreLean.WilsonLoop.Proof.Parameters
import CoreLean.WilsonLoop.Proof.PlaquetteTest
import CoreLean.WilsonLoop.Proof.ProductMeasure
import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.ReflectionPositivity
import CoreLean.WilsonLoop.Proof.ScaleSums
import CoreLean.WilsonLoop.Proof.SoftTestFunction
import CoreLean.WilsonLoop.Proof.StoppingIndex
import CoreLean.WilsonLoop.Proof.Symmetries
import CoreLean.WilsonLoop.Proof.WilsonReflection

/-!
# Axiom guards: the construction and the main theorem (`Proof/`)

`#guard_msgs` checks of `#print axioms` for the results of the other files of
`CoreLean/WilsonLoop/Proof/`: the parameters, the coupling flow and the construction, the
measures and expectations, the symmetries and reflection positivity, block and iterated averages,
and the test functions.  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.

The guards which record `sorryAx` are those of
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients`, a statement which remains to be proved,
of `CoreLean.WilsonLoop.exists_rgConstruction`, which rests on it, and of the bounds of
`Proof/FlatHolonomy.lean` in terms of `c_π`, which rest on the two statements of Lie theory
guarded in `Proof/Axioms/GaugeGroup.lean`.
-/

/-! ### `Proof.BlockAverage` -/

/--
info: 'CoreLean.WilsonLoop.measurable_blockAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_blockAverage

/--
info: 'CoreLean.WilsonLoop.integral_renorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_renorm

/--
info: 'CoreLean.WilsonLoop.renorm_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.renorm_apply_univ

/--
info: 'CoreLean.WilsonLoop.expect_eq_renormComplex_div_renorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.expect_eq_renormComplex_div_renorm

/--
info: 'CoreLean.Config.blockAverage_mem_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_mem_of_isGField

/--
info: 'CoreLean.GaugeGroup.avg_logU_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.avg_logU_mem

/--
info: 'CoreLean.GaugeGroup.beta_logU_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.beta_logU_mem_lie

/--
info: 'CoreLean.Average.avg_of_forall_loop_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.avg_of_forall_loop_eq_one

/--
info: 'CoreLean.Config.blockAverage_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_one

/--
info: 'CoreLean.WilsonLoop.blockAverage_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockAverage_one

/--
info: 'CoreLean.Average.logU_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Average.logU_one

/-! ### `Proof.CentreSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.Ensemble.expect_observable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.expect_observable_eq_zero

/--
info: 'CoreLean.WilsonLoop.RGConstruction.renormExpect_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.renormExpect_eq_zero

/-! ### `Proof.Coefficients` -/

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_lineCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_lineCoeff_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_meanLineCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_meanLineCoeff_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.summable_norm_cornerExcess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.summable_norm_cornerExcess

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_cornerCoeff_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_cornerCoeff_le

/-! ### `Proof.ConjugateRep` -/

/--
info: 'CoreLean.WilsonLoop.Ensemble.expect_observable_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.expect_observable_conj

/-! ### `Proof.Construction` -/

/--
info: 'CoreLean.WilsonLoop.exists_rgConstruction' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_rgConstruction

/--
info: 'CoreLean.WilsonLoop.exists_flowData_stepCoefficients' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_flowData_stepCoefficients

/-! ### `Proof.ConstructionConstants` -/

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.toParameters' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.toParameters

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.tube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.tube

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.step_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.step_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.cubeExp_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.cubeExp_succ_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le_succ_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.cubeSize_add_le_succ_mul_rpow

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.sq_mul_cubeSize_stoppingIndex_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.sq_mul_cubeSize_stoppingIndex_add_le

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.depthZero_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.depthZero_mono

/--
info: 'CoreLean.WilsonLoop.ConstructionConstants.pow_depthZero_succ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ConstructionConstants.pow_depthZero_succ_le

/--
info: 'CoreLean.WilsonLoop.DepthConstants.depth_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.depth_mono

/--
info: 'CoreLean.WilsonLoop.DepthConstants.pow_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.pow_depth_le

/--
info: 'CoreLean.WilsonLoop.DepthConstants.depth_le_cubeSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.depth_le_cubeSize

/--
info: 'CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le_of_isHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.zpow_neg_depth_le_of_isHistory

/--
info: 'CoreLean.WilsonLoop.DepthConstants.pow_depth_le_of_isHistory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DepthConstants.pow_depth_le_of_isHistory

/-! ### `Proof.CouplingFlow` -/

/--
info: 'CoreLean.WilsonLoop.Tube.exists_history_flow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.exists_history_flow

/--
info: 'CoreLean.WilsonLoop.Tube.exists_history_flow_of_oneLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.exists_history_flow_of_oneLoop

/--
info: 'CoreLean.WilsonLoop.flowState_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.flowState_congr

/--
info: 'CoreLean.WilsonLoop.Tube.bareInvSq_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.bareInvSq_mem

/--
info: 'CoreLean.WilsonLoop.Tube.bareInvSq_mem_of_oneLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.bareInvSq_mem_of_oneLoop

/-! ### `Proof.CouplingWindow` -/

/--
info: 'CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories

/-! ### `Proof.Expectation` -/

/--
info: 'CoreLean.WilsonLoop.gibbsWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gibbsWeight_smul

/--
info: 'CoreLean.WilsonLoop.expect_comp_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.expect_comp_smul

/-! ### `Proof.FlatHolonomy` -/

/--
info: 'CoreLean.WilsonLoop.LatticeBox.exists_conj_hol_eq_expU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.exists_conj_hol_eq_expU

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le

/--
info: 'CoreLean.WilsonLoop.LatticeBox.min_log_one_add_le_min' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.min_log_one_add_le_min

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le_of_le_log' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_toHom_hol_sub_one_le_of_le_log

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le_of_le_log' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_character_hol_sub_one_le_of_le_log

/-! ### `Proof.FlowData` -/

/--
info: 'CoreLean.WilsonLoop.FlowData.isHistory_invSq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.isHistory_invSq

/--
info: 'CoreLean.WilsonLoop.FlowData.invSq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.invSq_self

/--
info: 'CoreLean.WilsonLoop.FlowData.invSq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.invSq_succ

/--
info: 'CoreLean.WilsonLoop.FlowData.rgConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.rgConstruction

/--
info: 'CoreLean.WilsonLoop.FlowData.couplingFlow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.couplingFlow

/--
info: 'CoreLean.WilsonLoop.FlowData.hasOneLoopRate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FlowData.hasOneLoopRate

/-! ### `Proof.Haar` -/

/--
info: 'CoreLean.WilsonLoop.measurePreserving_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurePreserving_smul

/-! ### `Proof.InverseSquare` -/

/--
info: 'CoreLean.WilsonLoop.sq_div_log_zpow_neg_two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sq_div_log_zpow_neg_two_le

/--
info: 'CoreLean.WilsonLoop.rpow_le_of_le_add_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.rpow_le_of_le_add_log

/-! ### `Proof.IteratedAverage` -/

/--
info: 'CoreLean.WilsonLoop.renormPow_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.renormPow_succ

/--
info: 'CoreLean.WilsonLoop.expect_eq_renormPow_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.expect_eq_renormPow_div

/--
info: 'CoreLean.WilsonLoop.averagePow_succ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_succ'

/-! ### `Proof.LatticeInvariance` -/

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.expect_comp_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.expect_comp_pullback

/-! ### `Proof.LogBound` -/

/--
info: 'CoreLean.WilsonLoop.exp_sub_one_le_of_le_one_div_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exp_sub_one_le_of_le_one_div_ten

/--
info: 'CoreLean.WilsonLoop.le_mul_of_two_mul_sin_half_le_exp_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_mul_of_two_mul_sin_half_le_exp_sub_one

/--
info: 'CoreLean.WilsonLoop.norm_le_of_norm_exp_I_smul_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_le_of_norm_exp_I_smul_sub_one_le

/-! ### `Proof.Normalisation` -/

/--
info: 'CoreLean.WilsonLoop.Coefficients.norm_kappa_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Coefficients.norm_kappa_le

/--
info: 'CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero

/-! ### `Proof.Observable` -/

/--
info: 'CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one

/-! ### `Proof.Parameters` -/

/--
info: 'CoreLean.WilsonLoop.Parameters.rgConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Parameters.rgConstruction

/--
info: 'CoreLean.WilsonLoop.Parameters.stoppingCoupling_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Parameters.stoppingCoupling_le

/-! ### `Proof.PlaquetteTest` -/

/--
info: 'CoreLean.WilsonLoop.continuous_plaqTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_plaqTest

/--
info: 'CoreLean.WilsonLoop.sum_softPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_softPiece

/--
info: 'CoreLean.WilsonLoop.ae_softPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_softPiece

/--
info: 'CoreLean.WilsonLoop.sum_integral_softTerm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_integral_softTerm_smul

/--
info: 'CoreLean.WilsonLoop.sum_withDensityᵥ_softTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_withDensityᵥ_softTerm

/--
info: 'CoreLean.WilsonLoop.softPiece_renorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softPiece_renorm

/--
info: 'CoreLean.WilsonLoop.sum_plaquetteTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_plaquetteTerm

/--
info: 'CoreLean.WilsonLoop.sum_plaquetteTerm_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_plaquetteTerm_apply_univ

/--
info: 'CoreLean.WilsonLoop.ae_plaquetteTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_plaquetteTerm

/--
info: 'CoreLean.WilsonLoop.ae_plaquetteTerm_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_plaquetteTerm_real

/--
info: 'CoreLean.WilsonLoop.sum_numerator_plaquette' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_numerator_plaquette

/--
info: 'CoreLean.WilsonLoop.sum_bareComplexMeasure_plaquette' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_bareComplexMeasure_plaquette

/--
info: 'CoreLean.WilsonLoop.sum_renorm_plaquetteTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_renorm_plaquetteTerm

/--
info: 'CoreLean.WilsonLoop.sum_renorm_plaquetteTerm_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_renorm_plaquetteTerm_apply_univ

/--
info: 'CoreLean.WilsonLoop.sum_renormComplex_plaquette_apply_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_renormComplex_plaquette_apply_univ

/--
info: 'CoreLean.WilsonLoop.measurable_softChi_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_softChi_div

/--
info: 'CoreLean.WilsonLoop.measurable_softTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_softTerm

/--
info: 'CoreLean.WilsonLoop.softPiece_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softPiece_le

/--
info: 'CoreLean.WilsonLoop.plaqDev_swap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_swap

/--
info: 'CoreLean.WilsonLoop.plaqDev_le_of_forall_mem_plaquettesIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_le_of_forall_mem_plaquettesIn

/--
info: 'CoreLean.WilsonLoop.measurable_softProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_softProduct

/--
info: 'CoreLean.WilsonLoop.toMeasure_softExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toMeasure_softExpansion

/--
info: 'CoreLean.WilsonLoop.toMeasure_plaquetteExpansion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toMeasure_plaquetteExpansion

/--
info: 'CoreLean.WilsonLoop.plaqDev_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_one

/-! ### `Proof.ProductMeasure` -/

/--
info: 'MeasureTheory.integral_mul_conj_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_mul_conj_comp_eq

/-! ### `Proof.Reduction` -/

/--
info: 'CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of

/-! ### `Proof.ReflectionPositivity` -/

/--
info: 'CoreLean.WilsonLoop.Reflection.expect_mul_conj_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Reflection.expect_mul_conj_pullback

/--
info: 'CoreLean.WilsonLoop.Reflection.expect_sum_mul_conj_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Reflection.expect_sum_mul_conj_pullback

/-! ### `Proof.ScaleSums` -/

/--
info: 'CoreLean.WilsonLoop.tsum_scale_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_scale_mul_exp_le

/--
info: 'CoreLean.WilsonLoop.tsum_scale_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_scale_exp_le

/--
info: 'CoreLean.WilsonLoop.tsum_corner_part_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_corner_part_le

/-! ### `Proof.SoftTestFunction` -/

/--
info: 'CoreLean.WilsonLoop.sum_powerset_softTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_powerset_softTerm

/--
info: 'CoreLean.WilsonLoop.softTerm_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_ne_zero_iff

/--
info: 'CoreLean.WilsonLoop.softTerm_le_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_le_sharp

/--
info: 'CoreLean.WilsonLoop.ofReal_abs_softTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ofReal_abs_softTerm_sub_le

/--
info: 'CoreLean.WilsonLoop.continuous_softChi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_softChi

/--
info: 'CoreLean.WilsonLoop.softTerm_eq_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_eq_powersetWeight

/--
info: 'CoreLean.WilsonLoop.sharpTerm_eq_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sharpTerm_eq_powersetWeight

/--
info: 'CoreLean.WilsonLoop.softTerm_eq_powersetWeight_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_eq_powersetWeight_union

/--
info: 'CoreLean.WilsonLoop.sum_powerset_sharpTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_powerset_sharpTerm

/--
info: 'CoreLean.WilsonLoop.softTerm_eq_prod_ite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_eq_prod_ite

/--
info: 'CoreLean.WilsonLoop.abs_softTerm_sub_le_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.abs_softTerm_sub_le_sum

/--
info: 'CoreLean.WilsonLoop.abs_softTerm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.abs_softTerm_sub_le

/--
info: 'CoreLean.WilsonLoop.softProduct_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softProduct_mem_Icc

/--
info: 'CoreLean.WilsonLoop.softProduct_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softProduct_union

/--
info: 'CoreLean.WilsonLoop.softTerm_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_empty

/-! ### `Proof.StoppingIndex` -/

/--
info: 'CoreLean.WilsonLoop.StoppingData.stoppingIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.stoppingIndex_eq

/--
info: 'CoreLean.WilsonLoop.StoppingData.pow_stoppingIndex_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.pow_stoppingIndex_sub

/--
info: 'CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.cube_mul_cubeSize_stoppingIndex_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cube_mul_cubeSize_stoppingIndex_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.step_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.step_of_le

/-! ### `Proof.Symmetries` -/

/--
info: 'CoreLean.WilsonLoop.RGConstruction.renormExpect_map_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.renormExpect_map_translation

/-! ### `Proof.WilsonReflection` -/

/--
info: 'CoreLean.WilsonLoop.Reflection.posSemidef_of_inOpenHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Reflection.posSemidef_of_inOpenHalf
