import CoreLean.WilsonLoop.Proof.Adjacency
import CoreLean.WilsonLoop.Proof.Admissible
import CoreLean.WilsonLoop.Proof.AxisIntervals
import CoreLean.WilsonLoop.Proof.BentPath
import CoreLean.WilsonLoop.Proof.ChordArc
import CoreLean.WilsonLoop.Proof.ChordArcBound
import CoreLean.WilsonLoop.Proof.ChordBelowArc
import CoreLean.WilsonLoop.Proof.Construction
import CoreLean.WilsonLoop.Proof.ConstructionConstants
import CoreLean.WilsonLoop.Proof.ConvexBound
import CoreLean.WilsonLoop.Proof.CornerCount
import CoreLean.WilsonLoop.Proof.CornerIsolation
import CoreLean.WilsonLoop.Proof.Corners
import CoreLean.WilsonLoop.Proof.CouplingFlow
import CoreLean.WilsonLoop.Proof.CouplingWindow
import CoreLean.WilsonLoop.Proof.Depth
import CoreLean.WilsonLoop.Proof.EnsembleDistance
import CoreLean.WilsonLoop.Proof.FlowData
import CoreLean.WilsonLoop.Proof.FourCorners
import CoreLean.WilsonLoop.Proof.InverseSquare
import CoreLean.WilsonLoop.Proof.LengthsAtStep
import CoreLean.WilsonLoop.Proof.Lift
import CoreLean.WilsonLoop.Proof.Normalisation
import CoreLean.WilsonLoop.Proof.Refine
import CoreLean.WilsonLoop.Proof.RefineLift
import CoreLean.WilsonLoop.Proof.ScaleSums
import CoreLean.WilsonLoop.Proof.Segments
import CoreLean.WilsonLoop.Proof.Separation
import CoreLean.WilsonLoop.Proof.Tube
import CoreLean.WilsonLoop.Proof.TubeCubes
import CoreLean.WilsonLoop.Proof.TubeThresholds
import CoreLean.WilsonLoop.Proof.LoopSymmetry
import CoreLean.WilsonLoop.Proof.ReflectionPositivity
import CoreLean.WilsonLoop.Proof.CentreSymmetry
import CoreLean.WilsonLoop.Proof.WilsonReflection
import CoreLean.WilsonLoop.Proof.Symmetries
import CoreLean.WilsonLoop.Proof.SoftTestFunction
import CoreLean.WilsonLoop.Proof.BlockAverage
import CoreLean.WilsonLoop.Proof.IteratedAverage
import CoreLean.WilsonLoop.Proof.LoopsOnTorus
import CoreLean.WilsonLoop.Proof.SmallLoops
import CoreLean.WilsonLoop.Proof.SquareProperties
import CoreLean.WilsonLoop.Proof.LoopDistance
import CoreLean.WilsonLoop.Proof.SmallCubes
import CoreLean.WilsonLoop.Proof.PlaquetteTest
import CoreLean.WilsonLoop.Core.Grid
import CoreLean.WilsonLoop.Core.Localisation
import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Core.LinearSize
import CoreLean.WilsonLoop.Core.PlaquetteSites
import CoreLean.WilsonLoop.Core.StepRegions
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.FiberArgmin
import CoreLean.WilsonLoop.Core.CubeProblem
import CoreLean.WilsonLoop.Core.CubeTest
import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.WilsonLoop.Core.VariationalCovariance
import CoreLean.WilsonLoop.Core.BlockAverageLocality
import CoreLean.WilsonLoop.Core.FieldAverageDomain
import CoreLean.WilsonLoop.Core.Variational
import CoreLean.WilsonLoop.Core.MinimiserExistence
import CoreLean.WilsonLoop.Core.StraightAverages
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.AveragePlaquettes
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.Proof.TorusDist
import CoreLean.WilsonLoop.Core.SequenceNorms
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.SoftPartition
import CoreLean.WilsonLoop.ForMathlib.Data.Int.Div
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.List
import CoreLean.WilsonLoop.ForMathlib.Basic.ENNReal.AbsDiff
import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetWeight
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.GroupWithZero.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.Finset
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Sub.AbsDiff
import CoreLean.WilsonLoop.Lattice.GField
import CoreLean.WilsonLoop.Lattice.GFieldCast
import CoreLean.WilsonLoop.Lattice.ConfigCast
import CoreLean.WilsonLoop.Core.MultiscaleBridge
import CoreLean.WilsonLoop.Core.LocalAverages
import CoreLean.WilsonLoop.Core.LayerBondBridge
import CoreLean.WilsonLoop.Lattice.GFieldConfig
import CoreLean.WilsonLoop.Core.SupportedConfigBridge
import CoreLean.WilsonLoop.Core.SupportedFibreBridge
import CoreLean.WilsonLoop.Core.MinimalOrbit
import CoreLean.WilsonLoop.Core.TorusProblemBridge
import CoreLean.WilsonLoop.Core.CubeCollar
import CoreLean.WilsonLoop.Core.RegularDataBridge

/-!
# Axioms used by the proof files

The one statement which remains to be proved is
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients`.  The results below are proved from the three
standard axioms of Lean and Mathlib.  Each `#guard_msgs` fails the build if the list of axioms
of the declaration changes.
-/

/--
info: 'CoreLean.WilsonLoop.exists_rgConstruction' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_rgConstruction

/--
info: 'CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of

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
info: 'CoreLean.WilsonLoop.norm_sum_weights_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_sum_weights_le

/--
info: 'CoreLean.WilsonLoop.Tube.coupling_le_ref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.coupling_le_ref

/--
info: 'CoreLean.WilsonLoop.Tube.IsHistory.le_mul_sub_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.IsHistory.le_mul_sub_mul

/--
info: 'CoreLean.WilsonLoop.Tube.IsHistory.le_mul_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.IsHistory.le_mul_of_lt

/--
info: 'CoreLean.WilsonLoop.tsum_corner_part_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_corner_part_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cubeExp_succ_le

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
info: 'CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories

/--
info: 'CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le

/--
info: 'CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le_rpow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.IsHistory.log_rpow_le_rpow_mul

/--
info: 'CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval

/--
info: 'CoreLean.WilsonLoop.Loop.dir_ne_of_mem_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.dir_ne_of_mem_corners

/--
info: 'CoreLean.WilsonLoop.Loop.le_shortestSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_shortestSegment

/--
info: 'CoreLean.WilsonLoop.Tube.threshold_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.threshold_le

/--
info: 'CoreLean.WilsonLoop.Tube.isHistory_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.isHistory_upper

/--
info: 'CoreLean.WilsonLoop.Loop.mod_eq_of_liftSite_add_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.mod_eq_of_liftSite_add_eq

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.point_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.point_eq

/--
info: 'CoreLean.WilsonLoop.Loop.le_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_separation

/--
info: 'CoreLean.WilsonLoop.Loop.min_le_cornerIsolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.min_le_cornerIsolation

/--
info: 'CoreLean.WilsonLoop.Loop.refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.refine

/--
info: 'CoreLean.WilsonLoop.Loop.le_shortestSegment_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_shortestSegment_refine

/--
info: 'CoreLean.WilsonLoop.Loop.le_separation_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_separation_refine

/--
info: 'CoreLean.WilsonLoop.Loop.min_le_cornerIsolation_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.min_le_cornerIsolation_refine

/--
info: 'CoreLean.WilsonLoop.Ensemble.le_dist_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.le_dist_refine

/--
info: 'CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.sq_mul_cubeSize_stoppingIndex_add_le

/--
info: 'CoreLean.WilsonLoop.Loop.count_orients_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.count_orients_eq

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.card_le

/--
info: 'CoreLean.WilsonLoop.Loop.length_corners_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.length_corners_mul_le

/--
info: 'CoreLean.WilsonLoop.Coefficients.norm_kappa_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Coefficients.norm_kappa_le

/--
info: 'CoreLean.WilsonLoop.Loop.torusDist_point_le_arcDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.torusDist_point_le_arcDist

/--
info: 'CoreLean.WilsonLoop.Loop.perimeter_eq_of_no_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.perimeter_eq_of_no_corner

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.sub_lt

/--
info: 'CoreLean.WilsonLoop.Loop.separation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_le

/--
info: 'CoreLean.WilsonLoop.Loop.cornerIsolation_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.cornerIsolation_pos

/--
info: 'CoreLean.WilsonLoop.Loop.isolationRatio_refine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.isolationRatio_refine_le

/--
info: 'CoreLean.WilsonLoop.Loop.four_le_length_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.four_le_length_corners

/--
info: 'CoreLean.WilsonLoop.Loop.four_mul_shortestSegment_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.four_mul_shortestSegment_le

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.torusDist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.torusDist_le

/--
info: 'CoreLean.WilsonLoop.Loop.even_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.even_perimeter

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.half_le_torusDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.half_le_torusDist

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist_point

/--
info: 'CoreLean.WilsonLoop.Loop.point_eq_point_add_of_mod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.point_eq_point_add_of_mod_eq

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_max

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_refine_half_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_refine_half_perimeter

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff

/--
info: 'CoreLean.WilsonLoop.Ensemble.admissible_refine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.admissible_refine_iff

/--
info: 'CoreLean.WilsonLoop.Loop.shortestSegment_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.shortestSegment_refine

/--
info: 'CoreLean.WilsonLoop.Loop.separation_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_refine

/--
info: 'CoreLean.WilsonLoop.Loop.cornerIsolation_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.cornerIsolation_refine

/--
info: 'CoreLean.WilsonLoop.Loop.isolationRatio_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.isolationRatio_refine

/--
info: 'CoreLean.WilsonLoop.torusDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_smul

/--
info: 'CoreLean.WilsonLoop.Ensemble.admissible_of_perimeter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.admissible_of_perimeter_le

/--
info: 'CoreLean.WilsonLoop.Loop.diam_le_half_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.diam_le_half_of_closed

/--
info: 'CoreLean.WilsonLoop.StoppingData.lengths_at_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.lengths_at_step

/--
info: 'CoreLean.WilsonLoop.StoppingData.le_dist_at_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.le_dist_at_step

/--
info: 'CoreLean.WilsonLoop.Loop.point_add_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.point_add_perimeter

/--
info: 'CoreLean.WilsonLoop.Loop.card_corners_sub_one_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.card_corners_sub_one_mul_le

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_in

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_out' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_out

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.min_le_dist_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.min_le_dist_in

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.exists_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.exists_arc_le

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt

/--
info: 'CoreLean.WilsonLoop.StoppingData.depthZero_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.depthZero_spec

/--
info: 'CoreLean.WilsonLoop.StoppingData.depthZero_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.depthZero_mono

/--
info: 'CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow

/--
info: 'CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le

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

/--
info: 'CoreLean.WilsonLoop.Tube.log_upper_le_log_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.log_upper_le_log_add

/--
info: 'CoreLean.WilsonLoop.Tube.toStoppingData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.toStoppingData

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
info: 'CoreLean.WilsonLoop.exists_flowData_stepCoefficients' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_flowData_stepCoefficients

/--
info: 'CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.normalisation_ne_zero

/--
info: 'CoreLean.WilsonLoop.Tube.threshold_le_mul_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.threshold_le_mul_sqrt

/--
info: 'CoreLean.WilsonLoop.Tube.threshold_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.threshold_add_le

/--
info: 'CoreLean.WilsonLoop.Tube.one_add_rpow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.one_add_rpow_le

/--
info: 'CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.norm_expect_observable_le_one

/--
info: 'CoreLean.WilsonLoop.LatticeSymm.expect_comp_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeSymm.expect_comp_pullback

/--
info: 'CoreLean.WilsonLoop.Ensemble.expect_observable_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.expect_observable_map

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

/--
info: 'CoreLean.WilsonLoop.Reflection.posSemidef_of_inOpenHalf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Reflection.posSemidef_of_inOpenHalf

/--
info: 'CoreLean.WilsonLoop.RGConstruction.renormExpect_map_translation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RGConstruction.renormExpect_map_translation

/--
info: 'CoreLean.WilsonLoop.Ensemble.expect_observable_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.expect_observable_conj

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
info: 'CoreLean.WilsonLoop.StoppingData.depth_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.depth_mono

/--
info: 'CoreLean.WilsonLoop.StoppingData.pow_depth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.pow_depth_le

/--
info: 'CoreLean.WilsonLoop.StoppingData.depth_le_cubeSize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.depth_le_cubeSize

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
info: 'CoreLean.WilsonLoop.Loop.IsSegment.mod_eq_of_shares_two_corners' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.mod_eq_of_shares_two_corners

/--
info: 'CoreLean.WilsonLoop.Loop.disjoint_of_mem_unfoldingSegments' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.disjoint_of_mem_unfoldingSegments

/--
info: 'CoreLean.WilsonLoop.Loop.separation_le_sub_shortestSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_le_sub_shortestSegment

/--
info: 'CoreLean.WilsonLoop.Loop.cornerIsolation_le_div_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.cornerIsolation_le_div_three

/--
info: 'CoreLean.WilsonLoop.Loop.separation_eq_of_no_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_eq_of_no_corner

/--
info: 'CoreLean.WilsonLoop.Loop.LiftChordArcLE.two_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.LiftChordArcLE.two_le

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_iff_liftChordArcLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_iff_liftChordArcLE

/--
info: 'CoreLean.WilsonLoop.Loop.torusDist_point_eq_dist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.torusDist_point_eq_dist

/--
info: 'CoreLean.WilsonLoop.Loop.separation_eq_liftSeparation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_eq_liftSeparation

/--
info: 'CoreLean.WilsonLoop.Loop.cornerIsolation_eq_liftCornerIsolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.cornerIsolation_eq_liftCornerIsolation

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_max_cornerIsolation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_max_cornerIsolation

/--
info: 'CoreLean.WilsonLoop.Loop.card_cornerIndices_le_div_cornerIsolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.card_cornerIndices_le_div_cornerIsolation

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.card_sites_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.card_sites_le

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.card_bonds_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.card_bonds_le

/--
info: 'CoreLean.WilsonLoop.Loop.le_dist_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_dist_of_dvd

/--
info: 'CoreLean.WilsonLoop.Loop.le_torusDist_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_torusDist_of_dvd

/--
info: 'CoreLean.WilsonLoop.Loop.card_sites_le_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.card_sites_le_of_dist_le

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
info: 'CoreLean.WilsonLoop.CubeGrid.mem_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.mem_sites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.existsUnique_mem_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.existsUnique_mem_sites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.card_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.card_sites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.parent_cubeOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.parent_cubeOf

/--
info: 'CoreLean.WilsonLoop.CubeGrid.sites_eq_unionSites_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.sites_eq_unionSites_children

/--
info: 'CoreLean.WilsonLoop.CubeGrid.card_children' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.card_children

/--
info: 'CoreLean.WilsonLoop.CubeGrid.card_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.card_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.cover_subset_iff_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.cover_subset_iff_unionSites

/--
info: 'CoreLean.WilsonLoop.Cubes.mem_enlargeIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.mem_enlargeIter

/--
info: 'CoreLean.WilsonLoop.Cubes.enlargeIter_enlargeIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlargeIter_enlargeIter

/--
info: 'CoreLean.WilsonLoop.Cubes.mem_shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.mem_shrink

/--
info: 'CoreLean.WilsonLoop.Cubes.enlargeIter_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlargeIter_subset_iff

/--
info: 'CoreLean.WilsonLoop.Cubes.enlargeIter_shrink_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlargeIter_shrink_subset

/--
info: 'CoreLean.WilsonLoop.Cubes.compl_shrink' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.compl_shrink

/--
info: 'CoreLean.WilsonLoop.Cubes.touch_of_adj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.touch_of_adj

/--
info: 'CoreLean.WilsonLoop.CubeGrid.Near.parent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.Near.parent

/--
info: 'CoreLean.WilsonLoop.CubeGrid.unionSites_enlargeIter_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.unionSites_enlargeIter_refine

/--
info: 'CoreLean.WilsonLoop.CubeGrid.mem_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.mem_meet

/--
info: 'CoreLean.WilsonLoop.Cubes.touch_iff_grid_touch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.touch_iff_grid_touch

/--
info: 'CoreLean.WilsonLoop.Cubes.IsConn.enlargeIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.IsConn.enlargeIter

/--
info: 'CoreLean.WilsonLoop.Cubes.isConn_component' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.isConn_component

/--
info: 'CoreLean.WilsonLoop.Cubes.components_eq_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.components_eq_singleton

/--
info: 'CoreLean.WilsonLoop.CubeGrid.linSizeRel_of_isConn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.linSizeRel_of_isConn

/--
info: 'CoreLean.WilsonLoop.enlargedSites_eq_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.enlargedSites_eq_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.distGE_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.distGE_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsUnion.of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsUnion.of_dvd

/--
info: 'CoreLean.WilsonLoop.DomainSeq.existsUnique_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.existsUnique_layer

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unionSites_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unionSites_layer

/--
info: 'CoreLean.WilsonLoop.Cubes.cascadeStep_cascadeLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.cascadeStep_cascadeLimit

/--
info: 'CoreLean.WilsonLoop.Cubes.disjoint_enlarge_cascadeLimit_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.disjoint_enlarge_cascadeLimit_bad

/--
info: 'CoreLean.WilsonLoop.Label.toDomainSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.toDomainSeq

/--
info: 'CoreLean.WilsonLoop.Label.distGE_newΩ_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.distGE_newΩ_Z

/--
info: 'CoreLean.WilsonLoop.Label.distGE_newΩ_P' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.distGE_newΩ_P

/--
info: 'CoreLean.WilsonLoop.Label.distGE_newΩ_Q' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.distGE_newΩ_Q

/--
info: 'CoreLean.WilsonLoop.Label.newΩ_subset_D₃' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.newΩ_subset_D₃

/--
info: 'CoreLean.WilsonLoop.Label.StepChoice.distGE_bad_newΛ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.StepChoice.distGE_bad_newΛ

/--
info: 'CoreLean.WilsonLoop.Label.step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.step

/--
info: 'CoreLean.WilsonLoop.Label.step_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.step_separated

/--
info: 'CoreLean.WilsonLoop.Label.step_confinedRelics' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.step_confinedRelics

/--
info: 'CoreLean.WilsonLoop.minimalSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSeq

/--
info: 'CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.Ω_one_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.Ω_one_subset

/--
info: 'CoreLean.WilsonLoop.isClosed_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_regularFields

/--
info: 'CoreLean.WilsonLoop.gauge_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.SupportField.action_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.action_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_univ

/--
info: 'CoreLean.WilsonLoop.SupportField.current_extend_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.current_extend_congr

/--
info: 'CoreLean.WilsonLoop.isClosed_avgDomain_and_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_avgDomain_and_continuousOn

/--
info: 'CoreLean.WilsonLoop.isClosed_constraintSet_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_constraintSet_inter

/--
info: 'CoreLean.WilsonLoop.exists_isMinimal_of_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimal_of_nonempty

/--
info: 'CoreLean.WilsonLoop.isCompact_setOf_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCompact_setOf_isMinimal

/--
info: 'CoreLean.WilsonLoop.cubePlaqValue_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubePlaqValue_gauge

/--
info: 'CoreLean.WilsonLoop.cubeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest

/--
info: 'CoreLean.WilsonLoop.isClosed_cubeGraph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_cubeGraph

/--
info: 'CoreLean.WilsonLoop.measurable_cubeTest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_cubeTest

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_forall_gauge

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.exists_cubeTest_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_cubeTest_eq

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.minimiserExists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.minimiserExists

/--
info: 'CoreLean.WilsonLoop.sum_cubeSoftPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_cubeSoftPiece

/--
info: 'CoreLean.WilsonLoop.ae_cubeSoftPiece_passed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ae_cubeSoftPiece_passed

/--
info: 'CoreLean.WilsonLoop.cubeSoftPiece_renorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeSoftPiece_renorm

/--
info: 'CoreLean.WilsonLoop.cubeTest_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_gauge

/--
info: 'CoreLean.WilsonLoop.isMinimal_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_gauge_iff

/--
info: 'CoreLean.WilsonLoop.averagePow_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_gauge

/--
info: 'CoreLean.WilsonLoop.blockAverage_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockAverage_gauge

/--
info: 'CoreLean.WilsonLoop.averagePow_gridExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_gridExt

/--
info: 'CoreLean.WilsonLoop.cubeData_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeData_self

/--
info: 'CoreLean.WilsonLoop.cubeData_eq_gridExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeData_eq_gridExt

/--
info: 'CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.continuousOn_blockAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_blockAverage_apply

/--
info: 'CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt

/--
info: 'CoreLean.WilsonLoop.averagePow_succ'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.averagePow_succ'

/--
info: 'CoreLean.WilsonLoop.fieldAverage_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_succ

/--
info: 'CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_fineAvgDomainOn_and_continuousOn

/--
info: 'CoreLean.WilsonLoop.isClosed_avgDomainOn_inter_fieldsWithData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_avgDomainOn_inter_fieldsWithData

/--
info: 'CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.straightExt_mem_fineAvgDomainOn

/--
info: 'CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff

/--
info: 'CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.plaqDev_blockAverage_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_blockAverage_le

/--
info: 'CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn

/--
info: 'CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_small

/--
info: 'CoreLean.WilsonLoop.Scales.bondCells_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondCells_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred

/--
info: 'CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_mul_pow

/--
info: 'CoreLean.WilsonLoop.isClosed_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isClosed_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_fieldAverage_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff

/--
info: 'CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_succ_le

/--
info: 'CoreLean.WilsonLoop.regAvgSmallConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regAvgSmallConst_pos

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_le_pow

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_of_cells

/--
info: 'CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_cells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_fieldAverage_le_two_mul_of_cells

/--
info: 'CoreLean.WilsonLoop.extend_mem_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.extend_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.continuousOn_fieldAverage_bondCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_fieldAverage_bondCells

/--
info: 'CoreLean.WilsonLoop.straightExt_mem_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.straightExt_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.fineAvgDomainOn_subset_layerAvgDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineAvgDomainOn_subset_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.layerAvgDomain_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerAvgDomain_anti

/--
info: 'CoreLean.WilsonLoop.fineAvgDomainOn_subset_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineAvgDomainOn_subset_of_subset

/--
info: 'CoreLean.Blocks.dinf_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.dinf_le_iff

/--
info: 'CoreLean.Blocks.dinf_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.dinf_eq_zero

/--
info: 'CoreLean.Blocks.dinf_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.dinf_le_half

/--
info: 'CoreLean.WilsonLoop.mem_siteBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_siteBox

/--
info: 'CoreLean.WilsonLoop.siteBox_eq_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.siteBox_eq_univ

/--
info: 'CoreLean.WilsonLoop.CubeGrid.sites_ofSide' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.sites_ofSide

/--
info: 'CoreLean.WilsonLoop.CubeGrid.sites_ofSide_subset_enlargedSites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.sites_ofSide_subset_enlargedSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.dinf_centre_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.dinf_centre_le

/--
info: 'CoreLean.WilsonLoop.Scales.dinf_centre_le_of_mem_bondCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.dinf_centre_le_of_mem_bondCells

/--
info: 'CoreLean.WilsonLoop.torusDist_eq_dist_projT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_eq_dist_projT

/--
info: 'CoreLean.WilsonLoop.torusDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_triangle

/--
info: 'CoreLean.WilsonLoop.torusDist_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_comm

/--
info: 'CoreLean.WilsonLoop.torusDist_add_periodShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_add_periodShift

/--
info: 'CoreLean.WilsonLoop.torusDist_intCast_eq_dinf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_intCast_eq_dinf

/--
info: 'CoreLean.WilsonLoop.torusDist_val_eq_dinf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_val_eq_dinf

/--
info: 'CoreLean.Blocks.dinf_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.dinf_self

/--
info: 'CoreLean.WilsonLoop.Cubes.near_iff'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.near_iff'

/--
info: 'MeasureTheory.Measure.isMulInvariant_eq_of_measure_univ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.isMulInvariant_eq_of_measure_univ_eq

/--
info: 'MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.compactSpace_of_isMulLeftInvariant

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_compactSpace

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_compactSpace

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isFiniteMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isMulRightInvariant_of_isFiniteMeasure

/--
info: 'MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isFiniteMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.IsHaarMeasure.isInvInvariant_of_isFiniteMeasure

/--
info: 'Units.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.instSecondCountableTopology

/--
info: 'MulOpposite.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MulOpposite.instSecondCountableTopology

/--
info: 'Matrix.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.instSecondCountableTopology

/--
info: 'MeasureTheory.measurePreserving_curry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_curry

/--
info: 'MeasureTheory.measurePreserving_piCurry' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_piCurry

/--
info: 'Measurable.set_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Measurable.set_piecewise

/--
info: 'MeasurableEquiv.coe_piCongrLeft_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasurableEquiv.coe_piCongrLeft_symm

/--
info: 'MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.MeasurePreserving.integral_comp_of_aestronglyMeasurable

/--
info: 'MeasureTheory.integral_mul_conj_comp_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.integral_mul_conj_comp_eq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing

/--
info: 'CoreLean.WilsonLoop.isMul_blockCtr' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMul_blockCtr

/--
info: 'CoreLean.WilsonLoop.blockCtr_blockIdx_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockCtr_blockIdx_eq_self_iff

/--
info: 'CoreLean.WilsonLoop.blockCtr_blockIdx_eq_cen1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockCtr_blockIdx_eq_cen1

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isMul_centre' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isMul_centre

/--
info: 'CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_eq_self_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.mem_range_centre_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.mem_range_centre_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_eq_cen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_eq_cen

/--
info: 'CoreLean.WilsonLoop.CubeGrid.inLat_centre' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.inLat_centre

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cubeOf_grid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cubeOf_grid

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cubeOf_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cubeOf_cells

/--
info: 'CoreLean.WilsonLoop.Scales.mem_range_centre_cells_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_range_centre_cells_iff

/--
info: 'CoreLean.Blocks.DomSeq.mem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.mem_B

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toDomSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toDomSeq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Ω_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Ω_anti

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_sdiff_iff_eq_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_sdiff_iff_eq_sc

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_sdiff_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_sdiff_sc

/--
info: 'CoreLean.WilsonLoop.DomainSeq.existsUnique_mem_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.existsUnique_mem_sdiff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_layer_iff_centre_mem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_layer_iff_centre_mem_B

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_B_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_B_iff

/--
info: 'CoreLean.Blocks.inLat_cen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.inLat_cen

/--
info: 'CoreLean.Blocks.cen_eq_self_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.cen_eq_self_iff

/--
info: 'Int.add_one_ediv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Int.add_one_ediv

/--
info: 'Int.ediv_sub_sub_one_ediv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Int.ediv_sub_sub_one_ediv

/--
info: 'List.norm_sum_le_length_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms List.norm_sum_le_length_mul

/--
info: 'zpow_le_zpow_left_of_nonpos₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms zpow_le_zpow_left_of_nonpos₀

/--
info: 'Finset.abs_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.abs_prod_sub_prod_le

/--
info: 'Finset.norm_prod_sub_prod_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.norm_prod_sub_prod_le

/--
info: 'Finset.sum_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.sum_powersetWeight

/--
info: 'Finset.powersetWeight_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_ne_zero_iff

/--
info: 'Finset.powersetWeight_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_mem_Icc

/--
info: 'Finset.abs_powersetWeight_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.abs_powersetWeight_sub_le

/--
info: 'ENNReal.absDiff_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_div

/--
info: 'Finset.measurable_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.measurable_powersetWeight

/--
info: 'MeasureTheory.Measure.sum_withDensity_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.sum_withDensity_powersetWeight

/--
info: 'MeasureTheory.Measure.withDensity_powersetWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.Measure.withDensity_powersetWeight_le

/--
info: 'MeasureTheory.ae_withDensity_powersetWeight_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.ae_withDensity_powersetWeight_ne_zero

/--
info: 'MeasureTheory.sum_integral_powersetWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.sum_integral_powersetWeight_smul

/--
info: 'MeasureTheory.sum_withDensityᵥ_powersetWeight_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.sum_withDensityᵥ_powersetWeight_smul

/--
info: 'CoreLean.WilsonLoop.softTerm_eq_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.softTerm_eq_powersetWeight

/--
info: 'CoreLean.WilsonLoop.measurable_softChi_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_softChi_div

/--
info: 'MeasureTheory.measurePreserving_prodMk_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_prodMk_piecewise

/--
info: 'MeasureTheory.measurePreserving_prodMk_piecewise_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MeasureTheory.measurePreserving_prodMk_piecewise_self

/--
info: 'measurable_set_piecewise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_set_piecewise

/--
info: 'Subtype.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Subtype.instSecondCountableTopology

/--
info: 'Measurable.measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Measurable.measurableSet_graph

/--
info: 'measurable_of_measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_of_measurableSet_graph

/--
info: 'measurable_iff_measurableSet_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms measurable_iff_measurableSet_graph

/--
info: 'SetRel.isClosed_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_preimage

/--
info: 'SetRel.isClosed_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_dom

/--
info: 'SetRel.fiberArgmin_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgmin_nonempty_iff

/--
info: 'SetRel.isCompact_fiberArgmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isCompact_fiberArgmin

/--
info: 'SetRel.lowerSemicontinuous_fiberInf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.lowerSemicontinuous_fiberInf

/--
info: 'SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop

/--
info: 'SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup

/--
info: 'SetRel.fiberArgminSupOrTop_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgminSupOrTop_eq_of_equiv

/--
info: 'SetRel.measurableSet_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurableSet_preimage

/--
info: 'SetRel.measurable_fiberSublevelSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberSublevelSup

/--
info: 'SetRel.measurable_fiberArgminSupOrTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberArgminSupOrTop

/--
info: 'SetRel.measurable_fiberArgminSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_fiberArgminSup

/--
info: 'SetRel.measurable_of_mem_fiberArgmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.measurable_of_mem_fiberArgmin

/--
info: 'SetRel.mem_fiberArgmin' does not depend on any axioms
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin

/--
info: 'SetRel.mem_fiberArgmin_iff_isMinOn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin_iff_isMinOn

/--
info: 'SetRel.preimage_eq_image_fst' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.preimage_eq_image_fst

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

/--
info: 'CoreLean.WilsonLoop.add_two_sq_le_four_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.add_two_sq_le_four_mul_pow

/--
info: 'Finset.powersetWeight_eq_prod_inter_mul_prod_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_eq_prod_inter_mul_prod_sdiff

/--
info: 'Finset.powersetWeight_eq_prod_mul_prod_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_eq_prod_mul_prod_sdiff

/--
info: 'Finset.sum_powersetWeight_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.sum_powersetWeight_univ

/--
info: 'Finset.powersetWeight_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_inter

/--
info: 'Finset.powersetWeight_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_nonneg

/--
info: 'Finset.powersetWeight_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.powersetWeight_le_one

/--
info: 'Finset.aemeasurable_powersetWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Finset.aemeasurable_powersetWeight

/--
info: 'absDiff_eq_zero' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_eq_zero

/--
info: 'absDiff_triangle' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms absDiff_triangle

/--
info: 'absDiff_eq_max' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_eq_max

/--
info: 'absDiff_of_le' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_of_le

/--
info: 'absDiff_of_ge' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms absDiff_of_ge

/--
info: 'NNReal.absDiff_eq_nndist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NNReal.absDiff_eq_nndist

/--
info: 'ENNReal.coe_absDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.coe_absDiff

/--
info: 'ENNReal.absDiff_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_coe

/--
info: 'ENNReal.absDiff_of_ne_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_of_ne_top

/--
info: 'ENNReal.absDiff_top_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_top_left

/--
info: 'ENNReal.absDiff_top_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ENNReal.absDiff_top_right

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
info: 'CoreLean.WilsonLoop.GaugeTransform.ext' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.ext

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.comp_smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.comp_smul

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.smul_apply_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.smul_apply_eq_iff

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.continuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.continuous_apply

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_apply

/--
info: 'CoreLean.Config.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.smul_eq_gauge

/--
info: 'CoreLean.Config.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.gauge_eq_smul

/--
info: 'CoreLean.Config.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.val_smul

/--
info: 'CoreLean.WilsonLoop.GField.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.ext

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_injective

/--
info: 'CoreLean.WilsonLoop.GField.hol_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hol_cons

/--
info: 'CoreLean.WilsonLoop.GField.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.GField.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_eq_smul

/--
info: 'CoreLean.WilsonLoop.GField.gauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_one

/--
info: 'CoreLean.WilsonLoop.GField.gauge_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_gauge

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_smul

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.GField.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.val_smul

/--
info: 'CoreLean.WilsonLoop.GField.hol_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hol_smul

/--
info: 'CoreLean.WilsonLoop.Loop.hol_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.hol_smul

/--
info: 'CoreLean.WilsonLoop.Ensemble.observable_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.observable_smul

/--
info: 'CoreLean.WilsonLoop.SupportField.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.gauge_eq_smul

/--
info: 'CoreLean.WilsonLoop.SupportField.restrict_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.restrict_smul

/--
info: 'CoreLean.WilsonLoop.SupportField.extend_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.extend_smul

/--
info: 'CoreLean.WilsonLoop.Data.gauge_apply_of_not_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_apply_of_not_le

/--
info: 'CoreLean.WilsonLoop.Data.gauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_one

/--
info: 'CoreLean.WilsonLoop.Data.gauge_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_gauge

/--
info: 'CoreLean.WilsonLoop.Data.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.Data.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_eq_smul

/--
info: 'CoreLean.WilsonLoop.measurePreserving_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurePreserving_smul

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

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.smul_def' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.smul_def

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.map_id' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.map_id

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.map_comp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.map_comp

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_coe

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_ofFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_ofFun

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.equivFun_apply' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.equivFun_apply

/--
info: 'CoreLean.Config.cast_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_apply

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_cast

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_apply

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_inBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_inBall

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_LogM_of_avgLoopsAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_LogM_of_avgLoopsAt

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_LogM_of_avgLoopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_LogM_of_avgLoopsIn

/--
info: 'CoreLean.MultiscaleAverages.Mpow_LogM_of_avgLoopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_LogM_of_avgLoopsIn

/--
info: 'CoreLean.WilsonLoop.toConfig_blockAverage_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_blockAverage_cast

/--
info: 'CoreLean.WilsonLoop.toConfig_blockAverage_eq_Mcfg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_blockAverage_eq_Mcfg

/--
info: 'CoreLean.WilsonLoop.fineSize_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineSize_nn

/--
info: 'CoreLean.WilsonLoop.toConfig_averagePow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_averagePow

/--
info: 'CoreLean.WilsonLoop.toConfig_averagePow_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_averagePow_cast

/--
info: 'CoreLean.WilsonLoop.mem_avgDomain_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_avgDomain_succ_iff

/--
info: 'CoreLean.WilsonLoop.mem_avgDomain_iff_Mpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_avgDomain_iff_Mpow

/--
info: 'CoreLean.WilsonLoop.toConfig_averagePow_eq_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_averagePow_eq_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.toConfig_averagePow_cast_eq_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_averagePow_cast_eq_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.up_eq_scaleSite' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.up_eq_scaleSite

/--
info: 'CoreLean.WilsonLoop.coarseIncl_cast_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coarseIncl_cast_apply

/--
info: 'CoreLean.WilsonLoop.coarseIncl_succ_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coarseIncl_succ_cast

/--
info: 'CoreLean.WilsonLoop.Scales.cellNum_eq_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cellNum_eq_nn

/--
info: 'CoreLean.WilsonLoop.Scales.size_eq_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.size_eq_nn

/--
info: 'CoreLean.WilsonLoop.toConfig_fieldAverage_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_fieldAverage_cast

/--
info: 'CoreLean.WilsonLoop.toConfig_fieldAverage_cast_eq_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_fieldAverage_cast_eq_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.toConfig_blockAverage_cellNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toConfig_blockAverage_cellNum

/--
info: 'CoreLean.AverageHolo.avgG_natCast_mul_eq_avgG_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.avgG_natCast_mul_eq_avgG_cast

/--
info: 'CoreLean.WilsonLoop.mul_eq_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mul_eq_nn

/--
info: 'CoreLean.WilsonLoop.fineSize_eq_nn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fineSize_eq_nn

/--
info: 'CoreLean.Site.cast_eq_natCast_val' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_eq_natCast_val

/--
info: 'CoreLean.Site.cast_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_add

/--
info: 'CoreLean.Site.cast_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_unit

/--
info: 'CoreLean.Site.cast_cast' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_cast

/--
info: 'CoreLean.Site.cast_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_injective

/--
info: 'CoreLean.Config.cast_apply_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_apply_cast

/--
info: 'CoreLean.Config.avgLoopsAt_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.avgLoopsAt_cast_iff

/--
info: 'CoreLean.WilsonLoop.blockPair_cast_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_cast_iff

/--
info: 'CoreLean.WilsonLoop.avgG_scaleSite_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgG_scaleSite_congr

/--
info: 'CoreLean.WilsonLoop.Scales.two_le_cellNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_le_cellNum

/--
info: 'CoreLean.MultiscaleAverages.two_le_nn' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.two_le_nn

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_apply_congr

/--
info: 'CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone

/--
info: 'CoreLean.WilsonLoop.Scales.centre_cast_mem_of_blockPair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centre_cast_mem_of_blockPair

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_bondCells

/--
info: 'CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldAverage_apply_eq_Mpow_LogM_of_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.mem_fieldsWithData_iff_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_fieldsWithData_iff_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.AverageHolo.avgG_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.avgG_congr

/--
info: 'CoreLean.RelativeAverage.avgM_eq_avgG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.avgM_eq_avgG

/--
info: 'CoreLean.Lattices.le_setDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.le_setDist

/--
info: 'CoreLean.Lattices.emb_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.emb_cast

/--
info: 'CoreLean.Blocks.DomSeq.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.ext

/--
info: 'CoreLean.Blocks.DomSeq.mem_cast_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.mem_cast_Ω

/--
info: 'CoreLean.WilsonLoop.Scales.emb_mem_cell_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.emb_mem_cell_iff

/--
info: 'CoreLean.WilsonLoop.Scales.emb_mem_Δ_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.emb_mem_Δ_zero_iff

/--
info: 'CoreLean.WilsonLoop.Scales.emb_mem_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.emb_mem_toTorus

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_injective

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_univ

/--
info: 'CoreLean.WilsonLoop.Scales.compl_toTorus_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.compl_toTorus_subset

/--
info: 'CoreLean.WilsonLoop.Scales.le_dist_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.le_dist_of_distGE

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_sites

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_eq_biUnion_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_eq_biUnion_cell

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_toTorus_eq_biUnion_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_toTorus_eq_biUnion_cell

/--
info: 'CoreLean.WilsonLoop.DomainSeq.lt_setDist_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.lt_setDist_toTorus

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toSeqDom

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ef_mem_toSeqDom_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ef_mem_toSeqDom_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_toSeqDom_toDomSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_toSeqDom_toDomSeq_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toSeqDom_toDomSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toSeqDom_toDomSeq

/--
info: 'CoreLean.Lattices.coe_val_mul_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.coe_val_mul_eta

/--
info: 'CoreLean.SequenceIndex.step_eq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceIndex.step_eq_single

/--
info: 'CoreLean.WilsonLoop.Scales.val_centre_cells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.val_centre_cells

/--
info: 'CoreLean.WilsonLoop.Scales.emb_centre_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.emb_centre_add_unit

/--
info: 'CoreLean.WilsonLoop.DomainSeq.crd_emb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.crd_emb

/--
info: 'CoreLean.WilsonLoop.DomainSeq.crd_emb_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.crd_emb_centre

/--
info: 'CoreLean.WilsonLoop.DomainSeq.emb_centre_crd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.emb_centre_crd

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isLayerBond_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isLayerBond_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_lbondSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_lbondSite

/--
info: 'CoreLean.WilsonLoop.DomainSeq.lbondSite_toLBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.lbondSite_toLBond

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerBondEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerBondEquiv

/--
info: 'CoreLean.WilsonLoop.Data.toLayer_toLBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.toLayer_toLBond

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerData_toLBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerData_toLBond

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerData_eq_toLayer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerData_eq_toLayer_iff

/--
info: 'CoreLean.LatticeKappa.isGField_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticeKappa.isGField_cast

/--
info: 'CoreLean.WilsonLoop.GField.isGField_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.isGField_toConfig

/--
info: 'CoreLean.WilsonLoop.GField.range_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.range_toConfig

/--
info: 'CoreLean.WilsonLoop.GField.equivIsGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.equivIsGField

/--
info: 'CoreLean.Site.val_cast_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.val_cast_apply

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_toSeqDom_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_toSeqDom_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.emb_mem_toSeqDom_Ω'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.emb_mem_toSeqDom_Ω'

/--
info: 'CoreLean.WilsonLoop.GField.ofConfig_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.ofConfig_toConfig

/--
info: 'CoreLean.Site.sum_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.sum_cast

/--
info: 'CoreLean.Site.forall_cast' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.forall_cast

/--
info: 'CoreLean.Site.image_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.image_cast

/--
info: 'CoreLean.Config.cast_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_gauge

/--
info: 'CoreLean.plaq_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.plaq_cast

/--
info: 'CoreLean.actionTerm_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.actionTerm_cast

/--
info: 'CoreLean.LatticePaths.plaqIn_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.plaqIn_image_cast

/--
info: 'CoreLean.SupportCont.six_plaqIn_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SupportCont.six_plaqIn_image_cast

/--
info: 'CoreLean.SequenceOperators.cast_mem_bondsOf_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.cast_mem_bondsOf_image_cast

/--
info: 'CoreLean.BlockHolonomies.plaqBoundHS_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.plaqBoundHS_cast_iff

/--
info: 'CoreLean.current_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.current_cast

/--
info: 'CoreLean.WilsonLoop.plaqIn_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqIn_coe_iff

/--
info: 'CoreLean.WilsonLoop.six_plaqIn_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.six_plaqIn_coe_iff

/--
info: 'CoreLean.WilsonLoop.mem_bondsOf_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_bondsOf_coe_iff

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
info: 'CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff

/--
info: 'CoreLean.WilsonLoop.cast_mem_supportBondSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cast_mem_supportBondSet

/--
info: 'CoreLean.WilsonLoop.mem_supportBondSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_supportBondSet_iff

/--
info: 'CoreLean.WilsonLoop.bondsInEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondsInEquiv

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_injective

/--
info: 'CoreLean.WilsonLoop.SupportField.range_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.range_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.equivSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.equivSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.continuous_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.continuous_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_restrict

/--
info: 'CoreLean.WilsonLoop.SupportField.supportedConfigValue_toSupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.supportedConfigValue_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.action_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_eq_sum

/--
info: 'CoreLean.WilsonLoop.SupportField.supportAction_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.supportAction_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_smul

/--
info: 'CoreLean.WilsonLoop.Scales.sp_eq_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.sp_eq_spacing

/--
info: 'CoreLean.WilsonLoop.Scales.eta_eq_spacing_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.eta_eq_spacing_zero

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ef_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ef_image_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.image_cast_inter_toDomSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.image_cast_inter_toDomSeq_Ω

/--
info: 'CoreLean.WilsonLoop.plaqBoundHS_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqBoundHS_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.currentBound_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.currentBound_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.supportedRegularField_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.supportedRegularField_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.mem_regularFields_of_supportedRegularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_regularFields_of_supportedRegularField

/--
info: 'CoreLean.WilsonLoop.image_toSupported_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_toSupported_regularFields

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isUnion_of_side_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isUnion_of_side_eq_one

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_isUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_isUnion

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_mem_of_dinf_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_mem_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.mem_of_dinf_le_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.mem_of_dinf_le_two_mul

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.containsLayerBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.containsLayerBlocks

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.extend_mem_layerAvgDomain

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.mem_constraintSet_iff_Mpow_LogM

/--
info: 'CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.supportCollar

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_supportCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_supportCollar

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff

/--
info: 'CoreLean.WilsonLoop.layerData_supportedConfigValue_toLBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerData_supportedConfigValue_toLBond

/--
info: 'CoreLean.WilsonLoop.toSupported_mem_supportedDataFibre_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSupported_mem_supportedDataFibre_iff

/--
info: 'CoreLean.WilsonLoop.toSupported_mem_supported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSupported_mem_supported_iff

/--
info: 'CoreLean.WilsonLoop.image_toSupported_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_toSupported_constraintSet

/--
info: 'CoreLean.WilsonLoop.supportedMinimalField_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.supportedMinimalField_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.regularFields_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regularFields_mono

/--
info: 'CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes

/--
info: 'CoreLean.WilsonLoop.isCritical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_iff

/--
info: 'CoreLean.WilsonLoop.IsCritical.mem_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.mem_constraintSet

/--
info: 'CoreLean.WilsonLoop.IsCritical.supportedCriticalField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.supportedCriticalField

/--
info: 'CoreLean.WilsonLoop.isCritical_iff_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_iff_supported

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.isCritical_of_isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.isCritical_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.criticalMarginConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalMarginConst_pos

/--
info: 'CoreLean.WilsonLoop.IsMinimal.isCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsMinimal.isCritical

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.isCritical_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.isCritical_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_exists_detGauges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.isCritical_iff_exists_detGauges

/--
info: 'CoreLean.WilsonLoop.monotone_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.monotone_regularFields

/--
info: 'CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_univ

/--
info: 'CoreLean.RetainedVariational.restrictSupport_supportedConfigValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_supportedConfigValue

/--
info: 'CoreLean.RetainedVariational.restrictSupport_univ_mem_supportedDataFibre_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_univ_mem_supportedDataFibre_iff

/--
info: 'CoreLean.RetainedVariational.supportAction_restrictSupport_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportAction_restrictSupport_univ

/--
info: 'CoreLean.RetainedVariational.supportedRegularField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularField_restrictSupport_univ_iff

/--
info: 'CoreLean.RetainedVariational.supportedMinimalField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedMinimalField_restrictSupport_univ_iff

/--
info: 'CoreLean.RetainedVariational.supportedCriticalField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedCriticalField_restrictSupport_univ_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_univ

/--
info: 'CoreLean.WilsonLoop.restrict_univ_mem_constraintSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrict_univ_mem_constraintSet_iff

/--
info: 'CoreLean.WilsonLoop.isMinimal_restrict_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_restrict_univ_iff

/--
info: 'CoreLean.WilsonLoop.isCritical_restrict_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_restrict_univ_iff

/--
info: 'CoreLean.WilsonLoop.bijOn_restrict_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bijOn_restrict_constraintSet

/--
info: 'CoreLean.WilsonLoop.action_sub_action_restrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.action_sub_action_restrict_eq

/--
info: 'CoreLean.Site.range_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.range_cast

/--
info: 'CoreLean.Site.image_cast_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.image_cast_univ

/--
info: 'CoreLean.action_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.action_cast

/--
info: 'CoreLean.RetainedVariational.retainedLayerBonds_range_ef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.retainedLayerBonds_range_ef

/--
info: 'CoreLean.RetainedVariational.retainedLayerBonds_ef_image_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.retainedLayerBonds_ef_image_univ

/--
info: 'CoreLean.WilsonLoop.restrict_mem_constraintSet_of_restrict_univ_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrict_mem_constraintSet_of_restrict_univ_mem

/--
info: 'CoreLean.WilsonLoop.isCritical_restrict_univ_iff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_restrict_univ_iff_restrict

/--
info: 'CoreLean.WilsonLoop.isMinimal_restrict_univ_iff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_restrict_univ_iff_restrict

/--
info: 'CoreLean.WilsonLoop.exists_isMinimal_restrict_univ_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimal_restrict_univ_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.DistGE.notMem_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.notMem_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.Scales.mul_L_le_mul_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mul_L_le_mul_pow

/--
info: 'CoreLean.WilsonLoop.Scales.two_mul_L_le_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_mul_L_le_sq

/--
info: 'CoreLean.WilsonLoop.mem_of_mem_minimalSeq_Ω_one_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_of_mem_minimalSeq_Ω_one_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE

/--
info: 'CoreLean.WilsonLoop.minimalSeq_supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSeq_supportCollar

/--
info: 'CoreLean.WilsonLoop.cubeSeq_supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cubeSeq_supportCollar

/--
info: 'CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_cubeSeq_iff_supported

/--
info: 'CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsMinimal.isCritical_cubeSeq

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges

/--
info: 'CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges_cubeSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimalOrbit.supported_iff_exists_detGauges_cubeSeq

/--
info: 'CoreLean.WilsonLoop.DistGE.mem_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.mem_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.IsSupportedCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsSupportedCritical

/--
info: 'CoreLean.WilsonLoop.isSupportedCritical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSupportedCritical_iff

/--
info: 'CoreLean.WilsonLoop.isRegularData_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_univ_iff

/--
info: 'CoreLean.WilsonLoop.IsRegularData.isInteriorRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRegularData.isInteriorRegular

/--
info: 'CoreLean.WilsonLoop.Data.isInteriorRegular_of_regularData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.isInteriorRegular_of_regularData

/--
info: 'CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_cast_eq_dataPlaqField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_cast_eq_dataPlaqField

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_succ_cast_eq_blockAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_succ_cast_eq_blockAverage

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_cast_of_mem_layerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_cast_of_mem_layerBonds

/--
info: 'CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast_of_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isDataPlaquette_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isDataPlaquette_cast_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.levelPoint_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.levelPoint_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.bondCells_subset_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.bondCells_subset_sdiff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_Ω_of_touch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_Ω_of_touch

/--
info: 'CoreLean.WilsonLoop.Scales.avgLoopsAt_of_plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.avgLoopsAt_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.sqrt_mul_le_of_le_avgDomainConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sqrt_mul_le_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.avgDomainConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgDomainConst_pos

/--
info: 'CoreLean.WilsonLoop.plaqDev_dataPlaqField_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_dataPlaqField_of_subset

/--
info: 'CoreLean.WilsonLoop.isRegularData_univ_iff_of_le_avgDomainConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_univ_iff_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.IsRegularData.plaqDev_le_of_isDataPlaquette' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRegularData.plaqDev_le_of_isDataPlaquette

/--
info: 'CoreLean.WilsonLoop.sqrt_mul_eight_mul_le_of_le_avgDomainConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sqrt_mul_eight_mul_le_of_le_avgDomainConst
