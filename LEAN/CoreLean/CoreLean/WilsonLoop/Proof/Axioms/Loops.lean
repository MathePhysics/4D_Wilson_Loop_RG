import CoreLean.WilsonLoop.Proof.Adjacency
import CoreLean.WilsonLoop.Proof.Admissible
import CoreLean.WilsonLoop.Proof.AxisIntervals
import CoreLean.WilsonLoop.Proof.BentPath
import CoreLean.WilsonLoop.Proof.ChordArc
import CoreLean.WilsonLoop.Proof.ChordArcBound
import CoreLean.WilsonLoop.Proof.ChordBelowArc
import CoreLean.WilsonLoop.Proof.ConvexBound
import CoreLean.WilsonLoop.Proof.CornerCount
import CoreLean.WilsonLoop.Proof.CornerIsolation
import CoreLean.WilsonLoop.Proof.Corners
import CoreLean.WilsonLoop.Proof.Depth
import CoreLean.WilsonLoop.Proof.EnsembleDistance
import CoreLean.WilsonLoop.Proof.FourCorners
import CoreLean.WilsonLoop.Proof.LengthsAtStep
import CoreLean.WilsonLoop.Proof.Lift
import CoreLean.WilsonLoop.Proof.LoopDistance
import CoreLean.WilsonLoop.Proof.LoopSymmetry
import CoreLean.WilsonLoop.Proof.LoopsOnTorus
import CoreLean.WilsonLoop.Proof.Refine
import CoreLean.WilsonLoop.Proof.RefineLift
import CoreLean.WilsonLoop.Proof.Segments
import CoreLean.WilsonLoop.Proof.Separation
import CoreLean.WilsonLoop.Proof.SmallCubes
import CoreLean.WilsonLoop.Proof.SmallLoops
import CoreLean.WilsonLoop.Proof.SquareProperties
import CoreLean.WilsonLoop.Proof.TorusDist
import CoreLean.WilsonLoop.Proof.Tube
import CoreLean.WilsonLoop.Proof.TubeCubes
import CoreLean.WilsonLoop.Proof.TubeThresholds

/-!
# Axiom guards: the geometry of loops (`Proof/`)

`#guard_msgs` checks of `#print axioms` for the results of the geometric files of
`CoreLean/WilsonLoop/Proof/` ([WL] §2–§3): the lift of a loop to `ℤ⁴` and its refinements,
corners, chord–arc bounds, separation, tubes and their cubes, small loops and small cubes, the
periodic distance of the torus and the distances of loops.  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Proof.Adjacency` -/

/--
info: 'CoreLean.WilsonLoop.Loop.point_eq_point_add_of_mod_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.point_eq_point_add_of_mod_eq

/-! ### `Proof.Admissible` -/

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_refine_half_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_refine_half_perimeter

/--
info: 'CoreLean.WilsonLoop.Ensemble.admissible_refine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.admissible_refine_iff

/--
info: 'CoreLean.WilsonLoop.Ensemble.admissible_of_perimeter_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.admissible_of_perimeter_le

/-! ### `Proof.AxisIntervals` -/

/--
info: 'CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval

/-! ### `Proof.BentPath` -/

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

/-! ### `Proof.ChordArc` -/

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.card_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.card_le

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.torusDist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.torusDist_le

/--
info: 'CoreLean.WilsonLoop.Loop.ChordArcLE.half_le_torusDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.ChordArcLE.half_le_torusDist

/-! ### `Proof.ChordArcBound` -/

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_max' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_max

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.exists_arc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.exists_arc_le

/-! ### `Proof.ChordBelowArc` -/

/--
info: 'CoreLean.WilsonLoop.Loop.torusDist_point_le_arcDist' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.torusDist_point_le_arcDist

/--
info: 'CoreLean.WilsonLoop.Loop.even_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.even_perimeter

/--
info: 'CoreLean.WilsonLoop.Loop.diam_le_half_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.diam_le_half_of_closed

/--
info: 'CoreLean.WilsonLoop.Loop.point_add_perimeter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.point_add_perimeter

/-! ### `Proof.ConvexBound` -/

/--
info: 'CoreLean.WilsonLoop.norm_tsum_weights_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_tsum_weights_le

/-! ### `Proof.CornerCount` -/

/--
info: 'CoreLean.WilsonLoop.Loop.length_corners_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.length_corners_mul_le

/--
info: 'CoreLean.WilsonLoop.Loop.card_corners_sub_one_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.card_corners_sub_one_mul_le

/-! ### `Proof.CornerIsolation` -/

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
info: 'CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt

/-! ### `Proof.Corners` -/

/--
info: 'CoreLean.WilsonLoop.Loop.dir_ne_of_mem_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.dir_ne_of_mem_corners

/--
info: 'CoreLean.WilsonLoop.Loop.count_orients_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.count_orients_eq

/-! ### `Proof.Depth` -/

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
info: 'CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le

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
info: 'CoreLean.WilsonLoop.add_two_sq_le_four_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.add_two_sq_le_four_mul_pow

/-! ### `Proof.EnsembleDistance` -/

/--
info: 'CoreLean.WilsonLoop.Ensemble.le_dist_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.le_dist_refine

/-! ### `Proof.FourCorners` -/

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

/-! ### `Proof.LengthsAtStep` -/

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

/-! ### `Proof.Lift` -/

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
info: 'CoreLean.WilsonLoop.Loop.perimeter_eq_of_no_corner' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.perimeter_eq_of_no_corner

/--
info: 'CoreLean.WilsonLoop.Loop.IsSegment.sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.IsSegment.sub_lt

/-! ### `Proof.LoopDistance` -/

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

/-! ### `Proof.LoopSymmetry` -/

/--
info: 'CoreLean.WilsonLoop.Ensemble.expect_observable_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.expect_observable_map

/-! ### `Proof.LoopsOnTorus` -/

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

/-! ### `Proof.Refine` -/

/--
info: 'CoreLean.WilsonLoop.Loop.refine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.refine

/-! ### `Proof.RefineLift` -/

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
info: 'CoreLean.WilsonLoop.Loop.isolationRatio_refine_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.isolationRatio_refine_le

/--
info: 'CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff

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

/-! ### `Proof.Segments` -/

/--
info: 'CoreLean.WilsonLoop.Loop.le_shortestSegment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.le_shortestSegment

/-! ### `Proof.Separation` -/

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
info: 'CoreLean.WilsonLoop.Loop.separation_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.separation_le

/--
info: 'CoreLean.WilsonLoop.Loop.cornerIsolation_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.cornerIsolation_pos

/-! ### `Proof.SmallCubes` -/

/--
info: 'CoreLean.WilsonLoop.Loop.card_sites_le_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.card_sites_le_of_dist_le

/-! ### `Proof.SmallLoops` -/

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

/-! ### `Proof.SquareProperties` -/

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

/-! ### `Proof.TorusDist` -/

/--
info: 'CoreLean.WilsonLoop.torusDist_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.torusDist_smul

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

/-! ### `Proof.Tube` -/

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
info: 'CoreLean.WilsonLoop.Tube.log_upper_le_log_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.log_upper_le_log_add

/-! ### `Proof.TubeCubes` -/

/--
info: 'CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow

/--
info: 'CoreLean.WilsonLoop.Tube.toStoppingData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Tube.toStoppingData

/-! ### `Proof.TubeThresholds` -/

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
