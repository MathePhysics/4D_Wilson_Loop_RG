import CoreLean.WilsonLoop.Core.BlocksPatches
import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Core.Filling
import CoreLean.WilsonLoop.Core.Grid
import CoreLean.WilsonLoop.Core.Label
import CoreLean.WilsonLoop.Core.LinearSize
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.Core.Localisation
import CoreLean.WilsonLoop.Core.MinimalSequence
import CoreLean.WilsonLoop.Core.PlaquetteSites
import CoreLean.WilsonLoop.Core.Scales
import CoreLean.WilsonLoop.Core.Sequence
import CoreLean.WilsonLoop.Core.SequenceNorms
import CoreLean.WilsonLoop.Core.SequenceSupport
import CoreLean.WilsonLoop.Core.SiteSets
import CoreLean.WilsonLoop.Core.StepRegions
import CoreLean.WilsonLoop.Core.TorusLatticesPatches

/-!
# Axiom guards: the multiscale geometry of the Core (`Core/`)

`#guard_msgs` checks of `#print axioms` for the geometric results of `CoreLean/WilsonLoop/Core/`:
scales, grids of cubes, unions of cubes and their localisation, site sets and step regions, the
sequences of domains, layer bonds and minimal sequences, and the additions to upstream's
namespaces (`Core/BlocksPatches.lean`, `Core/TorusLatticesPatches.lean`).  The guards are grouped
by the module which declares the result; each fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.BlocksPatches` -/

/--
info: 'CoreLean.Blocks.DomSeq.mem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.mem_B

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
info: 'CoreLean.Blocks.DomSeq.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.ext

/--
info: 'CoreLean.Blocks.DomSeq.mem_cast_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.DomSeq.mem_cast_Ω

/-! ### `Core.CubeUnion` -/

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

/-! ### `Core.Filling` -/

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

/-! ### `Core.Grid` -/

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
info: 'CoreLean.WilsonLoop.CubeGrid.unionSites_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.unionSites_vadd

/--
info: 'CoreLean.WilsonLoop.CubeGrid.centre_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.centre_neg

/--
info: 'CoreLean.WilsonLoop.CubeGrid.mem_pointsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.mem_pointsIn

/--
info: 'CoreLean.WilsonLoop.CubeGrid.pointsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.pointsIn_mono

/--
info: 'CoreLean.WilsonLoop.blockIdx_blockCtr_add_intCast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_blockCtr_add_intCast

/-! ### `Core.Label` -/

/--
info: 'CoreLean.WilsonLoop.Label.toDomainSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.toDomainSeq

/--
info: 'CoreLean.WilsonLoop.Label.succ_le_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.succ_le_k

/--
info: 'CoreLean.WilsonLoop.Label.relic_scale_le_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.relic_scale_le_k

/--
info: 'CoreLean.WilsonLoop.Label.support_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.support_of_one_le

/--
info: 'CoreLean.WilsonLoop.Label.supportPlus_of_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.supportPlus_of_one_le

/--
info: 'CoreLean.WilsonLoop.Label.support_of_ord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.support_of_ord_eq_zero

/--
info: 'CoreLean.WilsonLoop.Label.supportPlus_of_ord_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.supportPlus_of_ord_eq_zero

/--
info: 'CoreLean.WilsonLoop.Label.Ω_one_subset_support' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.Ω_one_subset_support

/--
info: 'CoreLean.WilsonLoop.Label.support_subset_supportPlus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.support_subset_supportPlus

/--
info: 'CoreLean.WilsonLoop.Label.relics_eq_empty_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.relics_eq_empty_of_ord_zero

/-! ### `Core.LinearSize` -/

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

/-! ### `Core.LinfDist` -/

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
info: 'CoreLean.Blocks.dinf_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Blocks.dinf_self

/--
info: 'CoreLean.WilsonLoop.FitsHalfTorus.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.FitsHalfTorus.mono

/-! ### `Core.Localisation` -/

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
info: 'CoreLean.WilsonLoop.Cubes.near_iff'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.near_iff'

/--
info: 'CoreLean.WilsonLoop.Cubes.near_add_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.near_add_right

/--
info: 'CoreLean.WilsonLoop.Cubes.enlarge_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlarge_vadd

/--
info: 'CoreLean.WilsonLoop.Cubes.enlargeIter_vadd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Cubes.enlargeIter_vadd

/-! ### `Core.MinimalSequence` -/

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
info: 'CoreLean.WilsonLoop.Scales.dinf_centre_le_of_mem_bondCells' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.dinf_centre_le_of_mem_bondCells

/--
info: 'CoreLean.WilsonLoop.Scales.two_le_cellNum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_le_cellNum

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
info: 'CoreLean.WilsonLoop.Scales.mem_bondsMeeting_iff_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_bondsMeeting_iff_sites

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerBonds_eq_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerBonds_eq_sdiff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.distGE_side_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.distGE_side_deep

/--
info: 'CoreLean.WilsonLoop.minimalSeq_zero_Ω_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSeq_zero_Ω_one

/--
info: 'CoreLean.WilsonLoop.Scales.two_mul_L_le_cellNum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_mul_L_le_cellNum

/--
info: 'CoreLean.WilsonLoop.Scales.three_le_cellNum' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.three_le_cellNum

/-! ### `Core.PlaquetteSites` -/

/--
info: 'CoreLean.WilsonLoop.enlargedSites_eq_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.enlargedSites_eq_unionSites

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

/-! ### `Core.Scales` -/

/--
info: 'CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.spacing_zero_div_sq_mul_pow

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

/-! ### `Core.Sequence` -/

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
info: 'CoreLean.WilsonLoop.DomainSeq.inter_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.inter_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.inter_Ω_subset_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.inter_Ω_subset_left

/--
info: 'CoreLean.WilsonLoop.DomainSeq.inter_Ω_subset_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.inter_Ω_subset_right

/-! ### `Core.SequenceNorms` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing

/-! ### `Core.SequenceSupport` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.Ω_one_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.Ω_one_subset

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
info: 'CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one_of_isUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.distGE_minimalSeq_Ω_one_of_isUnion

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.ofΩOneSubset_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.ofΩOneSubset_sites

/-! ### `Core.SiteSets` -/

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
info: 'CoreLean.WilsonLoop.CubeGrid.dinf_centre_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.dinf_centre_le

/--
info: 'CoreLean.WilsonLoop.CubeGrid.isUnion_of_side_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.isUnion_of_side_eq_one

/--
info: 'CoreLean.WilsonLoop.DistGE.notMem_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.notMem_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.DistGE.mem_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DistGE.mem_of_dinf_le

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsUnion.centre_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsUnion.centre_mem_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.exists_dinf_le_one_of_touch' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.exists_dinf_le_one_of_touch

/--
info: 'CoreLean.WilsonLoop.distGE_empty_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.distGE_empty_right

/--
info: 'CoreLean.WilsonLoop.CubeGrid.near_cubeOf_of_dinf_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.near_cubeOf_of_dinf_le

/-! ### `Core.StepRegions` -/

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

/-! ### `Core.TorusLatticesPatches` -/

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
info: 'CoreLean.Lattices.coe_val_mul_eta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.coe_val_mul_eta

/--
info: 'CoreLean.SequenceIndex.step_eq_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceIndex.step_eq_single
