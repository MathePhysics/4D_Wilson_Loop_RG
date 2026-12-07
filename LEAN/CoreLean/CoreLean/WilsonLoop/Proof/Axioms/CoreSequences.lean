import CoreLean.WilsonLoop.Core.MinimalSequence
import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
import CoreLean.WilsonLoop.Core.Sequence
import CoreLean.WilsonLoop.Core.SequenceNorms
import CoreLean.WilsonLoop.Core.SequenceSupport

/-!
# Axiom guards: the sequences of domains of the Core (`Core/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/Core/` on the
sequences of domains (`def:sequence`) and their norms, the layer bonds, the minimal sequences
(`def:minimal-sequence`) and their depth estimate, and the supports (`def:support`).  The guards
are grouped by the module which declares the result; each fails the build if the list of axioms
of the declaration changes.
-/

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

/--
info: 'CoreLean.WilsonLoop.CubeGrid.subset_deep_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.subset_deep_of_distGE

/--
info: 'CoreLean.WilsonLoop.minimalDomain_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_one

/--
info: 'CoreLean.WilsonLoop.minimalDomain_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_add_two

/--
info: 'CoreLean.WilsonLoop.minimalDomain_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_of_lt

/--
info: 'CoreLean.WilsonLoop.minimalDomain_anti' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_anti

/--
info: 'CoreLean.WilsonLoop.minimalDomain_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_subset

/--
info: 'CoreLean.WilsonLoop.minimalDomain_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDomain_mono

/--
info: 'CoreLean.WilsonLoop.minimalΩ_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalΩ_of_le

/--
info: 'CoreLean.WilsonLoop.minimalΩ_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalΩ_of_lt

/--
info: 'CoreLean.WilsonLoop.minimalSeq_Ω_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalSeq_Ω_of_le

/--
info: 'CoreLean.WilsonLoop.Scales.mem_bondsWithin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_bondsWithin

/--
info: 'CoreLean.WilsonLoop.Scales.bondsWithin_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondsWithin_mono

/--
info: 'CoreLean.WilsonLoop.Scales.bondsWithin_subset_bondsMeeting' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondsWithin_subset_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.Scales.three_le_cellNum_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.three_le_cellNum_succ

/--
info: 'CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.bondCells_subset_Ω_pred_of_mem_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_mem_layerPlaquettes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_mem_layerPlaquettes

/-! ### `Core.MinimalSequenceDepth` -/

/--
info: 'CoreLean.WilsonLoop.minimalDepth' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDepth

/--
info: 'CoreLean.WilsonLoop.subset_minimalDomain_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.subset_minimalDomain_of_distGE

/--
info: 'CoreLean.WilsonLoop.mem_minimalDomain_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_minimalDomain_of_distGE

/--
info: 'CoreLean.WilsonLoop.subset_minimalSeq_Ω_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.subset_minimalSeq_Ω_of_distGE

/--
info: 'CoreLean.WilsonLoop.sub_one_mul_minimalDepth_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sub_one_mul_minimalDepth_add

/--
info: 'CoreLean.WilsonLoop.sub_one_mul_minimalDepth_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sub_one_mul_minimalDepth_le

/--
info: 'CoreLean.WilsonLoop.minimalDepth_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDepth_le_two_mul

/--
info: 'CoreLean.WilsonLoop.subset_minimalDomain_of_distGE_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.subset_minimalDomain_of_distGE_two_mul

/--
info: 'CoreLean.WilsonLoop.minimalDepth_add_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalDepth_add_pow_le

/--
info: 'CoreLean.WilsonLoop.subset_minimalSeq_Ω_of_distGE_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.subset_minimalSeq_Ω_of_distGE_two_mul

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

/--
info: 'CoreLean.WilsonLoop.DomainSeq.reblock_mul_pow' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.reblock_mul_pow

/--
info: 'CoreLean.WilsonLoop.DomainSeq.reblock_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.reblock_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cubeOf_mem_layer_iff_mem_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cubeOf_mem_layer_iff_mem_sdiff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cubeOf_mem_layer_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cubeOf_mem_layer_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.lt_k_of_lt_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.lt_k_of_lt_sc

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

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.reblock_sites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.reblock_sites

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.distGE_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.distGE_compl

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.isUnion_grid_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.isUnion_grid_one

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport_sites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsUnion.minimalSeqSupport_sites
