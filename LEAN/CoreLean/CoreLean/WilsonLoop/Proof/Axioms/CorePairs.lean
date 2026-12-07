import CoreLean.WilsonLoop.Core.DivergenceForm
import CoreLean.WilsonLoop.Core.LayerPairSpace
import CoreLean.WilsonLoop.Core.Locality
import CoreLean.WilsonLoop.Core.PairSpace
import CoreLean.WilsonLoop.Core.PairSpaceBridge
import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.WilsonLoop.Core.Scales

/-!
# Axiom guards: CorePairs

The guards of the spaces of pairs of the Core (`def:local-divergence-form`, `def:pair-space`,
`def:pair-space-layers`):

* the configurations which agree on the bonds of a set, the box hulls, the displacements, the
  shortest paths in a box, and the plaquettes and differences on a set (`Core/Locality.lean`);
* the local Hölder seminorm (`Core/DivergenceForm.lean`);
* the second entries of a given size on a set of sites (`Core/DivergenceForm.lean`);
* the configuration of a pair, the gauges on the boxes of the covering space, and the spaces of
  pairs of a scale `𝔘^c_j` (`Core/PairSpace.lean`);
* the layers, the cubes of the classes and the spaces of pairs of several scales `𝔘̃^c_j`
  (`Core/LayerPairSpace.lean`);
* the lemmas on the inner bonds and the spacings which they use (`Core/RegularFields.lean`,
  `Core/Scales.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.DivergenceForm` -/

/--
info: 'CoreLean.WilsonLoop.zero_mem_plaqCell' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zero_mem_plaqCell

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.congr

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.restrict

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.congr

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.of_norm_le

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.of_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.of_scale_le

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.restrict

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.congr

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.isFormOf_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.isFormOf_zero

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.zero

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.mono_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.mono_const

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.mono

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.zero

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.add

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.of_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.of_scale_le

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.congr

/--
info: 'CoreLean.WilsonLoop.holderBoundOn_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.holderBoundOn_univ_iff

/--
info: 'CoreLean.WilsonLoop.Ds2_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ds2_add

/--
info: 'CoreLean.WilsonLoop.Ds2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ds2_smul

/--
info: 'CoreLean.WilsonLoop.D0_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.D0_add

/--
info: 'CoreLean.WilsonLoop.D0_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.D0_smul

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.add

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsFormOf.smul

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.mono_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.mono_const

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.mono

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.add

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.mono_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.mono_const

/--
info: 'CoreLean.WilsonLoop.HasDivergenceSize.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasDivergenceSize.add

/--
info: 'CoreLean.WilsonLoop.HolderBoundOn.of_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HolderBoundOn.of_forall_mem

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.of_forall_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.of_forall_mem

/--
info: 'CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.of_scale_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SecondEntryForms.IsOfSizeOn.of_scale_le

/-! ### `Core.LayerPairSpace` -/

/--
info: 'CoreLean.WilsonLoop.layerFactor_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerFactor_self

/--
info: 'CoreLean.WilsonLoop.layerFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerFactor_nonneg

/--
info: 'CoreLean.WilsonLoop.layerFactor_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerFactor_le_one

/--
info: 'CoreLean.WilsonLoop.layerOf_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerOf_subset

/--
info: 'CoreLean.WilsonLoop.layerOf_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerOf_mono

/--
info: 'CoreLean.WilsonLoop.mem_layerPairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_layerPairSpace

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.mono

/--
info: 'CoreLean.WilsonLoop.layerPairSpace_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerPairSpace_mono

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.restrict

/--
info: 'CoreLean.WilsonLoop.PairOn.restrict_mem_layerPairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.restrict_mem_layerPairSpace

/--
info: 'CoreLean.WilsonLoop.isLayerPairRep_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isLayerPairRep_trivial

/--
info: 'CoreLean.WilsonLoop.PairOn.trivial_mem_layerPairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.trivial_mem_layerPairSpace

/--
info: 'CoreLean.WilsonLoop.layerOf_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerOf_self

/--
info: 'CoreLean.WilsonLoop.layerOf_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerOf_of_lt

/--
info: 'CoreLean.WilsonLoop.layerOf_subset_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerOf_subset_inter

/--
info: 'CoreLean.WilsonLoop.pairwiseDisjoint_layerOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pairwiseDisjoint_layerOf

/--
info: 'CoreLean.WilsonLoop.biUnion_layerOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.biUnion_layerOf

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.isPairSpaceRep_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.isPairSpaceRep_of_subset

/-! ### `Core.Locality` -/

/--
info: 'CoreLean.WilsonLoop.subset_boxHull' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.subset_boxHull

/--
info: 'CoreLean.WilsonLoop.boxHull_mono' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boxHull_mono

/--
info: 'CoreLean.WilsonLoop.mem_boxHull_iff' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_boxHull_iff

/--
info: 'CoreLean.WilsonLoop.boxHull_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boxHull_pair

/--
info: 'CoreLean.LatticePaths.inBox_iff_mem_Icc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.inBox_iff_mem_Icc

/--
info: 'CoreLean.WilsonLoop.ofs_displacement' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ofs_displacement

/--
info: 'CoreLean.WilsonLoop.displacement_self' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.displacement_self

/--
info: 'CoreLean.WilsonLoop.natAbs_displacement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.natAbs_displacement

/--
info: 'CoreLean.WilsonLoop.displacement_mem_uIcc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.displacement_mem_uIcc

/--
info: 'CoreLean.Transports.IsShortest.mem_of_forall_boxHull' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Transports.IsShortest.mem_of_forall_boxHull

/--
info: 'CoreLean.WilsonLoop.Config.val_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Config.val_congr

/--
info: 'CoreLean.WilsonLoop.Config.hol_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Config.hol_congr

/--
info: 'CoreLean.WilsonLoop.Ds2_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ds2_congr

/--
info: 'CoreLean.WilsonLoop.D0_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.D0_congr

/--
info: 'CoreLean.WilsonLoop.Dfw_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Dfw_congr

/--
info: 'CoreLean.WilsonLoop.ofs_add_single_one' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ofs_add_single_one

/--
info: 'CoreLean.WilsonLoop.mem_bondsIn_ofs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_bondsIn_ofs

/-! ### `Core.PairSpace` -/

/--
info: 'CoreLean.WilsonLoop.PairOn.toConfig_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toConfig_of_mem

/--
info: 'CoreLean.WilsonLoop.PairOn.toConfig_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toConfig_restrict

/--
info: 'CoreLean.WilsonLoop.CoverBox.len_le_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.len_le_side

/--
info: 'CoreLean.WilsonLoop.HasGaugeOn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasGaugeOn.congr

/--
info: 'CoreLean.WilsonLoop.HasGaugeOn.one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasGaugeOn.one

/--
info: 'CoreLean.WilsonLoop.HasGaugeOn.congr_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasGaugeOn.congr_of_subset

/--
info: 'CoreLean.WilsonLoop.mem_pairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_pairSpace

/--
info: 'CoreLean.WilsonLoop.IsPairSpaceRep.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsPairSpaceRep.mono

/--
info: 'CoreLean.WilsonLoop.pairSpace_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.pairSpace_mono

/--
info: 'CoreLean.WilsonLoop.IsPairSpaceRep.restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsPairSpaceRep.restrict

/--
info: 'CoreLean.WilsonLoop.PairOn.restrict_mem_pairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.restrict_mem_pairSpace

/--
info: 'CoreLean.WilsonLoop.isPairSpaceRep_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isPairSpaceRep_trivial

/--
info: 'CoreLean.WilsonLoop.PairOn.trivial_mem_pairSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.trivial_mem_pairSpace

/--
info: 'CoreLean.WilsonLoop.HasGaugeOn.mono_const' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasGaugeOn.mono_const

/--
info: 'CoreLean.WilsonLoop.HasGaugeOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasGaugeOn.mono

/--
info: 'CoreLean.WilsonLoop.PairOn.toConfig_trivial' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toConfig_trivial

/--
info: 'CoreLean.WilsonLoop.SupportField.toConfig_extend_restrict_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toConfig_extend_restrict_of_mem

/--
info: 'CoreLean.WilsonLoop.boxFactor_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.boxFactor_nonneg

/--
info: 'CoreLean.WilsonLoop.PairSpaceParams.Br_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairSpaceParams.Br_nonneg

/--
info: 'CoreLean.WilsonLoop.CoverBox.mem_sites' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.mem_sites

/--
info: 'CoreLean.WilsonLoop.CoverBox.IsUnionOfCubes.coverCube_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.IsUnionOfCubes.coverCube_subset

/--
info: 'CoreLean.WilsonLoop.PairOn.toConfig_ofConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toConfig_ofConfig

/--
info: 'CoreLean.WilsonLoop.PairSpaceParams.βd_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairSpaceParams.βd_pos

/--
info: 'CoreLean.WilsonLoop.PairSpaceParams.βd_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairSpaceParams.βd_lt_one

/--
info: 'CoreLean.WilsonLoop.PairSpaceParams.one_le_Br' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairSpaceParams.one_le_Br

/-! ### `Core.PairSpaceBridge` -/

/--
info: 'CoreLean.LatticePaths.ofs_zero_eq_proj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.ofs_zero_eq_proj

/--
info: 'CoreLean.WilsonLoop.CoverBox.cube' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.sites_cube' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.sites_cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.side_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.side_cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.isCube_cube' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.isCube_cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.IsCube.len_eq_side' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.IsCube.len_eq_side

/--
info: 'CoreLean.WilsonLoop.CoverBox.IsCube.eq_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.IsCube.eq_cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.isCube_iff_eq_cube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.isCube_iff_eq_cube

/--
info: 'CoreLean.WilsonLoop.CoverBox.isUnionOfCubes_pow_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.isUnionOfCubes_pow_iff

/--
info: 'CoreLean.WilsonLoop.CoverBox.isClassCube_cube_iff_liftCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.isClassCube_cube_iff_liftCube

/--
info: 'CoreLean.WilsonLoop.CoverBox.isClassCube_iff_liftCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoverBox.isClassCube_iff_liftCube

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isClassCube_cube_iff_liftCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isClassCube_cube_iff_liftCube

/--
info: 'CoreLean.WilsonLoop.regWide_iff_hasGaugeOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.regWide_iff_hasGaugeOn

/--
info: 'CoreLean.WilsonLoop.PairOn.eqOnBondsIn_toConfig_expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.eqOnBondsIn_toConfig_expMul

/--
info: 'CoreLean.WilsonLoop.PairOn.toConfig_eq_expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.PairOn.toConfig_eq_expMul

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_layerOf_univ_min_sc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_layerOf_univ_min_sc

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.regA' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.regA

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.hasGaugeOn_of_liftCube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.hasGaugeOn_of_liftCube

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.hasGaugeOn_of_liftCube_of_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.hasGaugeOn_of_liftCube_of_empty

/--
info: 'CoreLean.WilsonLoop.DomainSeq.le_of_mem_of_eq_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.le_of_mem_of_eq_empty

/--
info: 'CoreLean.WilsonLoop.IsLayerPairRep.isOfSizeOn_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsLayerPairRep.isOfSizeOn_Ω

/-! ### `Core.RegularFields` -/

/--
info: 'CoreLean.WilsonLoop.innerBondsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.innerBondsIn_mono

/--
info: 'CoreLean.WilsonLoop.plaq_congr_of_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaq_congr_of_bondsIn

/--
info: 'CoreLean.WilsonLoop.plaqDev_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_congr

/--
info: 'CoreLean.WilsonLoop.plaqDev_eq_of_eqOnBondsIn_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_eq_of_eqOnBondsIn_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.eqOnBondsIn_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.eqOnBondsIn_extend

/--
info: 'CoreLean.WilsonLoop.SupportField.extend_congr_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.extend_congr_background

/--
info: 'CoreLean.WilsonLoop.DomainSeq.centre_mem_plaqCornerSites_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.centre_mem_plaqCornerSites_of_mem

/--
info: 'CoreLean.WilsonLoop.Scales.bondsWithin_eq_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondsWithin_eq_bondsIn

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.refl

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.symm

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.trans

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.mono

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.comp_left

/--
info: 'CoreLean.WilsonLoop.eqOnBondsIn_toConfig_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eqOnBondsIn_toConfig_iff

/--
info: 'CoreLean.WilsonLoop.SupportField.toConfig_extend_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toConfig_extend_one_one

/--
info: 'CoreLean.WilsonLoop.one_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.one_mem_regularFields

/-! ### `Core.Scales` -/

/--
info: 'CoreLean.WilsonLoop.Scales.four_mul_pow_lt_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.four_mul_pow_lt_size

/--
info: 'CoreLean.WilsonLoop.Scales.spacing_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.spacing_monotone
