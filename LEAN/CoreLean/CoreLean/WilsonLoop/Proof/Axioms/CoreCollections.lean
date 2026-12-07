import CoreLean.WilsonLoop.Core.Collection
import CoreLean.WilsonLoop.Core.ComponentForm
import CoreLean.WilsonLoop.Core.CubeUnion
import CoreLean.WilsonLoop.Core.Density
import CoreLean.WilsonLoop.Core.EffectiveTerms
import CoreLean.WilsonLoop.Core.Label
import CoreLean.WilsonLoop.Core.LinearSize
import CoreLean.WilsonLoop.Core.LocalDensity
import CoreLean.WilsonLoop.Core.Scales

/-!
# Axiom guards: CoreCollections

The guards of the collection of the terms of the operation and of the local densities of the
Core (`def:collection`, `def:local-density`):

* the contraction `Z ↦ Z'` of `lem:contracted-geometry` and its bridge to upstream's
  `CoreLean.Contracted.Grid.prime` (`Core/CubeUnion.lean`, `Core/LinearSize.lean`), the iterates
  `X ↦ X^{(D)}`, the depths `D_j`, and the collected domains of a label and of a term
  (`Core/Collection.lean`), with the lemmas on the scales and the cubes of the regions of large
  fields which they use (`Core/Scales.lean`, `Core/Label.lean`);
* the components of the region of large fields and the component form of a term
  (`Core/ComponentForm.lean`);
* the history slots, the conditions (L) and (G₀), and the count `eq:countable` of the boundary
  terms (`Core/LocalDensity.lean`), with what they use: the same `𝐑`-terms and the boundary terms
  which vanish identically (`Core/EffectiveTerms.lean`), the numbers `c_dom`, `κ_c` and the
  component form of a term of a density (`Core/Density.lean`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.Collection` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.contractIter_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.contractIter_succ

/--
info: 'CoreLean.WilsonLoop.CubeSystem.contractIter_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.contractIter_mono

/--
info: 'CoreLean.WilsonLoop.CubeSystem.IsConn.contractIter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.IsConn.contractIter

/--
info: 'CoreLean.WilsonLoop.CubeSystem.contractIter_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.contractIter_nonempty

/--
info: 'CoreLean.WilsonLoop.CubeSystem.unionSites_subset_contractIter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.unionSites_subset_contractIter

/--
info: 'CoreLean.WilsonLoop.CubeSystem.linSizeRel_contractIter_succ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.linSizeRel_contractIter_succ_le

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.IsDepth.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.IsDepth.mono

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.exists_isDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.exists_isDepth

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.depth_le_of_isDepth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.depth_le_of_isDepth

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.depth_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.depth_le_iff

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.isDepth_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.isDepth_depth

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.two_le_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.two_le_depth

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.eM_add_eR_le_depth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.eM_add_eR_le_depth

/--
info: 'CoreLean.WilsonLoop.CollectionRadii.le_collectScale' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CollectionRadii.le_collectScale

/--
info: 'CoreLean.WilsonLoop.Label.isCollected_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.isCollected_iff

/--
info: 'CoreLean.WilsonLoop.Label.IsCollectedInterior.isCollected' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsCollectedInterior.isCollected

/--
info: 'CoreLean.WilsonLoop.Label.not_isCollected_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.not_isCollected_of_lt

/--
info: 'CoreLean.WilsonLoop.Label.IsCollectedInterior.not_isCollectedBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.IsCollectedInterior.not_isCollectedBoundary

/--
info: 'CoreLean.WilsonLoop.Label.collectSites_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.collectSites_nonempty

/--
info: 'CoreLean.WilsonLoop.TermAction.rDomains_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.rDomains_eq

/--
info: 'CoreLean.WilsonLoop.TermAction.isCollection_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.isCollection_of_ord_zero

/-! ### `Core.ComponentForm` -/

/--
info: 'CoreLean.WilsonLoop.Label.isConn_of_mem_largeComponents' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.isConn_of_mem_largeComponents

/--
info: 'CoreLean.WilsonLoop.Label.unionSites_subset_Z_of_mem_largeComponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.unionSites_subset_Z_of_mem_largeComponents

/--
info: 'CoreLean.WilsonLoop.Label.largeComponents_eq_empty_of_Z_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.largeComponents_eq_empty_of_Z_eq_empty

/--
info: 'CoreLean.WilsonLoop.DensityTerm.componentBonds_disjoint_haarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.componentBonds_disjoint_haarBonds

/--
info: 'CoreLean.WilsonLoop.DensityTerm.haarBonds_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.haarBonds_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.DensityTerm.ComponentForm.restrict_toBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.ComponentForm.restrict_toBlock

/--
info: 'CoreLean.WilsonLoop.DensityTerm.ComponentForm.toBlock_eq_of_mem_componentBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.ComponentForm.toBlock_eq_of_mem_componentBonds

/--
info: 'CoreLean.WilsonLoop.DensityTerm.ComponentForm.hasLocalFormOffRelics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityTerm.ComponentForm.hasLocalFormOffRelics

/-! ### `Core.CubeUnion` -/

/--
info: 'CoreLean.WilsonLoop.CubeGrid.meet_subset_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.meet_subset_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.subset_refine_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.subset_refine_meet

/--
info: 'CoreLean.WilsonLoop.CubeGrid.meet_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.meet_nonempty_iff

/--
info: 'CoreLean.WilsonLoop.CubeGrid.unionSites_subset_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.unionSites_subset_meet

/--
info: 'CoreLean.WilsonLoop.CubeGrid.meet_subset_iff_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.meet_subset_iff_unionSites

/--
info: 'CoreLean.WilsonLoop.CubeGrid.two_mul_add_one_eq_of_num_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.two_mul_add_one_eq_of_num_eq

/--
info: 'CoreLean.WilsonLoop.CubeGrid.parent_eq_K' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.parent_eq_K

/--
info: 'CoreLean.WilsonLoop.CubeGrid.meet_eq_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.meet_eq_prime

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsConn.cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsConn.cover

/--
info: 'CoreLean.WilsonLoop.CubeGrid.IsConn.meet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.IsConn.meet

/--
info: 'CoreLean.WilsonLoop.CubeGrid.linSizeRel_meet_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.linSizeRel_meet_le

/-! ### `Core.Density` -/

/--
info: 'CoreLean.WilsonLoop.one_le_cDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.one_le_cDom

/--
info: 'CoreLean.WilsonLoop.cDom_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cDom_pos

/--
info: 'CoreLean.WilsonLoop.kappaC_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.kappaC_pos

/--
info: 'CoreLean.WilsonLoop.tsum_exp_neg_size_le_cDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.tsum_exp_neg_size_le_cDom

/--
info: 'CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.hasLocalFormOffRelics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.hasLocalFormOffRelics

/--
info: 'CoreLean.WilsonLoop.DensityConstants.M₁_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DensityConstants.M₁_le

/-! ### `Core.EffectiveTerms` -/

/--
info: 'CoreLean.WilsonLoop.RTermFamily.SameTermAt.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.SameTermAt.refl

/--
info: 'CoreLean.WilsonLoop.RTermFamily.SameTermAt.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.SameTermAt.symm

/--
info: 'CoreLean.WilsonLoop.RTermFamily.SameTermAt.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.SameTermAt.trans

/--
info: 'CoreLean.WilsonLoop.BoundaryFamily.zero_vanishesAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.BoundaryFamily.zero_vanishesAt

/--
info: 'CoreLean.WilsonLoop.RegularFamily.PermutationCovariant.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.PermutationCovariant.mono

/--
info: 'CoreLean.WilsonLoop.RegularFamily.isRegular_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RegularFamily.isRegular_zero

/--
info: 'CoreLean.WilsonLoop.RTermFamily.sites_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.RTermFamily.sites_image

/-! ### `Core.Label` -/

/--
info: 'CoreLean.WilsonLoop.Label.mem_largeCubes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.mem_largeCubes

/--
info: 'CoreLean.WilsonLoop.Label.unionSites_largeCubes_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.unionSites_largeCubes_subset

/-! ### `Core.LinearSize` -/

/--
info: 'CoreLean.Contracted.Grid.d_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Contracted.Grid.d_congr

/--
info: 'CoreLean.WilsonLoop.CubeGrid.linSize_eq_size' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeGrid.linSize_eq_size

/-! ### `Core.LocalDensity` -/

/--
info: 'CoreLean.WilsonLoop.CubeSystem.HistorySlot.succ_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.HistorySlot.succ_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.AgreeOn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.AgreeOn.mono

/--
info: 'CoreLean.WilsonLoop.Density.HistoryIndexing.label_eq_of_index_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.HistoryIndexing.label_eq_of_index_eq

/--
info: 'CoreLean.WilsonLoop.TermAction.tildeConst_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TermAction.tildeConst_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.Label.AgreeIn.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.AgreeIn.refl

/--
info: 'CoreLean.WilsonLoop.Label.AgreeIn.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.AgreeIn.symm

/--
info: 'CoreLean.WilsonLoop.Density.HistoryIndexing.agreeNear_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.HistoryIndexing.agreeNear_self

/--
info: 'CoreLean.WilsonLoop.Label.topLayer_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.topLayer_le

/--
info: 'CoreLean.WilsonLoop.Label.le_topLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Label.le_topLayer

/--
info: 'CoreLean.WilsonLoop.CoreTerm.boundaryCount_of_ord_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.boundaryCount_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.CoreTerm.hasCountableBoundaryTerms_of_ord_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoreTerm.hasCountableBoundaryTerms_of_ord_zero

/--
info: 'CoreLean.WilsonLoop.Density.hasCountableBoundaryTerms_initial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.hasCountableBoundaryTerms_initial

/--
info: 'CoreLean.WilsonLoop.Density.glues_initialIndexing' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Density.glues_initialIndexing

/-! ### `Core.Scales` -/

/--
info: 'CoreLean.WilsonLoop.Scales.one_lt_L' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.one_lt_L

/--
info: 'CoreLean.WilsonLoop.Scales.exists_inv_pow_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.exists_inv_pow_mul_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.pi_side_dvd_pi_of_le' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.pi_side_dvd_pi_of_le

/--
info: 'CoreLean.WilsonLoop.CubeSystem.M_mul_R_le_pow_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CubeSystem.M_mul_R_le_pow_iff

/--
info: 'CoreLean.WilsonLoop.Scales.spacing_zero_div_succ_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.spacing_zero_div_succ_sq_mul
