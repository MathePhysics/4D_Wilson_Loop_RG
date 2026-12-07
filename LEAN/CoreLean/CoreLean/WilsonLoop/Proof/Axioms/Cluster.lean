import CoreLean.WilsonLoop.Cluster.ClusterGas
import CoreLean.WilsonLoop.Cluster.Expansion
import CoreLean.WilsonLoop.Cluster.HardCoreGas
import CoreLean.WilsonLoop.Cluster.TreeGraph
import CoreLean.WilsonLoop.Cluster.Ursell

/-!
# Axiom guards: hard-core gases and their cluster expansion

The general theory of `Cluster/`: hard-core gases with countably many polymers, their partition
functions and the condition of Kotecký and Preiss ([WL] `sec:reference-gas`,
`eq:reference-partition`), the truncated function of a sequence of polymers, clusters and their
Ursell weights, relabelling (the generic content of `lem:locality`), the cluster expansion and
the rooted bounds (`lem:root-bound`), and the densities of gases of weighted clusters
(`sec:coefficients`).  The guards are grouped by the
module which declares the result; each fails the build if the list of axioms of the declaration
changes.
-/

/-! ### `Cluster.ClusterGas` -/

/--
info: 'CoreLean.WilsonLoop.ClusterGas.mem_clustersAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.mem_clustersAt

/--
info: 'CoreLean.WilsonLoop.ClusterGas.densityTerm_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.densityTerm_of_mem

/--
info: 'CoreLean.WilsonLoop.ClusterGas.densityTerm_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.densityTerm_of_notMem

/--
info: 'CoreLean.WilsonLoop.ClusterGas.rootNorm_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.rootNorm_of_mem

/--
info: 'CoreLean.WilsonLoop.ClusterGas.rootNorm_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.rootNorm_of_notMem

/--
info: 'CoreLean.WilsonLoop.ClusterGas.rootNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.rootNorm_nonneg

/--
info: 'CoreLean.WilsonLoop.ClusterGas.rootNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.rootNorm_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_densityTerm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_densityTerm_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.summable_densityTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.summable_densityTerm

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_tsum_subtype_densityTerm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_tsum_subtype_densityTerm_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_density_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_density_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.sum_density' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.sum_density

/--
info: 'CoreLean.WilsonLoop.ClusterGas.density_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.density_equiv

/--
info: 'CoreLean.WilsonLoop.ClusterGas.density_periodic' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.density_periodic

/--
info: 'CoreLean.WilsonLoop.ClusterGas.norm_density_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.norm_density_sub_le

/--
info: 'CoreLean.WilsonLoop.ClusterGas.tsum_compl_rootNorm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ClusterGas.tsum_compl_rootNorm_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.toClusterGas_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.toClusterGas_weight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.mem_toClusterGas_positions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.mem_toClusterGas_positions

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.toClusterGas_clustersAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.toClusterGas_clustersAt

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.rootNorm_mul_exp_toClusterGas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.rootNorm_mul_exp_toClusterGas

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_rootNorm_mul_exp_toClusterGas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_rootNorm_mul_exp_toClusterGas

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.tsum_rootNorm_mul_exp_toClusterGas_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.tsum_rootNorm_mul_exp_toClusterGas_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_rootNorm_toClusterGas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_rootNorm_toClusterGas

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.norm_density_toClusterGas_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.norm_density_toClusterGas_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_density_toClusterGas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_density_toClusterGas

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.density_toClusterGas_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.density_toClusterGas_periodic

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_of_summable_rooted' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_of_summable_rooted

/-! ### `Cluster.Expansion` -/

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_sym_sum_labellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_sym_sum_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_sym_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_sym_clusterWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_sym_norm_mul_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_sym_norm_mul_exp_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_norm_clusterWeight_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_norm_clusterWeight_mul_exp

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.tsum_norm_clusterWeight_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.tsum_norm_clusterWeight_mul_exp_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_norm_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_norm_clusterWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.exp_tsum_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.exp_tsum_clusterWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_ne_zero

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.hasSum_clusterWeight_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.hasSum_clusterWeight_of_continuousOn

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.tsum_norm_clusterWeight_mul_exp_le_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.tsum_norm_clusterWeight_mul_exp_le_of_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.tsum_incompatible_norm_clusterWeight_mul_exp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.tsum_incompatible_norm_clusterWeight_mul_exp_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_sym_indicator_clusterWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_sym_indicator_clusterWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.EX_eq_tsum_clusterWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.EX_eq_tsum_clusterWeight

/-! ### `Cluster.HardCoreGas` -/

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.comap_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.comap_incompatible

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.comap_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.comap_activity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.withActivity_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.withActivity_incompatible

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.withActivity_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.withActivity_activity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.familyWeight_of_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.familyWeight_of_compat

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.familyWeight_of_not_compat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.familyWeight_of_not_compat

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.norm_familyWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.norm_familyWeight_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.summable_familyWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.summable_familyWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.sum_powerset_familyWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.sum_powerset_familyWeight

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_eq_xi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_eq_xi

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.tendsto_xi_partitionFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.tendsto_xi_partitionFunction

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.familyWeight_comap_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.familyWeight_comap_subtype

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_comap_subtype' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_comap_subtype

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.KP.sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.KP.sum_le

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.KP.nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.KP.nonneg

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.KP.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.KP.mono

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.KP.comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.KP.comap

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.KP.clusterKP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.KP.clusterKP

/--
info: 'CoreLean.Cluster.compat_iff_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Cluster.compat_iff_pairwise

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.withActivity_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.withActivity_self

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.compatibleWith_incompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.compatibleWith_incompatible

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.compatibleWith_activity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.compatibleWith_activity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.compatibleWith_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.compatibleWith_empty

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.familyWeight_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.familyWeight_empty

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_withActivity_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_withActivity_zero

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.familyWeight_compatibleWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.familyWeight_compatibleWith

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith_eq_comap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith_eq_comap

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.compat_union_and_disjoint_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.compat_union_and_disjoint_iff

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith_of_compat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.partitionFunction_compatibleWith_of_compat

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.kp_withActivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.kp_withActivity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.kp_iff_clusterKP' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.kp_iff_clusterKP

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ext

/-! ### `Cluster.TreeGraph` -/

/--
info: 'CoreLean.TreeGraph.ursS_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.ursS_comp

/--
info: 'CoreLean.TreeGraph.incG_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.incG_comp

/--
info: 'CoreLean.TreeGraph.ursS_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.ursS_congr

/--
info: 'CoreLean.TreeGraph.incG_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.incG_congr

/--
info: 'CoreLean.TreeGraph.ursS_of_subsingleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.ursS_of_subsingleton

/--
info: 'CoreLean.TreeGraph.conn_incG_of_ursS_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.TreeGraph.conn_incG_of_ursS_ne_zero

/-! ### `Cluster.Ursell` -/

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.mem_labellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.mem_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.mem_of_mem_labellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.mem_of_mem_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.exists_eq_of_mem_labellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.exists_eq_of_mem_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.exists_mem_labellings' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.exists_mem_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.prod_map_eq_prod_of_mem_labellings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.prod_map_eq_prod_of_mem_labellings

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_zero

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_zero

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_eq_sum

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_eq_sum

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_singleton

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_singleton

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_withActivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_withActivity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_withActivity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_withActivity

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_withActivity_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_withActivity_mul

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.IsCluster.ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.IsCluster.ne_zero

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.isCluster_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.isCluster_singleton

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.isCluster_iff_conn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.isCluster_iff_conn

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_eq_zero_of_not_isCluster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_eq_zero_of_not_isCluster

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_eq_zero_of_not_isCluster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_eq_zero_of_not_isCluster

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.ursell_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.ursell_map

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_map

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.isCluster_map_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.isCluster_map_iff

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_comap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_comap

/--
info: 'CoreLean.WilsonLoop.HardCoreGas.clusterWeight_map_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HardCoreGas.clusterWeight_map_equiv
