/-
The default-core audit: every result registered in `CoreLean/Check.lean`, grouped under the TeX labels of its
comment headers, depends only on `propext`, `Classical.choice`, and `Quot.sound` (`#assert_standard_axioms`
fails otherwise). `Check.lean` prints the same lists for review; the Wilson-loop tree has its own guarded audit
(`CoreLean/WilsonLoop/Axioms.lean`), outside the default umbrella. Run with `lake env lean CoreLean/Audit/Core.lean`.
-/
import CoreLean
import CoreLean.Audit.AxiomCheck

-- lem:norms (i)–(ii)
#assert_standard_axioms CoreLean.plaquette_norm CoreLean.norm_ntr_le_hs CoreLean.hs_unitary_mul CoreLean.hs_le_opNorm CoreLean.opNorm_le_sqrt_mul_hs CoreLean.hs_mul_le_opNorm_mul_hs CoreLean.hs_mul_le_hs_mul_opNorm CoreLean.norm_ntr_mul_le
#assert_standard_axioms CoreLean.hs_conjTranspose CoreLean.opNorm_unitary_mul CoreLean.opNorm_mul_le CoreLean.opNorm_conjTranspose

-- lem:action
#assert_standard_axioms CoreLean.action_gaugeField CoreLean.action_gauge CoreLean.imW_plaq_gauge CoreLean.actionTerm_polynomial

-- lem:covariance
#assert_standard_axioms CoreLean.pair0_Dfw CoreLean.pair1_D0 CoreLean.pair2_D1 CoreLean.Dfw_gauge CoreLean.Dbw_gauge CoreLean.D0_gauge CoreLean.Ds1_gauge CoreLean.D1_gauge
#assert_standard_axioms CoreLean.Ds2_gauge CoreLean.Lap_gauge CoreLean.D1_D0


-- lem:product-plaquette
#assert_standard_axioms CoreLean.plaq_expMul CoreLean.productExponent_two CoreLean.productExponent_three CoreLean.productExponent_sum

-- lem:gaussian-splitting
#assert_standard_axioms CoreLean.gaussian_splitting CoreLean.gaussian_splitting_integral

-- lem:interpolation
#assert_standard_axioms CoreLean.interpolation

-- lem:summation (eq:chain-summation from eq:summation)
#assert_standard_axioms CoreLean.chain_summation

-- lem:lie-algebra (from the named input) and lem:norms (iii) without π
#assert_standard_axioms CoreLean.exp_conj_mem CoreLean.GaugeGroup.commutator_mem_lieC CoreLean.GaugeGroup.conjTranspose_mem_lieC CoreLean.GaugeGroup.lie_inter_I_lie CoreLean.GaugeGroup.Ad_mem_lieC CoreLean.GaugeGroup.Ad_surj_lieC CoreLean.GaugeGroup.Ad_mem_lie CoreLean.GaugeGroup.Ad_surj_lie
#assert_standard_axioms CoreLean.GaugeGroup.hs_Ad CoreLean.GaugeGroup.opNorm_Ad

-- lem:heat-kernel: the one-dimensional kernel and the semigroup
#assert_standard_axioms CoreLean.heatKernel1_neg CoreLean.heatKernel1_antitone CoreLean.hasSum_sq_heatKernel1 CoreLean.heatKernel1_zero_le CoreLean.hasSum_heatKernel1_cos CoreLean.hasSum_heatKernel1_conv CoreLean.hasSum_heatKernel_conv

-- lem:heat-kernel (i)-(iii)
#assert_standard_axioms CoreLean.heatOp_translate CoreLean.heatOp_const CoreLean.norm_heatOp_le CoreLean.heatOp_dfw CoreLean.heatOp_dbw CoreLean.norm_dfw_heatOp_le CoreLean.norm_dbw_heatOp_le CoreLean.norm_dfw_heatOp_le_holder
#assert_standard_axioms CoreLean.norm_dbw_heatOp_le_holder

-- eq:heat-higher, the semigroup, the second remark
#assert_standard_axioms CoreLean.heatOp_add CoreLean.norm_dif_dif_heatOp_le CoreLean.norm_dif_dif_heatOp_le_holder CoreLean.norm_dif_dif_dif_heatOp_le_holder CoreLean.norm_sub_le_l1

-- prop:free-schauder
#assert_standard_axioms CoreLean.lap_resolvent_add CoreLean.eq_resolvent CoreLean.norm_resolvent_le CoreLean.norm_dif_resolvent_le CoreLean.norm_dif_resolvent_sub_le CoreLean.norm_dif_dif_resolvent_le CoreLean.norm_dif_dif_resolvent_sub_le

-- lem:cube-count (on the torus)
#assert_standard_axioms CoreLean.wallGraph_degree_le CoreLean.domain_sum CoreLean.exists_tour CoreLean.IsTour.dist_le CoreLean.card_near_le CoreLean.exists_admissible CoreLean.card_le_size CoreLean.dist_le_size
#assert_standard_axioms CoreLean.domain_sum_torus

-- lem:kernel-inverse
#assert_standard_axioms CoreLean.opBound_of_entry CoreLean.kernel_inverse CoreLean.coercive_of_real CoreLean.coercive_lie

-- lem:norms (iii)(b), (iv): the projection π
#assert_standard_axioms CoreLean.inner_flat_ntr CoreLean.norm_flat CoreLean.proj_mem CoreLean.proj_orth CoreLean.proj_eq CoreLean.proj_add CoreLean.proj_smul CoreLean.hs_proj_le
#assert_standard_axioms CoreLean.opNorm_proj_le CoreLean.proj_conjTranspose CoreLean.proj_Ad

-- lem:distance
#assert_standard_axioms CoreLean.dist1_le_wdist CoreLean.wdist_le CoreLean.wdist_self CoreLean.eq_of_wdist_eq_zero CoreLean.wdist_comm CoreLean.wdist_triangle CoreLean.wdist_ne_top CoreLean.wdist_ge_layers

-- lem:product: eq:adjoint-lipschitz, eq:four-exponentials
#assert_standard_axioms CoreLean.norm_exp_sub_exp_le CoreLean.norm_Ad_exp_sub_le CoreLean.norm_Ad_exp_sub_Ad_exp_le CoreLean.hs_Ad_exp_sub_le CoreLean.hs_Ad_exp_sub_Ad_exp_le CoreLean.norm_four_exp_sub_le CoreLean.four_exp_inv CoreLean.norm_four_exp_inv_sub_le

-- lem:product: Ψ
#assert_standard_axioms CoreLean.psi_eq_Log CoreLean.exp_I_psi CoreLean.psi_zero_left CoreLean.psi_zero_right CoreLean.analyticOnNhd_psi CoreLean.psi_mem CoreLean.LogM_Ad CoreLean.Ad_psi
#assert_standard_axioms CoreLean.norm_psi_le CoreLean.psi_lipschitz

-- def:current, lem:hessian(i)
#assert_standard_axioms CoreLean.curv_antisymm CoreLean.ntr_mul_proj CoreLean.D1_mem CoreLean.hasDerivAt_ntr_reW CoreLean.hasDerivAt_action_expMul

-- eq:action-expansion along a ray, eq:hessian-form
#assert_standard_axioms CoreLean.phi3_le CoreLean.actionTerm_expansion CoreLean.sum_first_order CoreLean.sum_second_order CoreLean.action_expansion

-- def:hessian: the operator Δ(U) = D^*D + Δ'(U)
#assert_standard_axioms CoreLean.hessBil_self CoreLean.hessBil_comm CoreLean.trEquiv_symm_spec CoreLean.hessOp'_mem CoreLean.hessOp'_spec CoreLean.pair1_hessOp' CoreLean.action_expansion_hessOp

-- lem:hessian(ii)
#assert_standard_axioms CoreLean.hessTermBil_single_eq_zero CoreLean.norm_hessTermBil_single_le CoreLean.card_starPlaq_le CoreLean.norm_hessOp'_le CoreLean.hessOp'_local

-- lem:cube-gauge
#assert_standard_axioms CoreLean.hs_mul_sub_one_le CoreLean.cube_gauge_tree CoreLean.treeHol_succ CoreLean.treeGauge_tree CoreLean.boxData_treeGauge CoreLean.cube_gauge

-- lem:parameter-expansion
#assert_standard_axioms CoreLean.ParamExp.ftc_line CoreLean.ParamExp.continuousOn_iterInt CoreLean.ParamExp.expansion CoreLean.ParamExp.norm_pd_le CoreLean.ParamExp.norm_term_le CoreLean.ParamExp.term_eq_zero CoreLean.ParamExp.parameter_expansion

-- lem:parameter-walks
#assert_standard_axioms CoreLean.ParamWalks.count_ball_le CoreLean.ParamWalks.count_chain_le CoreLean.ParamWalks.count_lt CoreLean.ParamWalks.count_le CoreLean.ParamWalks.parameter_walks

-- lem:composition
#assert_standard_axioms CoreLean.Composition.Setting.zpow_a_le CoreLean.Composition.chain_bound CoreLean.Composition.W_le_exp CoreLean.Composition.composition

-- def:lattices on the fine lattice: cells and their nesting
#assert_standard_axioms CoreLean.Blocks.cd_sub_cen1_le CoreLean.Blocks.eq_cen1 CoreLean.Blocks.cen1_cen1 CoreLean.Blocks.card_near_le

-- def:sequence, lem:block-partition
#assert_standard_axioms CoreLean.Blocks.DomSeq.sc_cen CoreLean.Blocks.DomSeq.far CoreLean.Blocks.DomSeq.T_ge CoreLean.Blocks.DomSeq.card_near CoreLean.Blocks.DomSeq.abs_T_sub_le CoreLean.Blocks.DomSeq.abs_zeta_sub_le CoreLean.Blocks.DomSeq.block_partition

-- lem:support-continuation
#assert_standard_axioms CoreLean.SupportCont.hs_plaq_sub_le CoreLean.SupportCont.opNorm_curv_le CoreLean.SupportCont.opNorm_current_le CoreLean.SupportCont.current_local CoreLean.SupportCont.six_noCorner CoreLean.SupportCont.plaq_cont CoreLean.SupportCont.current_cont

-- lem:transports
#assert_standard_axioms CoreLean.Transports.bond_bounds CoreLean.Transports.hol_bound CoreLean.Transports.hol_compare CoreLean.Transports.path_ends CoreLean.Transports.two_bound CoreLean.Transports.transports CoreLean.Transports.transports_near

-- lem:wide-class(i)
#assert_standard_axioms CoreLean.Blocks.DomSeq.dinf_lt_of_cube CoreLean.Blocks.DomSeq.unionCells_pred CoreLean.Blocks.DomSeq.wide_class

-- lem:wide-class in the covering space, (ii)
#assert_standard_axioms CoreLean.Blocks.DomSeq.wide_class_lift CoreLean.Blocks.DomSeq.mem_box_of_near CoreLean.Blocks.DomSeq.wide_cube CoreLean.Blocks.DomSeq.wide_gauge CoreLean.Blocks.DomSeq.wide_plaquettes CoreLean.Blocks.DomSeq.wide_plaquettes_torus CoreLean.Blocks.DomSeq.box_in_R

-- shortest paths
#assert_standard_axioms CoreLean.Transports.between_of_shortest CoreLean.Transports.cd_le_of_between CoreLean.Transports.shortest_in_cube

-- lem:divergence-conversion
#assert_standard_axioms CoreLean.Transports.local_holder CoreLean.Transports.divergence_identity CoreLean.Transports.ptilde_bound CoreLean.Transports.divergence_conversion

-- eq:summation: the lattices and cells on the torus
#assert_standard_axioms CoreLean.Summation.eq_of_lt CoreLean.Summation.cell_nest CoreLean.Summation.ContSeq.cell_subset_Ω CoreLean.Summation.ContSeq.cellOpen_disjoint CoreLean.Summation.ContSeq.scale_cellOpen CoreLean.Summation.ContSeq.wdist_cell_le

-- eq:summation: the measure of the sublevel sets, the averaging, the layer sums
#assert_standard_axioms CoreLean.Summation.volume_cellOpen_ge CoreLean.Summation.volume_dist1_lt_le CoreLean.Summation.ContSeq.dist1_lt_of_wdist_lt CoreLean.Summation.ContSeq.average_cell CoreLean.Summation.ContSeq.lintegral_exp_eq CoreLean.Summation.ContSeq.layer_bound CoreLean.Summation.ContSeq.layer_sum CoreLean.Summation.ContSeq.term_le

-- lem:summation: eq:summation and eq:chain-summation on the determining set
#assert_standard_axioms CoreLean.Summation.ContSeq.summation CoreLean.Summation.ContSeq.one_le_c1 CoreLean.Summation.ContSeq.chain_summation_B

-- lem:walk-expansion-product (abstract): products and series of families of walk terms
#assert_standard_axioms CoreLean.WalkProduct.product_unlinked CoreLean.WalkProduct.product_bound CoreLean.WalkProduct.product_majorant CoreLean.WalkProduct.series_step CoreLean.WalkProduct.series_bound CoreLean.WalkProduct.chainSum_le CoreLean.WalkProduct.series_majorant CoreLean.WalkProduct.one_sub_inverse
#assert_standard_axioms CoreLean.WalkProduct.parameters_majorant CoreLean.WalkProduct.one_cube

-- lem:ward: the Ward identities
#assert_standard_axioms CoreLean.Ward.norm_φQm_sub_exp_le CoreLean.Ward.norm_φQp_add_one_le CoreLean.Ward.master CoreLean.Ward.iteratedDeriv_ray CoreLean.Ward.cubic_eq_zero CoreLean.Ward.ward_diagonal CoreLean.Ward.polar2 CoreLean.Ward.polar3
#assert_standard_axioms CoreLean.Ward.WardData.D_perm CoreLean.Ward.WardData.ward_i CoreLean.Ward.WardData.D1_eq_zero CoreLean.Ward.WardData.ward_ii CoreLean.Ward.WardData.ward_three CoreLean.Ward.WardData.ward_four CoreLean.Ward.complex_invariance CoreLean.Ward.HermLie.mem_gc_iff
#assert_standard_axioms CoreLean.Ward.HermLie.lie_mem CoreLean.Ward.HermLie.centre_gc CoreLean.Ward.HermLie.perfect

-- lem:gauge-fixing
#assert_standard_axioms CoreLean.GaugeFixing.integral_prod_mul_inv CoreLean.GaugeFixing.gauge_fixing

-- lem:current-expansion (ii)
#assert_standard_axioms CoreLean.Kop_eq CoreLean.comm_eq CoreLean.comm_self CoreLean.hol_gamma CoreLean.norm_comm_le CoreLean.norm_Kop_le

-- lem:current-expansion (i): the curvature of the product
#assert_standard_axioms CoreLean.phi3_le_fifth CoreLean.norm_imW_three_le CoreLean.norm_imW_four_le CoreLean.exp_pair_bounds CoreLean.curvature_product

-- lem:current-expansion (i): the remainder
#assert_standard_axioms CoreLean.remainder_eq CoreLean.norm_dbw_diff_le CoreLean.norm_dbw_comm_le CoreLean.norm_remainder_le CoreLean.current_remainder

-- lem:cubic-gradient, step (a): the action along curves
#assert_standard_axioms CoreLean.hasDerivAt_plaq_curve CoreLean.hasDerivAt_action_curve

-- lem:cubic-gradient, the gradient of the action
#assert_standard_axioms CoreLean.hasDerivAt_expMul_add CoreLean.Eop_mem CoreLean.ntr_Eop_mul CoreLean.hasDerivAt_action_add CoreLean.pair1_hessOp_eq CoreLean.hasDerivAt_V0 CoreLean.hessOp_add_smul CoreLean.analyticAt_action_expMul
#assert_standard_axioms CoreLean.norm_taylor_two_le CoreLean.second_order_zero CoreLean.N0_ray CoreLean.norm_N0_le CoreLean.norm_g_le CoreLean.norm_g_scale CoreLean.cubic_gradient_bond CoreLean.Blocks.DomSeq.near
#assert_standard_axioms CoreLean.Blocks.DomSeq.cubic_gradient CoreLean.functional CoreLean.potential_difference CoreLean.hasDerivAt_Vpot CoreLean.hasDerivAt_Vpot_hess CoreLean.hessian_minimiser CoreLean.Linearising.Data.linearising_exists CoreLean.Linearising.Data.linearising_unique
#assert_standard_axioms CoreLean.Linearising.Data.linearising_relative_average CoreLean.Linearising.Data.linearising_star CoreLean.Linearising.Data.linearising_injective CoreLean.Linearising.Data.linearising_surjective CoreLean.landau_form_vanishes CoreLean.functional_landau CoreLean.Linearising.Data.fix_lipschitz CoreLean.Linearising.Data.hasFDerivAt_fix
#assert_standard_axioms CoreLean.Linearising.Data.dfix_eq CoreLean.Linearising.Data.dfix_weighted CoreLean.Linearising.Data.norm_T_le CoreLean.Linearising.Data.dfix3_weighted CoreLean.Linearising.norm_taylor_two_le_ball CoreLean.Linearising.remainder_second CoreLean.Linearising.remainder_third CoreLean.Linearising.Data.fix_vanishes
#assert_standard_axioms CoreLean.Average.avg_covariant CoreLean.Average.avg_reverse CoreLean.GlobalBounds.weighted_kernel_bound CoreLean.GlobalBounds.global_kernel_bound CoreLean.leibniz_fw CoreLean.leibniz_bw CoreLean.gaugeDefect_eq CoreLean.vertex_polarised
#assert_standard_axioms CoreLean.pair_Xi_a CoreLean.mVert_decomp CoreLean.norm_mTilde_le CoreLean.WalksG.first_remainder CoreLean.WalksG.series CoreLean.WalksG.walk_expansion CoreLean.WalksG.walk_term_eq_zero CoreLean.WalksG.walk_bound
#assert_standard_axioms CoreLean.WalksG.remainder_kernel CoreLean.WalksG.remainder_norm_le CoreLean.WalksG.walks_G CoreLean.WalkCommutators.leibniz_first CoreLean.WalkCommutators.leibniz_second CoreLean.WalkCommutators.comm_DD_first CoreLean.WalkCommutators.comm_DD_second CoreLean.WalkCommutators.comm_kernel
#assert_standard_axioms CoreLean.WalkCommutators.Tbw_Dfw CoreLean.WalkCommutators.Dbw_Tfw CoreLean.WalkCommutators.comm_lap_scalar CoreLean.WalkCommutators.comm_lap_divergence CoreLean.WalkCommutators.pair0_Lap CoreLean.WalkCommutators.comm_antisymm CoreLean.WalkCommutators.symm_inverse CoreLean.WalkCommutators.transposed_factor
#assert_standard_axioms CoreLean.WalkCommutators.comm_lap_antisymm CoreLean.WalkIdentities.comm_Delta CoreLean.WalkIdentities.comm_projections CoreLean.WalkIdentities.first_remainder_cube CoreLean.WalkIdentities.first_remainder_G CoreLean.WalkIdentities.first_remainder_block_cube CoreLean.WalkIdentities.first_remainder_block CoreLean.WalkIdentities.domain_difference
#assert_standard_axioms CoreLean.WalkIdentities.sq_difference CoreLean.WalkIdentities.block_inverse_difference CoreLean.WalkIdentities.projection_difference CoreLean.WalkIdentities.inverse_of_remainder CoreLean.WalkIdentities.inverse_transposed CoreLean.PartitionUnity.smoothTransition_add_one_sub CoreLean.PartitionUnity.psi_add_psi_one_sub CoreLean.PartitionUnity.contDiff_prof
#assert_standard_axioms CoreLean.PartitionUnity.prof_nonneg CoreLean.PartitionUnity.prof_eq_one CoreLean.PartitionUnity.prof_eq_zero CoreLean.PartitionUnity.exists_lipschitz_prof CoreLean.PartitionUnity.sum_prof_sq CoreLean.PartitionUnity.grid_sum CoreLean.PartitionUnity.phi_perm CoreLean.PartitionUnity.phi_reflect
#assert_standard_axioms CoreLean.PartitionUnity.normalise CoreLean.CubeSmallField.psi_lip9 CoreLean.CubeSmallField.norm_psi_le9 CoreLean.CubeSmallField.transported_difference CoreLean.CubeSmallField.cube_small_field_i CoreLean.Schur.schur CoreLean.Schur.schur_sqrt CoreLean.Schur.row_sum_le
#assert_standard_axioms CoreLean.GroupMean.norm_Phi_le CoreLean.GroupMean.Phi_lip CoreLean.GroupMean.sum_psi_eq_zero_iff CoreLean.GroupMean.group_mean CoreLean.GroupMean.norm_le_two_max CoreLean.GroupMean.group_mean_lieC CoreLean.GroupMean.T_perm CoreLean.GroupMean.log_eq_I_psi
#assert_standard_axioms CoreLean.GroupMean.quotient CoreLean.GroupMean.right_mul CoreLean.GroupMean.solves_Ad CoreLean.GroupMean.expansion_bounds CoreLean.GroupMean.expansion CoreLean.WalkIdentities.sq_domain_difference CoreLean.WalkConstants.walk_small_gauge CoreLean.WalkConstants.walk_small_total
#assert_standard_axioms CoreLean.WalkConstants.walk_factor_ii CoreLean.WalkConstants.walk_factor_iii CoreLean.WalkConstants.walk_factor_v CoreLean.WalkConstants.cube_plaquettes CoreLean.WalkConstants.vector_commutator_ii CoreLean.WalkConstants.vector_commutator_i CoreLean.BlockAverageTransports.composite CoreLean.BlockAverageTransports.blockAvg_single
#assert_standard_axioms CoreLean.BlockAverageTransports.pert_of_avg CoreLean.BlockAverageTransports.near_iso CoreLean.BlockAverageTransports.W_bound CoreLean.BlockAverageTransports.sum_inv_pow_le CoreLean.BlockAverageTransports.sum_alpha_le CoreLean.BlockAverageTransports.block_average_transports CoreLean.norm_exp_sub_one_sub_le CoreLean.norm_exp_mul_exp_sub_le
#assert_standard_axioms CoreLean.exp_natCast_smul CoreLean.continuous_exp_of_one CoreLean.lie_product CoreLean.GaugeGroup.add_mem_lie CoreLean.GaugeGroup.isClosed_lie CoreLean.GaugeGroup.Ad_mem_lie CoreLean.GaugeGroup.bracket_mem_lie CoreLean.GaugeGroup.lieInput_of_isClosed
#assert_standard_axioms CoreLean.analyticOnNhd_LogM CoreLean.exp_LogM CoreLean.LogM_Ad CoreLean.LogM_exp CoreLean.LogM_exp_I_mem CoreLean.ChartBounds.scalar_bounds CoreLean.ChartBounds.opNorm_diagonal_le CoreLean.ChartBounds.hs_diagonal_le
#assert_standard_axioms CoreLean.ChartBounds.chart_iii CoreLean.Transports.eq_of_d1_eq_zero CoreLean.Transports.pend_mem CoreLean.Transports.sup_le CoreLean.Transports.ratio_le CoreLean.Transports.holder_transports_ii CoreLean.Transports.holder_transports_iii CoreLean.ChartBounds.aeval_diagonal
#assert_standard_axioms CoreLean.ChartBounds.commute_aeval CoreLean.ChartBounds.exp_I_spectral CoreLean.ChartBounds.eq_aeval_exp CoreLean.ChartBounds.eq_zero_of_exp_I_eq_one CoreLean.ChartBounds.exp_I_injOn CoreLean.ChartBounds.chart_domain CoreLean.ChartBounds.chart_well_defined CoreLean.norm_exp_neg_mul_exp_add_sub_le
#assert_standard_axioms CoreLean.tendsto_pow_of_tendsto_smul CoreLean.conjTranspose_neg_I_smul_LogM CoreLean.GaugeGroup.mem_lie_of_seq CoreLean.GaugeGroup.eventually_log_mem CoreLean.GaugeGroup.chart_ii

-- lem:average with the chart of lem:chart (ChartAverage)
#assert_standard_axioms CoreLean.norm_inv_sub_one CoreLean.norm_prod_sub_one_le CoreLean.GaugeGroup.logInput CoreLean.GaugeGroup.avg_covariant_chart CoreLean.GaugeGroup.avg_reverse_chart CoreLean.GaugeGroup.beta_mem_lie CoreLean.GaugeGroup.avg_mem CoreLean.GaugeGroup.average_domain
#assert_standard_axioms CoreLean.GaugeGroup.average_domain_constants

-- lem:axial-representative, lem:chain-transport (i)–(ii), lem:admissible-explicit (i)–(iii) (AxialGauge)
#assert_standard_axioms CoreLean.Axial.rep_unique CoreLean.Axial.rep_compat CoreLean.Axial.axial_representative CoreLean.Axial.axial_representative_covariant CoreLean.Axial.tau_covariant CoreLean.Axial.tau_trivial CoreLean.Axial.avg_pow_eq CoreLean.Axial.N_eq
#assert_standard_axioms CoreLean.Axial.admissible_unique

-- lem:moved-transports (i), lem:gauged-bound (MovedTransports)
#assert_standard_axioms CoreLean.norm_sub_le_of_bounded CoreLean.moved_transports_i CoreLean.norm_prod_exp_sub_one_le CoreLean.geom_L_sum CoreLean.gauged_bound

-- cor:axial-straight (AxialStraight)
#assert_standard_axioms CoreLean.AxialStraight.sigma_le CoreLean.AxialStraight.axial_straight

-- lem:moved-transports (ii) (MovedTransportsII)
#assert_standard_axioms CoreLean.norm_psi_sub_add_le CoreLean.exists_exp_prod CoreLean.moved_transports_ii

-- lem:axial-smallness (AxialSmallness)
#assert_standard_axioms CoreLean.AxialSmallness.norm_star_sub_one CoreLean.AxialSmallness.norm_mul_star_sub_one CoreLean.AxialSmallness.norm_conj_sub_one CoreLean.AxialSmallness.axial_path_difference CoreLean.AxialSmallness.mean_path_bound CoreLean.AxialSmallness.bond_reduction CoreLean.AxialSmallness.between_blocks CoreLean.AxialSmallness.axial_smallness_one_block
#assert_standard_axioms CoreLean.AxialSmallness.axial_smallness_between

-- the analytic inputs of lem:moved-transports and lem:axial-smallness (MeanTransports, MovedTransportsII)
#assert_standard_axioms CoreLean.moved_exponents CoreLean.MeanTransports.meanV_spec CoreLean.MeanTransports.meanV_unique CoreLean.MeanTransports.meanV_lipschitz CoreLean.MeanTransports.mean_spec CoreLean.MeanTransports.mean_unique CoreLean.MeanTransports.mean_exp CoreLean.MeanTransports.moved_transports_i_mean
#assert_standard_axioms CoreLean.MeanTransports.moved_prod CoreLean.MeanTransports.norm_movedExps_le CoreLean.MeanTransports.moved_transports_ii_mean CoreLean.MeanTransports.GaugeGroup'.avg_path_factor CoreLean.MeanTransports.GaugeGroup'.kappa_bound CoreLean.LatticePaths.inv_val_eq_star CoreLean.LatticePaths.IsU.mul CoreLean.LatticePaths.IsU.inv
#assert_standard_axioms CoreLean.LatticePaths.IsU.one CoreLean.LatticePaths.norm_mul_sub_one_le CoreLean.LatticePaths.norm_conj_sub_one' CoreLean.LatticePaths.norm_inv_sub_one' CoreLean.LatticePaths.val_isU CoreLean.LatticePaths.hol_isU CoreLean.LatticePaths.hol_cons CoreLean.LatticePaths.hol_append
#assert_standard_axioms CoreLean.LatticePaths.plaq_self CoreLean.Bond.shift_plus CoreLean.Bond.shift_shift CoreLean.LatticePaths.rung_plus CoreLean.LatticePaths.chain_shift CoreLean.LatticePaths.endpt_shift CoreLean.LatticePaths.map_shift_shift CoreLean.LatticePaths.plaqBound_all
#assert_standard_axioms CoreLean.LatticePaths.mem_of_eq CoreLean.LatticePaths.norm_sub_one_eq_of_eq CoreLean.LatticePaths.unit_square CoreLean.LatticePaths.ladder CoreLean.LatticePaths.chain_seg CoreLean.LatticePaths.endpt_seg CoreLean.LatticePaths.length_seg CoreLean.LatticePaths.map_shift_seg
#assert_standard_axioms CoreLean.LatticePaths.map_shift_zero CoreLean.LatticePaths.iterated_ladder CoreLean.LatticePaths.segZ_eq CoreLean.LatticePaths.natAbs_smul_dvec CoreLean.LatticePaths.endpt_segZ CoreLean.LatticePaths.chain_segZ CoreLean.LatticePaths.length_segZ CoreLean.LatticePaths.map_shift_segZ
#assert_standard_axioms CoreLean.LatticePaths.rectangle CoreLean.LatticePaths.ofs_add_single CoreLean.LatticePaths.ofs_zero CoreLean.LatticePaths.inBox_rect CoreLean.LatticePaths.nsmul_dvec CoreLean.LatticePaths.btw_zi CoreLean.LatticePaths.mem_seg_iff CoreLean.LatticePaths.rect_ladderIn
#assert_standard_axioms CoreLean.LatticePaths.stair_append CoreLean.LatticePaths.stair_swap CoreLean.LatticePaths.bstep_cases CoreLean.LatticePaths.bstep_perm CoreLean.LatticePaths.bstep_six_aux CoreLean.LatticePaths.bstep_six CoreLean.LatticePaths.offs_nodup CoreLean.LatticePaths.inBox_sel
#assert_standard_axioms CoreLean.LatticePaths.blockPaths_bound CoreLean.LatticePaths.seg_succ_end CoreLean.LatticePaths.hol_segZ_succ CoreLean.LatticePaths.chain_append CoreLean.LatticePaths.endpt_append CoreLean.LatticePaths.offs_append CoreLean.LatticePaths.chain_endpt_stair CoreLean.LatticePaths.length_stair
#assert_standard_axioms CoreLean.LatticePaths.stair_congr CoreLean.LatticePaths.offs_congr CoreLean.LatticePaths.stair_shift CoreLean.LatticePaths.mem_stair CoreLean.LatticePaths.partial_tail CoreLean.LatticePaths.strip CoreLean.LatticePaths.stair_cons CoreLean.LatticePaths.ofs_ofs
#assert_standard_axioms CoreLean.LatticePaths.stair_base CoreLean.LatticePaths.segZ_zero CoreLean.LatticePaths.hol_segZ_add CoreLean.LatticePaths.move_back CoreLean.LatticePaths.front_segment CoreLean.LatticePaths.sum_natAbs_le CoreLean.LatticePaths.perm_bound CoreLean.LatticePaths.paths_pair_bound
#assert_standard_axioms CoreLean.LatticePaths.plaqBound_mono CoreLean.LatticePaths.boxR_shift_subset CoreLean.LatticePaths.inBox_shift CoreLean.LatticePaths.stair_shift_nat CoreLean.LatticePaths.offs_perm CoreLean.LatticePaths.loop_bound CoreLean.LatticeKappa.IsGField.gauge CoreLean.LatticeKappa.IsGField.val_mem
#assert_standard_axioms CoreLean.LatticeKappa.IsGField.hol_mem CoreLean.LatticeKappa.kappa_lattice CoreLean.LatticeKappa.permutations_family CoreLean.LatticeKappa.transport_lattice CoreLean.LatticeKappa.norm_mul_inv_sub_one'' CoreLean.LatticeKappa.axial_one_block_lattice CoreLean.LatticeKappa.avg_path_factor_lattice CoreLean.LatticeKappa.norm_mul6_sub_one_le
#assert_standard_axioms CoreLean.LatticeKappa.isU_of_mem CoreLean.LatticeKappa.axial_between_lattice CoreLean.LatticeKappa.moved_iii_lattice

-- cor:axial-straight, the box geometry (BoxGeometry)
#assert_standard_axioms CoreLean.BoxGeometry.par_eq_of_blk CoreLean.BoxGeometry.nest CoreLean.BoxGeometry.incl CoreLean.BoxGeometry.par_bond CoreLean.BoxGeometry.excl CoreLean.BoxGeometry.inB_iff CoreLean.BoxGeometry.side_par CoreLean.BoxGeometry.neighbour
#assert_standard_axioms CoreLean.BoxGeometry.top_points CoreLean.BoxGeometry.mixed_orient CoreLean.BoxGeometry.top_bond CoreLean.BoxGeometry.exists_ctilde CoreLean.BoxGeometry.blocks_sub_B CoreLean.BoxGeometry.sval_one CoreLean.BoxGeometry.sval_between CoreLean.BoxGeometry.not_one_and_between
#assert_standard_axioms CoreLean.BoxGeometry.axial_straight_box

-- cor:axial-straight, the reference field V₀ and lem:axial-smallness for it (AxialReference)
#assert_standard_axioms CoreLean.AxialReference.rep_unique CoreLean.AxialReference.V0_mem CoreLean.AxialReference.val_inside CoreLean.AxialReference.transports_V0 CoreLean.AxialReference.plaq_V0 CoreLean.AxialReference.plaqBound_V0 CoreLean.AxialReference.hol_cross CoreLean.AxialReference.hol_ctilde
#assert_standard_axioms CoreLean.AxialReference.avg_V0 CoreLean.AxialReference.axial_one_block_id CoreLean.AxialReference.axial_between_V0

-- cor:axial-straight on the lattices T^(i): coordinates and the comparison of the bounds (AxialStraightLattice)
#assert_standard_axioms CoreLean.AxialStraightLattice.qt_eq CoreLean.AxialStraightLattice.qt_spec CoreLean.AxialStraightLattice.blk_of_inM CoreLean.AxialStraightLattice.inM_of_blk CoreLean.AxialStraightLattice.between_dir CoreLean.AxialStraightLattice.img_add CoreLean.AxialStraightLattice.sum_le_three CoreLean.AxialStraightLattice.bound_one
#assert_standard_axioms CoreLean.AxialStraightLattice.bound_between CoreLean.AxialStraightLattice.small_aux CoreLean.AxialStraightLattice.axial_straight_lattice

-- prop:regular-averages (i)–(ii)
#assert_standard_axioms CoreLean.RegularAverages.norm_LogM_le CoreLean.RegularAverages.norm_LogM_sub_le CoreLean.RegularAverages.prod_exp_bound CoreLean.RegularAverages.prod_exp_small CoreLean.RegularAverages.hol_lin CoreLean.RegularAverages.hol_gauge CoreLean.RegularAverages.avgB_lin CoreLean.RegularAverages.stokes
#assert_standard_axioms CoreLean.RegularAverages.gauge_bound CoreLean.RegularAverages.good_of_ends CoreLean.RegularAverages.avgB_gauge CoreLean.RegularAverages.plaqAvg_gauge CoreLean.RegularAverages.lin_cancel CoreLean.RegularAverages.stokes_sq CoreLean.RegularAverages.boxD_eq_blocks CoreLean.RegularAverages.bond_hyps
#assert_standard_axioms CoreLean.RegularAverages.plaq_good CoreLean.RegularAverages.regular_averages_i CoreLean.RegularAverages.plaqIn_box CoreLean.RegularAverages.Hw_step CoreLean.RegularAverages.Hw_dvd CoreLean.RegularAverages.inR_iff_blocks CoreLean.RegularAverages.inR_of_box CoreLean.RegularAverages.img_unit
#assert_standard_axioms CoreLean.RegularAverages.regular_averages_ii

-- cor:axial-straight with the plaquette hypothesis at the finest scale
#assert_standard_axioms CoreLean.AxialRegular.ofs_inj_lt CoreLean.AxialRegular.decode_pt CoreLean.AxialRegular.decode CoreLean.AxialRegular.inB_of_inR CoreLean.AxialRegular.corners_inB CoreLean.AxialRegular.torus_ge CoreLean.AxialRegular.plaq_levels CoreLean.AxialRegular.axial_regular

-- def:block-paths: the family 𝐆(y, x), and the averages for it
#assert_standard_axioms CoreLean.BlockPaths.offP_inM CoreLean.BlockPaths.offP_inj CoreLean.BlockPaths.offP_surj CoreLean.BlockPaths.card_pts CoreLean.BlockPaths.ords_perm CoreLean.BlockPaths.card_ords_pos CoreLean.BlockPaths.card_ords CoreLean.BlockPaths.ordG_perm
#assert_standard_axioms CoreLean.BlockPaths.stair_zero_coords CoreLean.BlockPaths.stair_ordG CoreLean.BlockPaths.regular_averages_i_G CoreLean.BlockPaths.regular_averages_ii_G CoreLean.BlockPaths.axial_regular_G

-- cor:moved-plaquette
#assert_standard_axioms CoreLean.MovedPlaquette.moved_identity CoreLean.MovedPlaquette.sum_identity CoreLean.MovedPlaquette.norm_sub_Ad_le CoreLean.MovedPlaquette.moved_plaquette

-- lem:chain-transport (iii)
#assert_standard_axioms CoreLean.StraightExtension.ofs_rep CoreLean.StraightExtension.rep_succ CoreLean.StraightExtension.val_agree CoreLean.StraightExtension.hol_agree CoreLean.StraightExtension.box_pt CoreLean.StraightExtension.paths_in CoreLean.StraightExtension.level_step CoreLean.StraightExtension.straight_extension_averages

-- lem:group-mean: inverses and G
#assert_standard_axioms CoreLean.GroupMean.psi_neg_left CoreLean.GroupMean.mean_inverse CoreLean.GroupMean.mean_inverse_unique CoreLean.GroupMean.elements_of_G CoreLean.GroupMean.psi_mem_lie CoreLean.GroupMean.group_mean_lie

-- lem:admissible-explicit (iii) values in G, (iv)
#assert_standard_axioms CoreLean.Axial.rep_mem CoreLean.Axial.admissible_mem CoreLean.Axial.admissible_eq

-- lem:block-interpolation: the space g^c_m
#assert_standard_axioms CoreLean.Schur.row_sum_vec CoreLean.Schur.norm_flat CoreLean.Schur.expand_S CoreLean.Schur.norm_cS_le CoreLean.Schur.norm_eS_le CoreLean.Schur.finrank_VS_le CoreLean.Schur.expand_E CoreLean.Schur.transpose_bound
#assert_standard_axioms CoreLean.Schur.hsF_le CoreLean.Schur.norm_sq_le_hsF CoreLean.Schur.block_interpolation CoreLean.Schur.lieC_star CoreLean.Schur.block_interpolation_lieC

-- lem:average (v)
#assert_standard_axioms CoreLean.RegularAverages.loops_domain CoreLean.RegularAverages.bond_hyps_one CoreLean.RegularAverages.average_domain

-- lem:average (ii), (iv) translations
#assert_standard_axioms CoreLean.StraightExtension.hol_congr_of CoreLean.StraightExtension.average_locality CoreLean.StraightExtension.val_translate CoreLean.StraightExtension.hol_translate CoreLean.StraightExtension.stair_translate CoreLean.StraightExtension.average_translate

-- lem:close-transports
#assert_standard_axioms CoreLean.LatticeKappa.hol_ratio CoreLean.LatticeKappa.isMeanOf_unique CoreLean.LatticeKappa.isMeanOf_mem CoreLean.LatticeKappa.norm_psi_le' CoreLean.LatticeKappa.expU_mul_expU CoreLean.LatticeKappa.close_transports

-- lem:group-mean: holomorphy
#assert_standard_axioms CoreLean.MeanTransports.analyticAt_Fm CoreLean.MeanTransports.meanV_differentiableAt CoreLean.MeanTransports.meanV_differentiableOn

-- lem:average (vi): holomorphy of the average
#assert_standard_axioms CoreLean.AverageHolo.exists_exp_prod_lieC CoreLean.AverageHolo.hol_decomp CoreLean.AverageHolo.analyticAt_hol CoreLean.AverageHolo.carrier_le_complexified CoreLean.AverageHolo.avgLogU_gauge CoreLean.AverageHolo.avgLogU_congr CoreLean.AverageHolo.length_lpath CoreLean.AverageHolo.average_analytic

-- lem:average (vi): the consistency (i) for complex B
#assert_standard_axioms CoreLean.AverageHolo.LogM_inv CoreLean.AverageHolo.near_moveC CoreLean.AverageHolo.hol_lpathRev CoreLean.AverageHolo.avgLogURev_eq CoreLean.AverageHolo.length_lpathRev CoreLean.AverageHolo.average_reverse_analytic

-- lem:average (iv) for the extension with Log, hence for complex B
#assert_standard_axioms CoreLean.AverageHolo.act_val CoreLean.AverageHolo.act_hol CoreLean.AverageHolo.hol_lpathZ_of_pieces CoreLean.AverageHolo.avgLogZ_congr CoreLean.AverageHolo.avgLogZ_translate CoreLean.AverageHolo.avgLogZ_perm CoreLean.AverageHolo.perm_families CoreLean.AverageHolo.avgLogZ_refl
#assert_standard_axioms CoreLean.AverageHolo.reflV_inM CoreLean.AverageHolo.avgLogZ_neg CoreLean.AverageHolo.avgLogZ_neg' CoreLean.AverageHolo.act_moveC CoreLean.AverageHolo.average_translate_complex CoreLean.AverageHolo.average_perm_complex CoreLean.AverageHolo.average_refl_complex

-- lem:average (iv) for the family 𝐆 of def:block-paths, for the chart and for Log
#assert_standard_axioms CoreLean.AverageHolo.avgLogZ_eq_avgZ CoreLean.AverageHolo.avgZ_congr CoreLean.AverageHolo.avgZ_translate CoreLean.AverageHolo.avgZ_perm CoreLean.AverageHolo.avgZ_refl CoreLean.AverageHolo.forall_lpathZ_reindex CoreLean.AverageHolo.avgZ_reindex CoreLean.AverageHolo.avgZ_neg
#assert_standard_axioms CoreLean.AverageHolo.hol_lpathZ_neg CoreLean.AverageHolo.avgG_translate CoreLean.AverageHolo.avgG_perm CoreLean.AverageHolo.avgG_refl CoreLean.AverageHolo.loopsG_translate CoreLean.AverageHolo.loopsG_perm CoreLean.AverageHolo.loopsG_refl CoreLean.AverageHolo.avgB_refl_self_G
#assert_standard_axioms CoreLean.AverageHolo.average_refl_self_complex

-- lem:partition-of-unity on the torus: (i), (ii), (iii)
#assert_standard_axioms CoreLean.PartitionUnity.prof_lip CoreLean.PartitionUnity.prof_second CoreLean.PartitionUnity.abs_rep_le CoreLean.PartitionUnity.abs_rep_add_le CoreLean.PartitionUnity.dT_triangle CoreLean.PartitionUnity.gT_lip_of CoreLean.PartitionUnity.gT_second_of CoreLean.PartitionUnity.torus_sum
#assert_standard_axioms CoreLean.PartitionUnity.torus_grid_sum CoreLean.PartitionUnity.card_nonzero_le CoreLean.PartitionUnity.Domains.scale CoreLean.PartitionUnity.Domains.card_T_le CoreLean.PartitionUnity.Domains.covering CoreLean.PartitionUnity.Domains.pu_mem CoreLean.PartitionUnity.Domains.pu_support CoreLean.PartitionUnity.Domains.pu_sum
#assert_standard_axioms CoreLean.PartitionUnity.DB.mul CoreLean.PartitionUnity.phi_DB CoreLean.PartitionUnity.F_second CoreLean.PartitionUnity.Domains.pu_lip CoreLean.PartitionUnity.Domains.pu_second CoreLean.PartitionUnity.partition_of_unity_ii CoreLean.PartitionUnity.Domains.pu_local CoreLean.PartitionUnity.Domains.pu_covariant
#assert_standard_axioms CoreLean.PartitionUnity.Domains.InD_transfer CoreLean.PartitionUnity.Domains.pu_perm CoreLean.PartitionUnity.Domains.pu_refl CoreLean.PartitionUnity.Domains.pu_translate

-- prop:interior-schauder
#assert_standard_axioms CoreLean.InteriorSchauder.chiK_eq_one CoreLean.InteriorSchauder.abs_chiK_add_sub_le CoreLean.InteriorSchauder.norm_Ad_pathT_sub_le CoreLean.InteriorSchauder.Hyp.norm_rem_le CoreLean.InteriorSchauder.resolvent_smul CoreLean.InteriorSchauder.Hyp.w_eq CoreLean.InteriorSchauder.Hyp.Dfw_eq_Phi CoreLean.InteriorSchauder.Hyp.norm_E_walk_le
#assert_standard_axioms CoreLean.InteriorSchauder.interior_schauder

-- lem:contracted-geometry
#assert_standard_axioms CoreLean.Contracted.Grid.join_pieces CoreLean.Contracted.Grid.mass CoreLean.Contracted.Grid.count_mass CoreLean.Contracted.Grid.d_empty_eq_size CoreLean.Contracted.Grid.contracted_i CoreLean.Contracted.Grid.contracted_ii CoreLean.Contracted.Grid.contracted_iii CoreLean.Contracted.Grid.prime_isLeast
#assert_standard_axioms CoreLean.Contracted.Grid.contracted_iv CoreLean.Contracted.Grid.contracted_v CoreLean.Contracted.Grid.touch_iff_inter

-- Schwarz and Cauchy on balls (for prop:relative-average and the averaging chain)
#assert_standard_axioms CoreLean.SchwarzCauchy.schwarz_one CoreLean.SchwarzCauchy.schwarz_two CoreLean.SchwarzCauchy.cauchy_fderiv CoreLean.RelativeAverage.average_of_product CoreLean.RelativeAverage.trans_differentiableAt CoreLean.RelativeAverage.avgM_differentiableAt CoreLean.RelativeAverage.siteFactor_differentiableAt CoreLean.RelativeAverage.relAvg_differentiableAt
#assert_standard_axioms CoreLean.RelativeAverage.trans_local CoreLean.RelativeAverage.siteFactor_local CoreLean.RelativeAverage.avgM_local CoreLean.RelativeAverage.relAvg_local CoreLean.RelativeAverage.moveC_gauge CoreLean.RelativeAverage.mean_conj CoreLean.RelativeAverage.trans_gauge CoreLean.RelativeAverage.siteFactor_gauge
#assert_standard_axioms CoreLean.RelativeAverage.relAvg_gauge CoreLean.RelativeAverage.blockAvg_gauge CoreLean.RelativeAverage.linear_part CoreLean.RelativeAverage.Crem_hasFDerivAt CoreLean.RelativeAverage.relLog_differentiableAt CoreLean.RelativeAverage.eventually_goodAt CoreLean.RelativeAverage.Qlin_gauge CoreLean.RelativeAverage.hasFDerivAt_LogM_one
#assert_standard_axioms CoreLean.RelativeAverage.two_linear_parts CoreLean.RelativeAverage.hasDerivAt_Bt CoreLean.RelativeAverage.eventually_moveC_Bt CoreLean.RelativeAverage.Qpl_D CoreLean.RelativeAverage.Lam_D CoreLean.RelativeAverage.Qlin_D CoreLean.RelativeAverage.hol_map CoreLean.RelativeAverage.relAvg_transfer
#assert_standard_axioms CoreLean.RelativeAverage.relAvg_reference CoreLean.RelativeAverage.exists_polydisc CoreLean.RelativeAverage.relLog_pair_differentiableAt CoreLean.RelativeAverage.bounds_UX CoreLean.RelativeAverage.linear_bound_UX CoreLean.RelativeAverage.remainder_bound_UX CoreLean.RelativeAverage.remainder_deriv_bound_UX CoreLean.RelativeAverage.uniform_vi
#assert_standard_axioms CoreLean.RelativeAverage.Qlin_lip_UX CoreLean.RelativeAverage.site_bound_UX CoreLean.RelativeAverage.exists_site_bound CoreLean.RelativeAverage.hasFDerivAt_hol_one CoreLean.RelativeAverage.hasFDerivAt_meanV_zero CoreLean.RelativeAverage.hasFDerivAt_trans_one CoreLean.RelativeAverage.hasFDerivAt_siteFactor_one CoreLean.RelativeAverage.hasFDerivAt_avgM_one
#assert_standard_axioms CoreLean.RelativeAverage.Qlin_oneC CoreLean.RelativeAverage.Q0L_oneC CoreLean.RelativeAverage.Q_sub_Q0_UX CoreLean.Lattices.lat_subset CoreLean.Lattices.cells_cover CoreLean.Lattices.cells_inter CoreLean.Lattices.not_mem_boundary CoreLean.Lattices.block_eq
#assert_standard_axioms CoreLean.Lattices.cell_eq_biUnion CoreLean.Lattices.block_ncard CoreLean.Lattices.blocks_partition CoreLean.Lattices.T_subset CoreLean.Lattices.Δ_cover CoreLean.Lattices.Δ_inter CoreLean.Lattices.not_mem_boundary_T CoreLean.Lattices.Bn_eq
#assert_standard_axioms CoreLean.Lattices.Bn_ncard CoreLean.Lattices.Bn_partition CoreLean.Lattices.Δ_eq_iUnion CoreLean.Lattices.grid_sp CoreLean.Lattices.grid_cover CoreLean.Lattices.grid_inter CoreLean.Lattices.grid_refine CoreLean.Lattices.norm_emb_sub
#assert_standard_axioms CoreLean.Lattices.emb_injective CoreLean.Lattices.range_emb CoreLean.Lattices.inLat_iff CoreLean.Lattices.emb_mem_Δ_cen CoreLean.Transports.holderTerms_finite CoreLean.Transports.holderNorm_nonneg CoreLean.Transports.le_holderNorm CoreLean.Transports.holderNorm_le_iff
#assert_standard_axioms CoreLean.Transports.norm_sub_le_holderNorm CoreLean.Transports.holderU_iff CoreLean.Transports.holderNorm_scalar CoreLean.Contracted.H1E_union_le CoreLean.Contracted.exists_family_le CoreLean.Contracted.Grid.d_eq_dMeas CoreLean.Contracted.param_ordConnected CoreLean.Contracted.norm_mk_short
#assert_standard_axioms CoreLean.Contracted.size_eq_dMeas CoreLean.speed_of_lift CoreLean.ulen_lift CoreLean.wlen_rescale CoreLean.exists_lift CoreLean.udist_eq_wdist CoreLean.udist_metric CoreLean.udist_ge_layers
#assert_standard_axioms CoreLean.Lattices.SeqDom.Ω_eq_cells CoreLean.Lattices.SeqDom.layers_cover CoreLean.Lattices.SeqDom.layer_fine CoreLean.Lattices.SeqDom.blocks_partition_fine CoreLean.Lattices.SeqDom.Om_eq CoreLean.Lattices.SeqDom.toContSeq_Gam CoreLean.Lattices.SeqDom.summation_core CoreLean.Lattices.SeqDom.mem_BF
#assert_standard_axioms CoreLean.Lattices.lat_finite CoreLean.Lattices.SeqDom.layer_bond_ends CoreLean.RelativeAverage.cond_of_ref CoreLean.RelativeAverage.uniform_polydisc CoreLean.RelativeAverage.holG_local CoreLean.RelativeAverage.reduce_box CoreLean.RelativeAverage.relAvg_reduce CoreLean.RelativeAverage.relLog_reduce
#assert_standard_axioms CoreLean.RelativeAverage.Qlin_reduce CoreLean.RelativeAverage.Crem_reduce CoreLean.RelativeAverage.relative_average_vi CoreLean.RelativeAverage.uniform_vi_deriv CoreLean.RelativeAverage.Crem_deriv_reduce CoreLean.RelativeAverage.sExp_gauge CoreLean.RelativeAverage.uniform_site CoreLean.RelativeAverage.reduce_small
#assert_standard_axioms CoreLean.RelativeAverage.relative_average_site CoreLean.RelativeAverage.Q0L_local CoreLean.RelativeAverage.Q0L_gauge CoreLean.RelativeAverage.Q0L_agree CoreLean.RelativeAverage.uniform_v CoreLean.RelativeAverage.relative_average_v CoreLean.RelativeAverage.LogM_lip CoreLean.RelativeAverage.reduce_box_supp
#assert_standard_axioms CoreLean.RelativeAverage.uniform_vii CoreLean.RelativeAverage.X_lip CoreLean.RelativeAverage.relative_average_vii CoreLean.RelativeAverage.relLog_box CoreLean.RelativeAverage.Qlin_box CoreLean.RelativeAverage.Q0L_box CoreLean.RelativeAverage.relative_average_box CoreLean.RelativeAverage.Qlin_restrict
#assert_standard_axioms CoreLean.RelativeAverage.relative_average_vii_box CoreLean.RelativeAverage.blockAvg_lip_UX CoreLean.RelativeAverage.blockAvg_reference CoreLean.RelativeAverage.uniform_blockAvg_lip CoreLean.RelativeAverage.blockAvg_reduce CoreLean.RelativeAverage.relative_average_vii_Q' CoreLean.RelativeAverage.log_mem_lie CoreLean.RelativeAverage.G_radius
#assert_standard_axioms CoreLean.RelativeAverage.G_radius_all CoreLean.RelativeAverage.eventually_condG CoreLean.RelativeAverage.condG_of_ref CoreLean.RelativeAverage.uniform_condG CoreLean.RelativeAverage.relAvg_mem_UX CoreLean.RelativeAverage.relative_average_G CoreLean.RelativeAverage.uniform_relAvg_near CoreLean.RelativeAverage.relLog_mem_lie_UX
#assert_standard_axioms CoreLean.RelativeAverage.lieC_parts CoreLean.RelativeAverage.relLog_mem_lieC_UX CoreLean.RelativeAverage.Ad_mem_lieC_of_mem CoreLean.RelativeAverage.relative_average_lieC CoreLean.RelativeAverage.avgM_moveC CoreLean.RelativeAverage.avgM_step CoreLean.RelativeAverage.gauge_form CoreLean.RelativeAverage.Q0L_unitary_bound
#assert_standard_axioms CoreLean.RelativeAverage.step_bound CoreLean.RelativeAverage.forms_bound CoreLean.RelativeAverage.geom_partial CoreLean.RelativeAverage.growth CoreLean.RelativeAverage.order_forms CoreLean.RelativeAverage.linear_bound CoreLean.RelativeAverage.linear_forms_bound CoreLean.RelativeAverage.prod_le_exp
#assert_standard_axioms CoreLean.RelativeAverage.order_ii CoreLean.RelativeAverage.rg_mono CoreLean.RelativeAverage.expU_mul_psi CoreLean.RelativeAverage.gauge_chain CoreLean.RelativeAverage.rg_end CoreLean.RelativeAverage.sExp_local_V CoreLean.RelativeAverage.norm_restrictF_le_of CoreLean.RelativeAverage.boxBond_of_end
#assert_standard_axioms CoreLean.RelativeAverage.site_level CoreLean.RelativeAverage.gauge_geom CoreLean.RelativeAverage.order_gauge CoreLean.RelativeAverage.blockAvg_reduce_end CoreLean.RelativeAverage.norm_blockAvg_zero_le CoreLean.RelativeAverage.blockAvg_step CoreLean.RelativeAverage.box_pt CoreLean.RelativeAverage.bmp_of_end
#assert_standard_axioms CoreLean.RelativeAverage.rg_end_img CoreLean.RelativeAverage.blockAvg_levels CoreLean.RelativeAverage.order_ii_Q' CoreLean.RelativeAverage.order_vi_alg CoreLean.RelativeAverage.order_vi CoreLean.RelativeAverage.order_iv CoreLean.RelativeAverage.relAvg_near CoreLean.RelativeAverage.order_H
#assert_standard_axioms CoreLean.RelativeAverage.Hw_add CoreLean.AxialRegular.img_img CoreLean.RelativeAverage.rg_sub CoreLean.RelativeAverage.plaq_levels CoreLean.RelativeAverage.avgB_local CoreLean.RelativeAverage.avgM_eq_avgB CoreLean.RelativeAverage.box_plaq CoreLean.RelativeAverage.levels_plaq
#assert_standard_axioms CoreLean.RelativeAverage.three_exp CoreLean.RelativeAverage.real_background CoreLean.RelativeAverage.background_levels CoreLean.RelativeAverage.sq_inv_pow_le CoreLean.RelativeAverage.order_levels CoreLean.RelativeAverage.relLog_fun_local CoreLean.RelativeAverage.rem_step CoreLean.RelativeAverage.order_iii
#assert_standard_axioms CoreLean.RelativeAverage.goodAt_local CoreLean.RelativeAverage.norm_Ad_sub_one CoreLean.RelativeAverage.goodAt_gauge CoreLean.RelativeAverage.hol_lpath_gauge CoreLean.RelativeAverage.loopsGood_gauge CoreLean.RelativeAverage.loopsGood_local CoreLean.RelativeAverage.gauge_dir_core CoreLean.RelativeAverage.order_v_gauge
#assert_standard_axioms CoreLean.RelativeAverage.order_data CoreLean.RelativeAverage.small_e CoreLean.RelativeAverage.relative_average_order_ii CoreLean.RelativeAverage.small_e3 CoreLean.RelativeAverage.relative_average_order_iii CoreLean.RelativeAverage.relative_average_order_v CoreLean.RelativeAverage.core_good CoreLean.RelativeAverage.cov_core
#assert_standard_axioms CoreLean.RelativeAverage.order_v_cov CoreLean.RelativeAverage.order_v_cov_Q' CoreLean.RelativeAverage.trans_mem_G CoreLean.RelativeAverage.relLog_cov_core CoreLean.RelativeAverage.order_v_cov_forms CoreLean.RelativeAverage.boxPts CoreLean.RelativeAverage.mem_boxPts CoreLean.RelativeAverage.le_ell1
#assert_standard_axioms CoreLean.RelativeAverage.box_site' CoreLean.RelativeAverage.offset_eq CoreLean.RelativeAverage.card_Pbox_le CoreLean.RelativeAverage.sum_box_le CoreLean.RelativeAverage.line_inBox CoreLean.RelativeAverage.line_RB CoreLean.RelativeAverage.sum_lines_le CoreLean.RelativeAverage.norm_Q0L_lines
#assert_standard_axioms CoreLean.RelativeAverage.line_site CoreLean.RelativeAverage.restrict_le_sum_box CoreLean.RelativeAverage.pert_bound CoreLean.RelativeAverage.kernel_step CoreLean.RelativeAverage.average_kernels_i CoreLean.RelativeAverage.ell1_single CoreLean.RelativeAverage.average_kernels_i_single CoreLean.RelativeAverage.ell1_mono
#assert_standard_axioms CoreLean.RelativeAverage.ell1_add CoreLean.RelativeAverage.ell1_smul CoreLean.RelativeAverage.ell1_nonneg CoreLean.RelativeAverage.ell1_restrict_le CoreLean.RelativeAverage.kernel_step1 CoreLean.RelativeAverage.remainder_kernel CoreLean.RelativeAverage.remainder_kernel_single CoreLean.RelativeAverage.order_iii_deriv
#assert_standard_axioms CoreLean.RelativeAverage.relLog_core_differentiableAt CoreLean.RelativeAverage.forms_hasDerivAt CoreLean.RelativeAverage.forms_differentiableAt CoreLean.RelativeAverage.Xax CoreLean.RelativeAverage.relLog_core_pair_differentiableAt CoreLean.RelativeAverage.sExp_pair_differentiableAt_end CoreLean.RelativeAverage.sExp_core_differentiableAt CoreLean.RelativeAverage.sExp_end_local
#assert_standard_axioms CoreLean.RelativeAverage.gauge_differentiableAt CoreLean.RelativeAverage.average_differentiableAt CoreLean.RelativeAverage.forms_differentiableAt_pair CoreLean.RelativeAverage.logRatio_differentiableAt CoreLean.RelativeAverage.order_v_lip CoreLean.RelativeAverage.blockAvg_step_lip CoreLean.RelativeAverage.order_v_lip_Q' CoreLean.RelativeAverage.lip_half_ball
#assert_standard_axioms CoreLean.RelativeAverage.relative_average_box_uniform CoreLean.RelativeAverage.relative_average_vii_box_uniform CoreLean.RelativeAverage.relative_average_site_uniform CoreLean.RelativeAverage.relative_average_vii_Q'_uniform CoreLean.RelativeAverage.relAvg_near_uniform CoreLean.RelativeAverage.ptB CoreLean.RelativeAverage.WB CoreLean.RelativeAverage.rg_site
#assert_standard_axioms CoreLean.RelativeAverage.block_composite CoreLean.RelativeAverage.blockAvg_single_pt CoreLean.RelativeAverage.trans_near_iso CoreLean.RelativeAverage.block_transports_bound CoreLean.RelativeAverage.hs_Ad_of_op CoreLean.RelativeAverage.relative_average_order_iv_vi CoreLean.RelativeAverage.block_average_bound CoreLean.RelativeAverage.Hw_succ_self
#assert_standard_axioms CoreLean.RelativeAverage.subR_mono CoreLean.RelativeAverage.forms_local CoreLean.RelativeAverage.average_differentiableAt' CoreLean.RelativeAverage.background_lip CoreLean.RelativeAverage.holomorphic_estimates CoreLean.RealPoints.norm_pi_le_of CoreLean.RealPoints.real_points_near CoreLean.RealPoints.real_points_i
#assert_standard_axioms CoreLean.RealPoints.real_points_ii CoreLean.Logarithm.logarithm CoreLean.BlockHolonomies.moveC_val CoreLean.BlockHolonomies.mul_prodExp CoreLean.BlockHolonomies.moved_path CoreLean.BlockHolonomies.Ylist_bound CoreLean.BlockHolonomies.Ylist_length CoreLean.BlockHolonomies.prodExp_val
#assert_standard_axioms CoreLean.BlockHolonomies.block_holonomies_iii CoreLean.BlockHolonomies.hol_rotate CoreLean.BlockHolonomies.hs_plaqBdry CoreLean.BlockHolonomies.block_holonomies_i CoreLean.RelativeAverage.quotG_eq_hol CoreLean.RelativeAverage.trans_moveC_mem_Gc CoreLean.RelativeAverage.quotG_small CoreLean.RelativeAverage.block_transports_mem_Gc
#assert_standard_axioms CoreLean.RelativeAverage.levels_local CoreLean.RelativeAverage.remainder_lip CoreLean.ParamDeriv.deriv_param_differentiableOn CoreLean.RelativeAverage.Q_C_background_holo CoreLean.RelativeAverage.Q'_background_holo CoreLean.RelativeAverage.remainder_lip_deriv CoreLean.RelativeAverage.fluct_holo CoreLean.RelativeAverage.forms_zero
#assert_standard_axioms CoreLean.RelativeAverage.forms_pair_at CoreLean.RelativeAverage.order_v_lip_C CoreLean.RelativeAverage.fluct_lieC CoreLean.RelativeAverage.block_transports_mem_Gc_region CoreLean.RelativeAverage.block_transports_mem_Gc_data CoreLean.ParamDeriv.fderiv_apply_differentiableOn CoreLean.ParamDeriv.second_deriv_bound CoreLean.RelativeAverage.quadratic_kernel
#assert_standard_axioms CoreLean.RelativeAverage.Crem_second_bound CoreLean.ParamDeriv.half_ball_lip CoreLean.ParamDeriv.fderiv_lip CoreLean.ParamDeriv.second_chain CoreLean.RelativeAverage.relLog_second CoreLean.RelativeAverage.forms_second_deriv CoreLean.RelativeAverage.Crem_D2 CoreLean.RelativeAverage.average_kernels_ii
#assert_standard_axioms CoreLean.BlockHolonomies.reduces_of_redTo CoreLean.BlockHolonomies.redTo_trans CoreLean.BlockHolonomies.redTo_context CoreLean.BlockHolonomies.redTo_cancel_rv CoreLean.BlockHolonomies.square_bdry CoreLean.BlockHolonomies.ladder_moves CoreLean.BlockHolonomies.redTo_rv CoreLean.BlockHolonomies.rectangle_moves
#assert_standard_axioms CoreLean.BlockHolonomies.stair_swap_moves CoreLean.BlockHolonomies.stair_move_front CoreLean.BlockHolonomies.stair_perm CoreLean.BlockHolonomies.block_holonomies_ii_paths CoreLean.BlockHolonomies.strip_moves CoreLean.BlockHolonomies.block_holonomies_ii_loops CoreLean.BlockHolonomies.loop_close CoreLean.RelativeAverage.levels_real_G
#assert_standard_axioms CoreLean.RelativeAverage.block_transports_mem_Gc_from_data CoreLean.RelativeAverage.fluct_lieC_from_data CoreLean.Axial.rep_differentiableAt CoreLean.Axial.rep_local CoreLean.Axial.axial_representative_holo CoreLean.Axial.admissible_holo CoreLean.RelativeAverage.fiber_count CoreLean.RelativeAverage.P4_perm
#assert_standard_axioms CoreLean.RelativeAverage.perm_P4 CoreLean.RelativeAverage.stair_filter CoreLean.RelativeAverage.sum_full_eq CoreLean.RelativeAverage.isMeanOf_full_iff_G CoreLean.RelativeAverage.axial_gauge_full_iff_G CoreLean.RelativeAverage.axial_regular_GG CoreLean.RelativeAverage.moved_iii_G CoreLean.ExpProducts.exp_products
#assert_standard_axioms CoreLean.current_plaquettes CoreLean.AxialBox.axial_box CoreLean.MomentumSymbols.abs_sin_nat_mul_le CoreLean.MomentumSymbols.chord_bounds CoreLean.MomentumSymbols.delta_lower CoreLean.MomentumSymbols.delta0_bounds CoreLean.MomentumSymbols.v_bound CoreLean.MomentumSymbols.uf_bound
#assert_standard_axioms CoreLean.MomentumSymbols.u_bound CoreLean.RelativeAverage.Qprime_trivial CoreLean.RelativeAverage.ptB_add CoreLean.RelativeAverage.sum_range_mul_add CoreLean.RelativeAverage.Q_trivial_levels CoreLean.MomentumSymbols.uf_abs_le_one CoreLean.MomentumSymbols.uf_lower CoreLean.MomentumSymbols.vs_norm_le_one
#assert_standard_axioms CoreLean.MomentumSymbols.vs_lower CoreLean.MomentumSymbols.Del_le CoreLean.MomentumSymbols.Del_ge CoreLean.MomentumSymbols.Del0_bounds CoreLean.MomentumSymbols.hasSum_inv_one_add_abs_sq CoreLean.MomentumSymbols.sum_box_le CoreLean.MomentumSymbols.shift_range CoreLean.MomentumSymbols.phi_bounds
#assert_standard_axioms CoreLean.VanishingMoments.summable_mom CoreLean.VanishingMoments.tail_upper CoreLean.VanishingMoments.tail_lower CoreLean.VanishingMoments.decay_Sop CoreLean.VanishingMoments.mom_Sop CoreLean.VanishingMoments.dk_Gop CoreLean.VanishingMoments.decay_Gop CoreLean.VanishingMoments.bern_diff
#assert_standard_axioms CoreLean.VanishingMoments.vanmom_Gop CoreLean.VanishingMoments.Pop_four CoreLean.VanishingMoments.one_difference CoreLean.VanishingMoments.iterate_difference CoreLean.VanishingMoments.dkL_comm CoreLean.VanishingMoments.dkL_dpow CoreLean.VanishingMoments.Dl_eq_dpow CoreLean.VanishingMoments.vanishing_moments
#assert_standard_axioms CoreLean.MomentumSymbols.dirichlet_mean CoreLean.MomentumSymbols.path_mean CoreLean.MomentumSymbols.vs_mul_diff CoreLean.MomentumSymbols.vs_mul_diff_shift CoreLean.MomentumSymbols.sigma_abstract CoreLean.MomentumSymbols.sigma_bounds CoreLean.MomentumMinimal.lagrange_w CoreLean.MomentumMinimal.lagrange
#assert_standard_axioms CoreLean.MomentumMinimal.cs CoreLean.MomentumMinimal.key CoreLean.MomentumMinimal.VF_eq CoreLean.MomentumMinimal.fibre_min CoreLean.MomentumSymbols.shift_ne_zero CoreLean.MomentumSymbols.fibre_minimum CoreLean.MomentumSymbols.fibre_comparison CoreLean.TorusFourier.orth
#assert_standard_axioms CoreLean.TorusFourier.hat_inv CoreLean.TorusFourier.inv_hat CoreLean.TorusFourier.parseval CoreLean.TorusFourier.hat_shift CoreLean.MomentumTorus.ch_emb CoreLean.MomentumTorus.Phi_bij CoreLean.MomentumTorus.dS_Phi CoreLean.MomentumTorus.Us_Phi
#assert_standard_axioms CoreLean.MomentumTorus.Vs_Phi CoreLean.MomentumTorus.hat_Qop CoreLean.MomentumTorus.energy0_fibre CoreLean.MomentumTorus.minimal_lower CoreLean.MomentumTorus.minimal_form CoreLean.MomentumTorus.minimal_comparison CoreLean.MomentumTorus.hat_Qpop CoreLean.MomentumTorus.average_symbols
#assert_standard_axioms CoreLean.MomentumTorus.Q_diff CoreLean.HeatExponential.tau_comm CoreLean.HeatExponential.Tm_comm CoreLean.HeatExponential.Tpow_apply CoreLean.HeatExponential.series_conv CoreLean.HeatExponential.exp_X_apply CoreLean.HeatExponential.neg_smul_Lap CoreLean.HeatExponential.tsum_split_first
#assert_standard_axioms CoreLean.HeatExponential.conv4 CoreLean.HeatExponential.Pexp_eq_heatOp CoreLean.TreeGraph.rho_loop CoreLean.TreeGraph.conn_insert_iff CoreLean.TreeGraph.rho_dc CoreLean.TreeGraph.tau_dc CoreLean.TreeGraph.tree_graph CoreLean.TreeGraph.ursell_eq_rho
#assert_standard_axioms CoreLean.TreeGraph.ursell_bound CoreLean.Cluster.Xi_rec CoreLean.Cluster.Xi_empty CoreLean.Cluster.compatPart_eq CoreLean.Cluster.dobrushin CoreLean.TreeGraph.graph_decomp CoreLean.TreeGraph.comp_union CoreLean.TreeGraph.sum_conn_map
#assert_standard_axioms CoreLean.TreeGraph.sum_all_map CoreLean.TreeGraph.ursS_equiv CoreLean.TreeGraph.zetaS_equiv CoreLean.TreeGraph.urs_restrict CoreLean.TreeGraph.zeta_restrict CoreLean.TreeGraph.card_sets_with CoreLean.TreeGraph.En_rec CoreLean.TreeGraph.zetaS_eq_ite
#assert_standard_axioms CoreLean.TreeGraph.card_orderings CoreLean.TreeGraph.En_eq_sets CoreLean.TreeGraph.Xi_eq_sequences CoreLean.Newton.geo_mul CoreLean.Newton.coeff_S CoreLean.Newton.X_deriv_G CoreLean.Newton.eq_S_of_deriv CoreLean.Newton.factor_of_eval_zero
#assert_standard_axioms CoreLean.Newton.coe_factor CoreLean.Newton.log_series CoreLean.TreeGraph.sign_ursS CoreLean.TreeGraph.En_large CoreLean.TreeGraph.Pw_rec CoreLean.TreeGraph.hasSum_bR CoreLean.TreeGraph.Xi_sdiff_le CoreLean.TreeGraph.cluster_sum
#assert_standard_axioms CoreLean.TreeGraph.cluster_bound CoreLean.Newton.log_series_complex CoreLean.TreeGraph.PH_rec CoreLean.TreeGraph.clog_unique CoreLean.TreeGraph.polymer_log CoreLean.TreeGraph.log_eq_sum_EX CoreLean.TreeGraph.polymer_log_holomorphic CoreLean.PolymerGrid.criterion
#assert_standard_axioms CoreLean.PolymerGrid.cluster_union CoreLean.PolymerGrid.polymer_logarithm CoreLean.PolymerGrid.polymer_logarithm_holomorphic CoreLean.PolymerGrid.kp_weighted CoreLean.PolymerGrid.fluctuation_kp_i CoreLean.PolymerGrid.fluctuation_kp_ii CoreLean.PolymerGrid.fluctuation_kp_iii CoreLean.PolymerGrid.fluctuation_kp_iv
#assert_standard_axioms CoreLean.ComplexGauss.normal_form CoreLean.ComplexGauss.det_ne_zero CoreLean.ComplexGauss.complex_gaussian CoreLean.ComplexGauss.root_sq CoreLean.ComplexGauss.root_real CoreLean.ComplexGauss.differentiableOn_J CoreLean.ComplexGauss.root_holo CoreLean.ComplexGauss.root_unique
#assert_standard_axioms CoreLean.ComplexGauss.complex_gaussian_bound CoreLean.ComplexGauss.complex_gaussian_holomorphic CoreLean.ComplexGauss.gaussM_eq CoreLean.ComplexGauss.stdGaussian_map_eq CoreLean.ComplexGauss.density_conditioning CoreLean.ComplexGauss.gaussian_conditioning CoreLean.Axial.strip CoreLean.Axial.axial_poincare
#assert_standard_axioms CoreLean.PolymerGrid.incl_excl CoreLean.PolymerGrid.logTerm_sub CoreLean.PolymerGrid.marked_ratio CoreLean.PolymerGrid.marked_expansion CoreLean.PolymerGrid.log_stability CoreLean.PolymerGrid.threshold_differences_ii CoreLean.SmallPlaquettes.gauge_move CoreLean.SmallPlaquettes.Dcov_gauge
#assert_standard_axioms CoreLean.SmallPlaquettes.small_plaquette CoreLean.SmallPlaquettes.small_Ad CoreLean.Lattices.SeqDom.layer_bonds_i CoreLean.Lattices.SeqDom.layer_bonds_i_two CoreLean.Lattices.SeqDom.layer_bonds_i_four CoreLean.Lattices.SeqDom.wide_domain_i CoreLean.Lattices.SeqDom.wide_domain_dist CoreLean.Lattices.SeqDom.wide_domain_ii
#assert_standard_axioms CoreLean.Summation.ContSeq.cube_distance_i CoreLean.Bumps.SB_eq CoreLean.Bumps.sum_s_g CoreLean.Bumps.sum_ns_g CoreLean.Bumps.g_le CoreLean.Bumps.g_diff CoreLean.BumpField.bump_support CoreLean.BumpField.bump_le
#assert_standard_axioms CoreLean.BumpField.bump_diff CoreLean.BumpField.bump_average CoreLean.BumpField.bump_average_real CoreLean.BumpField.bump_zero CoreLean.BumpField.Kc_le CoreLean.Lattices.SeqDom.layer_bonds_ii CoreLean.Lattices.SeqDom.layer_bonds_ii_scale CoreLean.Lattices.SeqDom.layer_bonds_ii_norm
#assert_standard_axioms CoreLean.Lattices.SeqDom.layer_bonds_iii_index CoreLean.Lattices.SeqDom.layer_bonds_iii CoreLean.Summation.ContSeq.cube_distance_i_cube CoreLean.Summation.ContSeq.cube_distance_i_block CoreLean.Summation.ContSeq.cube_distance_ii CoreLean.Summation.ContSeq.layers_near CoreLean.Threshold.cutoff_difference CoreLean.Threshold.one_add_le_prod
#assert_standard_axioms CoreLean.Threshold.abs_prod_sub_prod_le CoreLean.Critical.range_eq_top_of_test CoreLean.Critical.critical_curve CoreLean.Critical.critical_of_curves CoreLean.Critical.curves_of_critical CoreLean.FarTerms.far_term CoreLean.ProblemCov.Setting.bijOn CoreLean.ProblemCov.Setting.minimal_smul
#assert_standard_axioms CoreLean.ProblemCov.Setting.critical_smul CoreLean.ProblemCov.Setting.orbits CoreLean.Support.Setting.restrict_bijOn CoreLean.Support.Setting.action_diff CoreLean.Support.Setting.minimal_iff CoreLean.WalkProduct.projection_P CoreLean.WalkProduct.projection_DPD CoreLean.WalkProduct.landau_walks_i
#assert_standard_axioms CoreLean.WalkProduct.landau_walks_ii_product CoreLean.WalkProduct.landau_walks_iii CoreLean.WalkProduct.block_walks_i CoreLean.WalkProduct.divergence_identity CoreLean.WalkProduct.divergence_GV CoreLean.WalkProduct.divergence_GPU CoreLean.local_inverse_i CoreLean.local_inverse_ii
#assert_standard_axioms CoreLean.OddFactors.odd_bound CoreLean.OddFactors.odd_factors CoreLean.Composition.kinds_weighted CoreLean.Jet.coeff_le CoreLean.Jet.jet_tail CoreLean.Jet.jet_remainder CoreLean.Jet.lagrange_three CoreLean.Jet.jet_cancellation
#assert_standard_axioms CoreLean.VanishingMoments.move_left CoreLean.VanishingMoments.move_right CoreLean.VanishingMoments.move_four CoreLean.VanishingMoments.bilinear_bound CoreLean.Polarisation.second_moments CoreLean.CauchyBanach.norm_fderiv_le CoreLean.CauchyBanach.norm_sub_le_of_ball CoreLean.CauchyBanach.near_data_first
#assert_standard_axioms CoreLean.CauchyBanach.near_data_second CoreLean.CriticalCurrent.current_transposed CoreLean.CriticalCurrent.test_inverse CoreLean.CriticalCurrent.mu_bound CoreLean.TestField.averages_of_test_field CoreLean.TestField.test_field_ii CoreLean.BlockForm.block_form_lower CoreLean.BlockForm.energy_constant
#assert_standard_axioms CoreLean.PairOperators.schwarz_difference CoreLean.PairOperators.weighted_from_entries CoreLean.AverageWeighted.entry_from_weighted CoreLean.Polarisation.ward_quad CoreLean.Polarisation.ward_cubic CoreLean.Polarisation.polarisation_moments CoreLean.Cascade.mono_xlog CoreLean.LayerGain.exp_gain
#assert_standard_axioms CoreLean.LayerGain.layer_gain CoreLean.Polarisation.m1_sym CoreLean.Polarisation.m2_sym CoreLean.Polarisation.polarisation_iv CoreLean.Restriction.box_sides CoreLean.Restriction.restriction_gauge CoreLean.BoundaryCov.boundary_covariance CoreLean.Totals.double_sum_le
#assert_standard_axioms CoreLean.Totals.totals_E CoreLean.DetResolvent.log_ratio_integral CoreLean.DetResolvent.det_resolvent CoreLean.DetResolvent.det_resolvent_matrix CoreLean.DetResolvent.characteristic_interpolation CoreLean.SliceConvexity.fderiv_le_closedBall CoreLean.SliceConvexity.eq_zero_of_fixed CoreLean.SliceConvexity.kernel_of_semidef
#assert_standard_axioms CoreLean.SliceConvexity.posDef_of_path CoreLean.SliceConvexity.strict_min CoreLean.CubeDivision.partial_eq CoreLean.CubeDivision.cube_division CoreLean.CubeDivision.left_side CoreLean.LinkProduct.scale_compare CoreLean.LinkProduct.two_factor_constant CoreLean.LinkProduct.several_factors
#assert_standard_axioms CoreLean.NearRemainder.iteratedDerivWithin_eq CoreLean.NearRemainder.near_taylor CoreLean.NearRemainder.ratio_form CoreLean.UnitFormTrivial.circulation_step CoreLean.UnitFormTrivial.energy_step CoreLean.UnitFormTrivial.uniform_lower_bound CoreLean.UnitFormTrivial.conclusion CoreLean.BlockFormDirichlet.proj_idem
#assert_standard_axioms CoreLean.BlockFormDirichlet.proj_symm CoreLean.BlockFormDirichlet.proj_bounds CoreLean.BlockFormDirichlet.block_form_dirichlet CoreLean.GaugedCovariance.move_gauge CoreLean.GaugedCovariance.gauge_gauge CoreLean.GaugedCovariance.chain_covariance CoreLean.GaugedCovariance.gauged_covariance CoreLean.ActivitySymmetry.activity_sign
#assert_standard_axioms CoreLean.ActivitySymmetry.prod_sign CoreLean.ActivitySymmetry.deriv_sign CoreLean.ActivitySymmetry.sum_sign CoreLean.ActivitySymmetry.cutoff_bound CoreLean.InteriorSchauder.schauder_step CoreLean.InteriorSchauder.modulus_near CoreLean.InteriorSchauder.modulus_far CoreLean.InteriorSchauder.schauder_vector_component
#assert_standard_axioms CoreLean.GlobalHolder.cut_inside CoreLean.GlobalHolder.cut_outside_left CoreLean.GlobalHolder.cut_outside_right CoreLean.GlobalHolder.cut_norm CoreLean.GlobalHolder.global_holder_sum CoreLean.InteriorSchauder.finer_inputs CoreLean.InteriorSchauder.near_pairs CoreLean.InteriorSchauder.far_pairs
#assert_standard_axioms CoreLean.InteriorSchauder.scale_one CoreLean.FixedPointBall.fixed_point_ball CoreLean.FixedPointBall.fixed_point_bound CoreLean.FixedPointBall.fixed_point_agree CoreLean.FixedPointBall.fixed_point_ker CoreLean.FixedPointBall.derivative_bound CoreLean.LandauNeumann.summable_series CoreLean.LandauNeumann.series_right_inverse
#assert_standard_axioms CoreLean.LandauNeumann.series_left_inverse CoreLean.LandauNeumann.series_bound CoreLean.FunctionField.schur_count CoreLean.FunctionField.constant_one CoreLean.FunctionField.constant_zero CoreLean.FunctionField.transport_bound CoreLean.InteriorSchauder.divergence_identity CoreLean.LandauConstraint.data_injective
#assert_standard_axioms CoreLean.LandauConstraint.constant_rep CoreLean.InteriorAverages.downward CoreLean.InteriorAverages.geom_alpha CoreLean.InteriorAverages.alpha_prime CoreLean.ComplexCurrent.complex_test_inverse CoreLean.ComplexCurrent.constant_two CoreLean.UnitAverageBond.maps_ball CoreLean.UnitAverageBond.lipschitz_ball
#assert_standard_axioms CoreLean.UnitAverageBond.unit_fixed_point CoreLean.UnitAverageBond.unit_fixed_bound CoreLean.UnitLinearising.decoupled_unique CoreLean.UnitLinearising.linearising_identity CoreLean.UnitLinearising.linearising_injective CoreLean.UnitLinearising.linearising_surjective CoreLean.UnitLinearising.surjective_bounds CoreLean.SpaceStability.complex_part
#assert_standard_axioms CoreLean.SpaceStability.moved_field CoreLean.SpaceStability.moved_difference CoreLean.SpaceStability.difference_of_differences CoreLean.SpaceStability.efun_bound CoreLean.SpaceStability.efun_lipschitz CoreLean.SpaceStability.E_bound CoreLean.SpaceStability.current_remainder_bound CoreLean.SpaceStability.second_entry_size
#assert_standard_axioms CoreLean.MovedPlaquette.pair_disc_plaquette CoreLean.WalkProduct.one_cube_decay CoreLean.RealPreimage.D_conj CoreLean.RealPreimage.T_conj CoreLean.RealPreimage.real_preimage CoreLean.RealPreimage.gauge_condition CoreLean.CollarGeometry.spacing_ratio CoreLean.CollarGeometry.exponent_split
#assert_standard_axioms CoreLean.FactorField.radius_compare CoreLean.FactorField.tail_term CoreLean.FactorField.summable_hat CoreLean.FactorField.tail_sum CoreLean.MoveSources.decay_layers CoreLean.MoveSources.profile_factor CoreLean.MoveSources.source_profile CoreLean.MoveSources.profile_mono
#assert_standard_axioms CoreLean.TwoMoves.entry_size CoreLean.FluctuationCoordinates.coordinates_C CoreLean.FluctuationCoordinates.coordinates_B' CoreLean.UnitRemainder.deriv_bound CoreLean.UnitRemainder.deriv_small CoreLean.UnitRemainder.remainder_lipschitz CoreLean.UnitRemainder.remainder_square CoreLean.UnitRemainder.remainder_lipschitz_eight CoreLean.UnitRemainder.remainder_square_two CoreLean.UnitAverageBond.unit_fixed_point_of_differentiableOn
#assert_standard_axioms CoreLean.UnitAverageQ.inverse_bound CoreLean.UnitAverageQ.q_inverse_bound CoreLean.UnitAverageQ.E_small CoreLean.UnitLocalField.psi_norm_le CoreLean.UnitLocalField.average_exponent CoreLean.UnitLocalField.objects_condition CoreLean.SecondOperators.inverse_holomorphic CoreLean.SecondOperators.H0_holomorphic
#assert_standard_axioms CoreLean.PotentialOrders.Order.add CoreLean.PotentialOrders.Order.clm CoreLean.PotentialOrders.Order.bilin CoreLean.PotentialOrders.Order.comp CoreLean.PotentialOrders.Order.of_succ CoreLean.PotentialOrders.D3_order CoreLean.PotentialOrders.V_order CoreLean.PotentialOrders.deriv_order
#assert_standard_axioms CoreLean.StepKP.kappa_vac_le CoreLean.StepKP.kp_bound CoreLean.ActivitySumArith.prod_sub_one_le CoreLean.ActivitySumArith.factor_exp CoreLean.ActivitySumArith.rates CoreLean.ActivitySumArith.domain_rate CoreLean.ActivitySumArith.bond_count CoreLean.ActivitySumArith.final_bound
#assert_standard_axioms CoreLean.MarkedActivityArith.marked_rates CoreLean.MarkedActivityArith.W_bound CoreLean.MarkedActivityArith.marked_bound CoreLean.StepInterpolations.two_interpolations CoreLean.ActionFluctuation.cross_vanish CoreLean.ActionFluctuation.action_split CoreLean.ActionCoefficient.second_order_le CoreLean.ActionCoefficient.polarisation_gauge
#assert_standard_axioms CoreLean.ActionCoefficient.decay_sum CoreLean.ActionCoefficient.two_sided_geometric CoreLean.NearCancellationR.psi_neg_self CoreLean.NearCancellationR.r_axes CoreLean.NearCancellationR.r_quadratic CoreLean.NearCancellationR.r_diag_analytic CoreLean.NearCancellationR.r_mixed CoreLean.FarFields.far_data_derivative
#assert_standard_axioms CoreLean.ScalarWalkExpansion.walk_count CoreLean.ScalarWalkExpansion.constant_B'' CoreLean.Parametrix.parametrix_identity CoreLean.Parametrix.parametrix_inverse CoreLean.PerturbedBlockInverse.perturbed_inverse CoreLean.PerturbedBlockInverse.perturbed_constant CoreLean.PerturbedBlockInverse.landau_block_inverse CoreLean.SquareRootIntegral.inv_sqrt_integral
#assert_standard_axioms CoreLean.SquareRootIntegral.small_x_integral CoreLean.SquareRootIntegral.large_x_integral CoreLean.SquareRootMatrix.resolvent_diag CoreLean.SquareRootMatrix.inv_sqrt_matrix CoreLean.CollarKernels.C_Qs CoreLean.CollarKernels.C_Ginv CoreLean.CollarKernels.response_identity CoreLean.CollarKernels.R_GQs
#assert_standard_axioms CoreLean.Polarisation.second_moments_approx CoreLean.MinimiserFunction.transform_base CoreLean.MinimiserFunction.g0_trivial CoreLean.ComponentWeight.m_ge_six CoreLean.ComponentWeight.block_split CoreLean.ComponentWeight.remainder_split CoreLean.ComponentWeight.weight_identity CoreLean.ComponentWeight.weight_positive
#assert_standard_axioms CoreLean.ComponentWeight.first_sum_bound CoreLean.ComponentWeight.schur_quadratic CoreLean.ComponentWeight.cauchy_difference CoreLean.ComponentWeight.walk_cut_distance CoreLean.ComponentWeight.walk_cut_factor CoreLean.ComponentWeight.cross_factor CoreLean.ComponentWeight.cross_distance CoreLean.ComponentWeight.rate_le
#assert_standard_axioms CoreLean.CentralBond.segment_norm CoreLean.CentralBond.cos_half_ge CoreLean.CentralBond.norm_inv_le CoreLean.CentralBond.eigenvalue_near CoreLean.CentralBond.segment_spectrum CoreLean.CentralBond.resolvent_bound CoreLean.CentralBond.resolvent_identity CoreLean.CentralBond.log_sub_le
#assert_standard_axioms CoreLean.CentralBond.first_bound_arith CoreLean.CentralBond.last_bound_arith CoreLean.CentralBond.norm_exp_isX CoreLean.CentralBond.norm_exp_sub_exp_le CoreLean.RegularSetting.key CoreLean.RegularSetting.sigma_bounds CoreLean.RegularSetting.wide_class_condition CoreLean.RegularSetting.sigma_counterexample
#assert_standard_axioms CoreLean.RegularSetting.s4_last CoreLean.RegularSetting.eight_t_le CoreLean.RegularSetting.s5_chain CoreLean.RegularSetting.s5_first CoreLean.RegularSetting.t_add_le CoreLean.RegularSetting.psi_size CoreLean.RegularSetting.transported_derivative CoreLean.BaseSetting.separation_ge
#assert_standard_axioms CoreLean.BaseSetting.extension_inside CoreLean.BaseSetting.cube_side CoreLean.BaseSetting.product_ge CoreLean.BaseSetting.set_smallness CoreLean.BaseSetting.cube_scaling CoreLean.BaseSetting.cube_smallness CoreLean.SupportArith.inner_domain CoreLean.SupportArith.set_N_zero
#assert_standard_axioms CoreLean.SupportArith.set_N_one CoreLean.SupportArith.set_N_high CoreLean.SupportArith.product_N CoreLean.OldTestsArith.tested_cube CoreLean.OldTestsArith.alpha_t_le CoreLean.OldTestsArith.alpha_d_zero CoreLean.OldTestsArith.alpha_d_counterexample CoreLean.OldTestsArith.first_term
#assert_standard_axioms CoreLean.OldTestsArith.plaquette_bound CoreLean.OldTestsArith.distance_half CoreLean.OldTestsArith.rate_half CoreLean.OldTestsArith.layer_distance CoreLean.OldTestsArith.transports CoreLean.OldTestsArith.new_data CoreLean.OldTestsArith.setting_condition CoreLean.CriticalRegularArith.ball_distances
#assert_standard_axioms CoreLean.CriticalRegularArith.average_plaquettes CoreLean.CriticalRegularArith.K1_eq CoreLean.CriticalRegularArith.ten_rho CoreLean.CriticalRegularArith.eps_p CoreLean.CriticalRegularArith.iterate_le CoreLean.CriticalRegularArith.iterate_small CoreLean.CriticalRegularArith.iterate_reaches CoreLean.CriticalRegularArith.iterate_counterexample
#assert_standard_axioms CoreLean.DataExtensionArith.norm_list_prod_sub_le CoreLean.DataExtensionArith.plaquette_four CoreLean.DataExtensionArith.plaquette_constant CoreLean.DataExtensionArith.transports_diff CoreLean.DataExtensionArith.average_constant CoreLean.NearbyCriticalArith.s_small CoreLean.NearbyCriticalArith.A_small CoreLean.NearbyCriticalArith.moved_plaquette
#assert_standard_axioms CoreLean.NearbyCriticalArith.class_constant CoreLean.NearbyCriticalArith.pf_constant CoreLean.ComparisonArith.integral_bound CoreLean.ComparisonArith.comparison_sum CoreLean.ComparisonArith.comparison_bound CoreLean.CubeGaugeArith.kappa_le_two CoreLean.CubeGaugeArith.norm_inv_sub_one_le CoreLean.CubeGaugeArith.factor_bound
#assert_standard_axioms CoreLean.CubeGaugeArith.contour_constant CoreLean.CubeGaugeArith.ad_bound CoreLean.CubeGaugeArith.neg_log_le CoreLean.NearFunctionDual.card_S CoreLean.NearFunctionDual.mono_linearIndependent CoreLean.NearFunctionDual.dual_functions CoreLean.NearFunctionDual.moment_correction CoreLean.NearPartArith.split_identity
#assert_standard_axioms CoreLean.NearPartArith.rpow_mul_exp_neg_le CoreLean.NearPartArith.neg_power_exp_bounded CoreLean.NearPartArith.rate_steps CoreLean.BlockExtensionArith.d_bound CoreLean.BlockExtensionArith.regular_constant CoreLean.BlockExtensionArith.cube_admissible CoreLean.LocalUnitsArith.cube_le_w CoreLean.LocalUnitsArith.leibniz_bound
#assert_standard_axioms CoreLean.ChainSequencesArith.third_fact CoreLean.ChainSequencesArith.separation_h CoreLean.ChainSequencesArith.separation_new CoreLean.ChainRegularArith.eps1_counterexample CoreLean.ChainRegularArith.eps1_le_iff CoreLean.ChainRegularArith.eps1_repaired CoreLean.ChainRegularArith.eps1_le_star CoreLean.ChainRegularArith.alpha0_half
#assert_standard_axioms CoreLean.ChainRegularArith.alpha0_consequences CoreLean.ChainRegularArith.fourth_condition CoreLean.ReferenceSettingArith.separation_product CoreLean.ReferenceSettingArith.neighbourhood CoreLean.ReferenceFieldArith.first_fact CoreLean.ReferenceFieldArith.neighbourhood_x CoreLean.ReferenceFieldArith.neighbourhood_plus CoreLean.ReferenceFieldArith.class_cube
#assert_standard_axioms CoreLean.LocalReferenceArith.unit_gauges CoreLean.LocalReferenceArith.class_cubes CoreLean.LocalReferenceArith.landau_condition CoreLean.CriticalMembershipArith.plaquette_scale CoreLean.CriticalMembershipArith.derived_bounds CoreLean.BoundaryChangeArith.distance_S CoreLean.BoundaryChangeArith.eps_prime CoreLean.BoundaryChangeArith.h_small
#assert_standard_axioms CoreLean.BoundaryChangeArith.dpsi_bound CoreLean.LocalisedBackgroundArith.star_bounds CoreLean.LocalisedBackgroundArith.boundary_distance CoreLean.UnitPositivity.pairing_le CoreLean.UnitPositivity.perturbed_positivity CoreLean.UnitPositivity.coercive_lower CoreLean.UnitPositivity.coercive_bijective CoreLean.UnitPositivity.coercive_inverse_bound
#assert_standard_axioms CoreLean.BackgroundAdmissibleArith.dS_bound CoreLean.BackgroundAdmissibleArith.units_shift CoreLean.SpaceAdmissibleArith.unit_conversion CoreLean.SpaceAdmissibleArith.cE_small CoreLean.SpaceAdmissibleArith.size_bound CoreLean.SpaceAdmissibleArith.size_bound_t CoreLean.StepPlaquettesArith.log_size CoreLean.StepPlaquettesArith.rate
#assert_standard_axioms CoreLean.StepPlaquettesArith.sqrt_le_pow CoreLean.StepPlaquettesArith.step_sum CoreLean.JoinPlaquettesArith.separation_D CoreLean.JoinPlaquettesArith.weighted_D CoreLean.JoinPlaquettesArith.exp_split CoreLean.JoinPlaquettesArith.b2_condition CoreLean.JoinPlaquettesArith.particular_case CoreLean.LayerGaugesArith.hat_side
#assert_standard_axioms CoreLean.LayerGaugesArith.cube_distances CoreLean.LayerGaugesArith.inner_distance CoreLean.BaseGaugesArith.grid_side CoreLean.BaseGaugesArith.same_index CoreLean.BaseGaugesArith.higher_index CoreLean.BaseGaugesArith.condition CoreLean.BoxGaugeArith.second_case CoreLean.BoxGaugeArith.third_case
#assert_standard_axioms CoreLean.BoxGaugeArith.fourth_case CoreLean.BoxGaugeArith.minimiser_condition CoreLean.SecondSequenceArith.power_le_one CoreLean.SecondSequenceArith.sigma_le CoreLean.AStarConsequences.key CoreLean.AStarConsequences.two_L2 CoreLean.AStarConsequences.four_L2 CoreLean.AStarConsequences.two_B3
#assert_standard_axioms CoreLean.FluctuationIdentityAlg.chi_expansion CoreLean.FluctuationIdentityAlg.chi_split CoreLean.FluctuationIdentityAlg.vanishing CoreLean.ChainConditionsArith.nine_pow CoreLean.ChainConditionsArith.half_bound CoreLean.ChainConditionsArith.power_log_tendsto CoreLean.ThroughConditionsArith.a_eps_condition CoreLean.ThroughConditionsArith.C_eps_ge_one
#assert_standard_axioms CoreLean.MinimiserRegularArith.m_bound CoreLean.MinimiserRegularArith.first_case CoreLean.MinimiserRegularArith.second_case_side CoreLean.MinimiserRegularArith.second_case_condition CoreLean.MinimiserRegularArith.ratio CoreLean.PropagatorsCorArith.aw_bounds CoreLean.PropagatorsCorArith.M1_bound CoreLean.MembershipFreeArith.sqrt_le_two_pow
#assert_standard_axioms CoreLean.MembershipFreeArith.field_factor CoreLean.MembershipFreeArith.current_factor CoreLean.ThroughLayersArith.e_bound CoreLean.ThroughLayersArith.step_bound CoreLean.ThroughLayersArith.induction_bound CoreLean.ThroughAssemblyArith.d2_tendsto CoreLean.ArgumentAdmissibleArith.weighted_sum CoreLean.ArgumentAdmissibleArith.weighted_sum_three
#assert_standard_axioms CoreLean.ArgumentAdmissibleArith.moduli_and_p CoreLean.ArgumentAdmissibleArith.total CoreLean.ArgumentAdmissibleArith.unit_change CoreLean.CriticalTheorem.mem_range_transpose CoreLean.CriticalTheorem.Gt_Qs CoreLean.CriticalTheorem.Gt_inv CoreLean.CriticalTheorem.Hc_eq CoreLean.CriticalTheorem.second_equation
#assert_standard_axioms CoreLean.CriticalTheorem.critical_ii CoreLean.CriticalTheorem.frakG_J CoreLean.CriticalTheorem.Gtilde_J CoreLean.CriticalTheorem.H_zero CoreLean.CriticalTheorem.ball_arith CoreLean.CriticalTheorem.fixed_unique CoreLean.CriticalTheorem.critical_ii_contraction CoreLean.ConcretePairing.wpair_symm
#assert_standard_axioms CoreLean.ConcretePairing.wpair_nondegenerate CoreLean.ConcretePairing.wpair_form0 CoreLean.ConcretePairing.pairForm1_apply CoreLean.ConcretePairing.pairForm1_symm CoreLean.ConcretePairing.pairForm1_nondegenerate CoreLean.ConcretePairing.transpose_spec CoreLean.ConcretePairing.transpose_unique CoreLean.ConcretePairing.constraint_form
#assert_standard_axioms CoreLean.CriticalConcrete.critical_ii_concrete CoreLean.CriticalConcrete.Gtilde_J_concrete CoreLean.SequenceIndex.layerBonds_finite CoreLean.SequenceIndex.LBond.ac_pos CoreLean.SequenceIndex.pairLB_nondegenerate CoreLean.SequenceIndex.pairLB_symm CoreLean.SequenceIndex.detSet_finite CoreLean.SequenceIndex.pairB_nondegenerate
#assert_standard_axioms CoreLean.MultiscaleAverages.nn_succ CoreLean.MultiscaleAverages.up_injective CoreLean.MultiscaleAverages.Qstep_apply CoreLean.MultiscaleAverages.Qcomp_succ CoreLean.MultiscaleAverages.Mcfg_LogM CoreLean.SequenceAverages.L_eq CoreLean.SequenceAverages.crd_zero_emb CoreLean.SequenceAverages.Qseq_scale_zero
#assert_standard_axioms CoreLean.SequenceAverages.QseqStar_spec CoreLean.SequenceAverages.constraintOp_form CoreLean.CompressedInverse.P_T_cinv CoreLean.CompressedInverse.cinv_T_P CoreLean.CompressedInverse.cinv_one CoreLean.CompressedInverse.Xop_idem CoreLean.CompressedInverse.Rop_idem CoreLean.CompressedInverse.Q_G_Rop
#assert_standard_axioms CoreLean.SequenceOperators.Qpseq_scale_zero CoreLean.SequenceOperators.QpseqStar_spec CoreLean.SequenceOperators.constraintOp0_form CoreLean.SequenceOperators.D0L_transpose CoreLean.SequenceOperators.Lap_eq CoreLean.SequenceOperators.piF1_univ CoreLean.SequenceOperators.DeltaA_eq CoreLean.SequenceOperators.Ps_idem
#assert_standard_axioms CoreLean.SequenceOperators.Rs_idem CoreLean.SequenceOperators.Qp_Gp_Rs CoreLean.SequenceOperators.Gs_inverse CoreLean.PairConcrete.symOp_diag CoreLean.PairConcrete.symOp_symm CoreLean.PairConcrete.Qp_lam CoreLean.PairConcrete.gaugeDefect_diag CoreLean.PairConcrete.DeltaPi_form
#assert_standard_axioms CoreLean.PairConcrete.DeltaPi_symm CoreLean.PairConcrete.C2_diag CoreLean.PairConcrete.Delta2_form CoreLean.PairConcrete.Delta2_symm CoreLean.PairConcrete.Q_H0 CoreLean.PairConcrete.Q_Gtil CoreLean.PairConcrete.Gtil_Qs CoreLean.PairConcrete.H0_eq
#assert_standard_axioms CoreLean.PairConcrete.Gtil_eq CoreLean.CompressedInverse.Q_Hop CoreLean.CompressedInverse.Q_Gtop CoreLean.CompressedInverse.Gtop_Qs CoreLean.CriticalSequence.critical_ii_sequence CoreLean.CriticalSequence.critical_ii_sequence_general CoreLean.CriticalSequence.critical_ii_sequence_rays CoreLean.CriticalSequence.piF1_symm
#assert_standard_axioms CoreLean.CriticalSequence.ntr_proj_symm CoreLean.CriticalCompressed.second_equation_c CoreLean.CriticalCompressed.critical_ii_c CoreLean.QLieC.fderiv_mem_of_eventually CoreLean.QLieC.Qlin_mem CoreLean.QLieC.Qcomp_mem CoreLean.QLieC.hQpres_of_rays CoreLean.QLieC.rayLieC_of_regular
#assert_standard_axioms CoreLean.SequenceSymmetry.Gp_symm CoreLean.SequenceSymmetry.Rs_symm CoreLean.SequenceSymmetry.DRD_symm CoreLean.SequenceSymmetry.PcalT_transpose CoreLean.SequenceSymmetry.hess_symm CoreLean.SequenceSymmetry.DA_symm CoreLean.SequenceSymmetry.Gs_symm CoreLean.SequenceSymmetry.Gc_symm
#assert_standard_axioms CoreLean.SequenceSymmetry.Gpi_symm CoreLean.SequenceSymmetry.MinvC_symm CoreLean.SequenceSymmetry.Gtilde_J_sequence CoreLean.CompressedInverse.cinv_symm CoreLean.CriticalCompressed.Gtilde_J_c CoreLean.RemainderLink.diffLevel_of_good CoreLean.RemainderLink.Bseq_zero CoreLean.RemainderLink.Bseq_hasFDerivAt
#assert_standard_axioms CoreLean.RemainderLink.remMap_hasFDerivAt CoreLean.RemainderLink.Cseq_zero CoreLean.RemainderLink.Cseq_hasFDerivAt CoreLean.RemainderLink.C2_eq_remainder CoreLean.RemainderLink.C2_symm CoreLean.RemainderLink.Delta2_polar CoreLean.MeanTransports.meanV_analyticAt CoreLean.RelativeAverage.trans_analyticAt
#assert_standard_axioms CoreLean.RelativeAverage.avgM_analyticAt CoreLean.RelativeAverage.relLog_analyticAt CoreLean.RemainderLink.anLevel_of_good CoreLean.RemainderLink.Bseq_analyticAt CoreLean.RemainderLink.remMap_analyticAt CoreLean.RemainderLink.C2_symm_of_levels CoreLean.RemainderLink.Delta2_polar_of_levels CoreLean.RemainderLink.C2_eq_remainder_of_levels
#assert_standard_axioms CoreLean.RemainderLink.Cseq_hasFDerivAt_of_levels CoreLean.LocalLevels.relLog_restrict CoreLean.LocalLevels.Qlin_restrict CoreLean.LocalLevels.Qcomp_mem_cone CoreLean.LocalLevels.Bseq_comp_analyticAt CoreLean.LocalLevels.Bseq_comp_hasFDerivAt CoreLean.LocalLevels.hQpres_of_cone CoreLean.LocalLevels.remMap_analyticAt_cone
#assert_standard_axioms CoreLean.LocalLevels.remMap_hasFDerivAt_cone CoreLean.LocalLevels.Cseq_hasFDerivAt_cone CoreLean.LocalLevels.C2_symm_cone CoreLean.LocalLevels.C2_eq_remainder_cone CoreLean.LocalLevels.Delta2_polar_cone CoreLean.LocalLevels.critical_ii_sequence_cone CoreLean.LocalLevels.Gtilde_J_sequence_cone CoreLean.RelativeAverage.relLog_pair_analyticAt
#assert_standard_axioms CoreLean.RelativeAverage.relLog_core_analyticAt CoreLean.RelativeAverage.anAt_of_regular CoreLean.RelativeAverage.rayAt_of_regular CoreLean.DiscretePoincare.diff_sq_le CoreLean.DiscretePoincare.poincare1 CoreLean.DiscretePoincare.pyth CoreLean.SmallFieldCoercivity.aseq_mem CoreLean.DiscretePoincare.poincare
#assert_standard_axioms CoreLean.SmallFieldBlocks.fiber_eq CoreLean.SmallFieldBlocks.sum_blocks CoreLean.SmallFieldBlocks.sum_Blk CoreLean.SmallFieldBlocks.phi_update CoreLean.SmallFieldCoercivity.sf_coercivity CoreLean.SmallFieldCoercivity.grad_le CoreLean.DiscretePoincare.block_ineq CoreLean.DiscretePoincare.poincare_split
#assert_standard_axioms CoreLean.SmallFieldDecay.bond_ineq CoreLean.SmallFieldDecay.block_conj CoreLean.SmallFieldDecay.sf_decay_trivial CoreLean.SmallFieldDecay.re_ntr_flat CoreLean.SmallFieldDecay.phi_trivial CoreLean.SmallFieldDecay.sf_decay_trivial_mat CoreLean.SmallFieldDecay.bond_pert_bound CoreLean.SmallFieldDecay.lap_pert
#assert_standard_axioms CoreLean.SmallFieldDecay.cons_pert CoreLean.SmallFieldDecay.sf_conjugated CoreLean.SmallFieldDecay.deltaS_isUnit CoreLean.SmallFieldDecay.Gp'_symm CoreLean.SmallFieldDecay.sf_decay CoreLean.SmallFieldDecay.DeltaS_cstar CoreLean.SmallFieldDecay.Gp'_cstar CoreLean.SmallFieldDecay.DeltaS_pos
#assert_standard_axioms CoreLean.SmallFieldDecay.Gp'_pos CoreLean.LocalLaplacian.dfw_chiL_lip CoreLean.LocalLaplacian.abs_dbw_dfw_chiL CoreLean.LocalLaplacian.psi_supp CoreLean.LocalLaplacian.localised CoreLean.LocalLaplacian.representation CoreLean.LocalLaplacian.sup_F0_le CoreLean.LocalLaplacian.sup_Fm_le
#assert_standard_axioms CoreLean.LocalLaplacian.sup_psiu_le CoreLean.LocalLaplacian.local_holder CoreLean.LocalLaplacian.local_product CoreLean.LocalLaplacian.local_derivative CoreLean.LocalLaplacian.local_derivative_holder CoreLean.LocalLaplacian.sbp CoreLean.LocalLaplacian.sum_dd_eq_lap CoreLean.LocalLaplacian.norm_lap_chiu_le
#assert_standard_axioms CoreLean.LocalLaplacian.local_second CoreLean.LocalLaplacian.young_fin CoreLean.LocalLaplacian.young_inf CoreLean.LocalLaplacian.sum_rpow_heatKernel_le CoreLean.LocalLaplacian.abs_diff_le CoreLean.LocalLaplacian.sum_rpow_abs_diff_le CoreLean.LocalLaplacian.minkowski_65 CoreLean.LocalLaplacian.Gamma_one_sixth_le
#assert_standard_axioms CoreLean.LocalLaplacian.origin_le CoreLean.LocalLaplacian.resKernel_l65 CoreLean.LocalLaplacian.dKer_l65 CoreLean.LocalLaplacian.norm_dfw_resolvent_le_conv CoreLean.LocalLaplacian.conv_Lq CoreLean.LocalLaplacian.conv_Linf CoreLean.LocalLaplacian.pn_Sst CoreLean.LocalLaplacian.pn_le_vol
#assert_standard_axioms CoreLean.LocalLaplacian.local_Lq CoreLean.LocalLaplacian.local_Linf CoreLean.LocalLaplacian.local_Linf_chain CoreLean.SFLocal.covLapV_eq CoreLean.SFLocal.norm_liftV_le CoreLean.SFLocal.norm_Kf_le CoreLean.SFLocal.norm_Kb_sub_le CoreLean.SFLocal.lip_box
#assert_standard_axioms CoreLean.SFLocal.eqn_of CoreLean.SFLocal.FieldHyp.norm_Cop_le CoreLean.SFLocal.FieldHyp.lip_Gc CoreLean.SFLocal.FieldHyp.locNorm_of CoreLean.SFLocal.SFHyp.sf_local_i CoreLean.SFLocal.SFHyp.sf_local_ii CoreLean.SFLocal.SFHyp.sf_local_iii CoreLean.SFLocal.SFHyp.sf_local_iv
#assert_standard_axioms CoreLean.Lattices.SeqDom.toDomSeq CoreLean.Lattices.SeqDom.mem_iff_cen CoreLean.Lattices.SeqDom.sc_eq CoreLean.Lattices.SeqDom.wdist_block_le CoreLean.Lattices.SeqDom.wdist_unit_le CoreLean.Lattices.SeqDom.sc_sub_le CoreLean.Lattices.SeqDom.wdist_unit_le_sc CoreLean.Lattices.SeqDom.hbond_of_lip
#assert_standard_axioms CoreLean.Lattices.SeqDom.hblock_of_lip CoreLean.Lattices.SeqDom.hE_of_field CoreLean.Lattices.SeqDom.sf_conjugated_seq CoreLean.Lattices.SeqDom.sf_decay_seq CoreLean.Lattices.SeqDom.mem_detB_iff CoreLean.Lattices.SeqDom.image_detB CoreLean.Lattices.SeqDom.summation_fine CoreLean.Lattices.SeqDom.sc_sub_le_dF
#assert_standard_axioms CoreLean.Lattices.SeqDom.scale_shift CoreLean.Lattices.SeqDom.wdist_seg_le CoreLean.Lattices.SeqDom.dF_le_near CoreLean.Lattices.SeqDom.sc_le_succ_of_near CoreLean.Lattices.SeqDom.tilde_scale CoreLean.Lattices.SeqDom.tilde_dist CoreLean.SFBox.DfwV_lift CoreLean.SFBox.DbwV_lift
#assert_standard_axioms CoreLean.SFBox.covLapV_lift CoreLean.SFBox.sum_DbwV_lift CoreLean.SFBox.norm_liftF CoreLean.SFBox.dinf_castS_le CoreLean.SFBox.SeqDomBox.box_mem_Ω CoreLean.SFBox.SeqDomBox.box_sc_le CoreLean.SFBox.SeqDomBox.fieldHyp_of CoreLean.SFBox.DfwV_liftM
#assert_standard_axioms CoreLean.SFBox.DbwV_liftM CoreLean.SFBox.covLapV_liftM CoreLean.SFBox.sum_DbwV_liftM CoreLean.SFBox.norm_liftM_sq CoreLean.SFBounds.card_near CoreLean.SFBounds.phi_lip CoreLean.SFBounds.weighted_source_f CoreLean.SFBounds.weighted_source_g
#assert_standard_axioms CoreLean.SFBounds.value_le_wN CoreLean.SFBounds.card_Blk CoreLean.SFBounds.block_L2_le CoreLean.SFBounds.block_L1_le CoreLean.SFBounds.far_sum CoreLean.SFBounds.sfHyp_of CoreLean.SFBounds.pn_liftM CoreLean.SFBounds.value_high
#assert_standard_axioms CoreLean.SFBounds.card_fiber_le CoreLean.SFBounds.sum_QF_le CoreLean.SFBounds.theta_u_le CoreLean.SFBounds.nsq_add_le CoreLean.SFBounds.SFBHyp.wN_le_M0 CoreLean.SFBounds.SFBHyp.box_dist CoreLean.SFBounds.SFBHyp.source_near CoreLean.SFBounds.SFBHyp.pointwise
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.phi_block CoreLean.SFBounds.SFBHyp.scale_nat CoreLean.SFBounds.SFBHyp.values CoreLean.SFBounds.SFBHyp.theta_at CoreLean.SFBounds.sqrt_nsq_map_le CoreLean.SFBounds.SFBHyp.exp_phi_unit CoreLean.SFBounds.SFBHyp.diff_bound CoreLean.SFBounds.SFBHyp.cov_bound
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.gradient CoreLean.SFBounds.SFBHyp.near_scale CoreLean.SFBounds.SFBHyp.near_dist CoreLean.SFBounds.SFBHyp.ZN_bound CoreLean.SFBounds.SFBHyp.lap_bound CoreLean.SmallFieldDecay.avgW_blk CoreLean.SmallFieldDecay.P0_Ncon CoreLean.SmallFieldDecay.DeltaS_eq
#assert_standard_axioms CoreLean.SmallFieldDecay.eqn_Gp' CoreLean.SFBounds.Ncon_bound CoreLean.SFBounds.Ncon_max CoreLean.SFBounds.dinf_blk_le CoreLean.SFBounds.blk_sum_le_box CoreLean.SFBounds.Ncon_box CoreLean.SFBounds.hE_of_reg CoreLean.SFBounds.H1_Gp'
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.hK CoreLean.SFBounds.ScalarHyp.sfbHyp CoreLean.SFBounds.ScalarHyp.values CoreLean.SFBounds.ScalarHyp.Dstar_values CoreLean.SFBounds.ScalarHyp.gradient CoreLean.SFBounds.ScalarHyp.lap CoreLean.SFBounds.chain2 CoreLean.SFBounds.lamZ_supp
#assert_standard_axioms CoreLean.SFBounds.lamZ_bound CoreLean.SFBounds.sum_onBlk CoreLean.SFBounds.ScalarHyp.Gp2_lamZ CoreLean.SFBounds.avgW_le CoreLean.SFBounds.ScalarHyp.That_bound CoreLean.SFBump.tau_le CoreLean.SFBump.tau_supp CoreLean.SFBump.tau_second
#assert_standard_axioms CoreLean.SFBump.tau_sum CoreLean.SFBounds.zeta_supp CoreLean.SFBounds.tval_second CoreLean.SFBounds.zeta_second CoreLean.SFBounds.zeta_mass CoreLean.SFBounds.pair_phi CoreLean.SFBounds.phi_second CoreLean.SFBounds.lap_phi_pair
#assert_standard_axioms CoreLean.SFBounds.ncon_phi_pair CoreLean.SFBounds.hK_triv CoreLean.SFBounds.lower_triv CoreLean.SFBounds.avg_pair_triv CoreLean.SFBounds.form_triv CoreLean.SFBounds.coercive_triv CoreLean.SFBounds.cinv_sub CoreLean.SFBounds.lap_diff
#assert_standard_axioms CoreLean.SFBounds.gdiv_bound CoreLean.SFBounds.hs_Ad_inv_le CoreLean.SFBounds.rdiv_bound CoreLean.SFBounds.KB_comp CoreLean.SFBounds.KB_add CoreLean.SFBounds.KB_mono CoreLean.SFBounds.blk_sum CoreLean.SFBounds.KB_apply
#assert_standard_axioms CoreLean.SFBounds.KB_apply_star CoreLean.SFBounds.ScalarHyp.KB_Gp' CoreLean.SFBounds.ScalarHyp.KBS_Gp' CoreLean.SFBounds.X_bond_le CoreLean.SFBounds.nbr_scale CoreLean.SFBounds.nbr_dist CoreLean.SFBounds.dF_unit_le CoreLean.SFBounds.ScalarHyp.triv
#assert_standard_axioms CoreLean.SFBounds.ncon_diff CoreLean.SFBounds.ScalarHyp.exp_near CoreLean.SFBounds.ScalarHyp.diff_KB CoreLean.SFBounds.r1_anti CoreLean.SFBounds.avg_diff CoreLean.SFBounds.lamZ_diff CoreLean.SFBounds.avgW_sub CoreLean.SFBounds.ScalarHyp.That_diff
#assert_standard_axioms CoreLean.SFBounds.coercive_kerT CoreLean.SFBounds.row_triv CoreLean.SFBounds.ScalarHyp.opBound_T1 CoreLean.SFBounds.ScalarHyp.block_inverse CoreLean.SFBounds.chainP CoreLean.SFBounds.inv_bound CoreLean.SFBounds.avg_pair CoreLean.SFBounds.ScalarHyp.QG_bound
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.QGs_bound CoreLean.SFBounds.ScalarHyp.P_bound CoreLean.SFBounds.ScalarHyp.Pgen CoreLean.SFBounds.ScalarHyp.gradP_bound CoreLean.SFBounds.ScalarHyp.PDs_bound CoreLean.SFBounds.ScalarHyp.gradPDs_bound CoreLean.SFOneLayer.pyth CoreLean.SFOneLayer.cs_weighted
#assert_standard_axioms CoreLean.SFOneLayer.fibre_bound CoreLean.SFOneLayer.sum_uk_sq_le CoreLean.SFOneLayer.one_layer_fibre CoreLean.SFOneLayer.proj_fibre_bound CoreLean.SFOneLayer.fibre_energy CoreLean.MomentumTorus.hat_dstar CoreLean.MomentumTorus.parseval_inner CoreLean.MomentumTorus.fibre_eq
#assert_standard_axioms CoreLean.MomentumTorus.uk_shift_zero CoreLean.MomentumTorus.one_layer CoreLean.SFComponents.poincare1 CoreLean.SFComponents.poincare4 CoreLean.SFComponents.mean_poincare CoreLean.SFComponents.local_components CoreLean.Lattices.two_cells_1d CoreLean.Lattices.SeqDom.not_both_near
#assert_standard_axioms CoreLean.Lattices.SeqDom.exists_layer_bond CoreLean.SFBounds.sum_box_insert CoreLean.SFBounds.sum_Blk_next CoreLean.SFBounds.Qt_eq CoreLean.SFBounds.mem_Blk_iff CoreLean.SFBounds.ef_ynext CoreLean.SFBounds.bonds_le CoreLean.SFBounds.block_bound
#assert_standard_axioms CoreLean.SFBounds.card_boxes_le CoreLean.SFBounds.boxes_sum_le CoreLean.SFBounds.q_sum_le CoreLean.SFBounds.sf_components CoreLean.SFBounds.That_kernel CoreLean.SFBounds.Pop_idem CoreLean.SFBounds.Pop_symm CoreLean.SFBounds.Pop_herm_triv
#assert_standard_axioms CoreLean.SFBounds.Pop_norm_triv CoreLean.SFBounds.Pop_eq_zero_iff CoreLean.SFBounds.Gp_null CoreLean.SFBounds.proj_le_of_ker CoreLean.SFBounds.cen_nest CoreLean.SFBounds.null_incl CoreLean.SFBounds.Pop_two_le_one CoreLean.SFBounds.Gp_pw
#assert_standard_axioms CoreLean.SFBounds.Tinv_pw CoreLean.SFBounds.Pop_pw CoreLean.SFBounds.Pop_E00 CoreLean.SFBounds.Pop_entry CoreLean.SFBounds.ps_norm CoreLean.SFBounds.ps_weak CoreLean.SFBounds.avgW_E00 CoreLean.SFBounds.sum_detB_tr
#assert_standard_axioms CoreLean.SFBounds.sum_Blk_tr CoreLean.SFBounds.Qpop_tr CoreLean.SFBounds.PT_norm CoreLean.SFBounds.PT_weak CoreLean.SFBounds.one_layer_fine CoreLean.SFBounds.one_layer_mat CoreLean.SFBounds.hb_triv CoreLean.SFBounds.sf_one_layer
#assert_standard_axioms CoreLean.SFBounds.Pop_DsD_null CoreLean.SFBounds.curl_grad CoreLean.SFBounds.two_layers_gauge CoreLean.Cochain.poincare_box CoreLean.Cochain.bound0 CoreLean.Cochain.bound1 CoreLean.Cochain.bound2 CoreLean.Cochain.pair_cross
#assert_standard_axioms CoreLean.Cochain.cube3_poincare CoreLean.Cochain.mean_cross_le CoreLean.Coarse.coarse_two_layers CoreLean.Coarse.sum_pt CoreLean.Coarse.qB_Bh CoreLean.Coarse.Int_Bh_le CoreLean.SFBounds.two_layers_coarse_rhs CoreLean.SFBounds.avg_lamOf
#assert_standard_axioms CoreLean.SFBounds.Qt_D0L CoreLean.SFBounds.sum_coarse CoreLean.SFBounds.sf_two_layers CoreLean.SFBounds.Pall_le CoreLean.SFBounds.Gj_Gj1_le CoreLean.SFBounds.qB_Bc CoreLean.SFBounds.ds_le_grad CoreLean.SFBounds.variational
#assert_standard_axioms CoreLean.SFBounds.ims CoreLean.SFBounds.Pop_contr CoreLean.SFBounds.minim_null CoreLean.SFBounds.minim_lap CoreLean.SFBounds.minim_dist CoreLean.SFBounds.twoLayer_mid CoreLean.SFBounds.grad_identity CoreLean.SFBounds.null_transfer
#assert_standard_axioms CoreLean.SFBounds.corr_null CoreLean.SFBounds.bfun_sum CoreLean.SFBounds.cutoff_step CoreLean.SFBounds.l2_tri CoreLean.SFBounds.lap_diff_eq CoreLean.wdist_ge_scaled CoreLean.Lattices.SeqDom.dF_ge_dinf CoreLean.SFBounds.P_weighted
#assert_standard_axioms CoreLean.SFBounds.schur_scalar CoreLean.SFBounds.minim_weighted CoreLean.SFBounds.weight_tail CoreLean.SFBounds.fwinv_le CoreLean.SFBounds.weighted_sub_le CoreLean.SFBounds.weighted_le_wnorm CoreLean.SFBounds.mult_tail CoreLean.SFBounds.A1_bound
#assert_standard_axioms CoreLean.SFBounds.weighted_diff CoreLean.SFBounds.weighted_diff_sum CoreLean.SFBounds.A3_bound CoreLean.SFBounds.lapR_bfun_le CoreLean.SFBounds.card_lap_nonzero CoreLean.SFBounds.sum_lap_sq CoreLean.SFBounds.hs2_avgW_le CoreLean.SFBounds.A4_bound
#assert_standard_axioms CoreLean.SFBounds.twoLayer_sc CoreLean.SFBounds.hs2_four_le CoreLean.SFBounds.lap_diff_gen CoreLean.SFBounds.cutoff_bound_gen CoreLean.SFBump.tau_first CoreLean.SFBump.chi1_first CoreLean.SFBump.chi1_second CoreLean.SFBump.chi1_one
#assert_standard_axioms CoreLean.SFBump.chi1_zero CoreLean.SFBounds.chiC_first CoreLean.SFBounds.chiC_lap CoreLean.SFBounds.chiC_unit CoreLean.SFBounds.chi1Z_shift CoreLean.SFBounds.local_alg CoreLean.SFBounds.local_bound CoreLean.SFBounds.chiC_lap
#assert_standard_axioms CoreLean.SFBounds.norm_comb_sq CoreLean.SFBounds.ims_grad CoreLean.SFBounds.ims_lin CoreLean.SFBounds.ims_Q CoreLean.SFBounds.emb_Qt_sum CoreLean.SFBounds.kP CoreLean.SFBounds.Pop_kernel CoreLean.SFBounds.Pop_norm_kernel
#assert_standard_axioms CoreLean.SFBounds.ims_P CoreLean.SFBounds.Ds1L_loc CoreLean.SFBounds.hs2_add_ge CoreLean.SFBounds.ims_P1 CoreLean.PartitionUnity.abs_rep_eq_norm CoreLean.PartitionUnity.dT_eq_norm CoreLean.PartitionUnity.toDomains CoreLean.PartitionUnity.hL_sum
#assert_standard_axioms CoreLean.PartitionUnity.hL_mem CoreLean.PartitionUnity.hL_lip CoreLean.PartitionUnity.dT_liftE CoreLean.PartitionUnity.hpu_scale CoreLean.PartitionUnity.hL_scale CoreLean.PartitionUnity.card_hL CoreLean.PartitionUnity.sc_unit CoreLean.PartitionUnity.sum_hL_diff_sq
#assert_standard_axioms CoreLean.PartitionUnity.box_scale CoreLean.PartitionUnity.bond_term_le CoreLean.PartitionUnity.layer_sum_le CoreLean.PartitionUnity.errQ_le CoreLean.PartitionUnity.err_grad_le CoreLean.wdist_ge_local CoreLean.Lattices.SeqDom.dinf_le_dF CoreLean.PartitionUnity.commA_le
#assert_standard_axioms CoreLean.PartitionUnity.sum_hL_diff_dF CoreLean.PartitionUnity.errP_le CoreLean.PartitionUnity.dinf_cq_of_hL CoreLean.PartitionUnity.not_mem_two CoreLean.PartitionUnity.mem_pred CoreLean.PartitionUnity.mem_of_meets CoreLean.PartitionUnity.exists_comparison CoreLean.PartitionUnity.hV_cube
#assert_standard_axioms CoreLean.PartitionUnity.Qnorm_two_le CoreLean.PartitionUnity.ims_conclusion CoreLean.PartitionUnity.hcut_big CoreLean.PartitionUnity.hcut_small CoreLean.PartitionUnity.chiq_V CoreLean.PartitionUnity.cube_local CoreLean.PartitionUnity.vector_lower CoreLean.PartitionUnity.vector_lower_full
#assert_standard_axioms CoreLean.SFBounds.scalarHyp_two CoreLean.PartitionUnity.qsum_k0 CoreLean.PartitionUnity.vector_lower_k0 CoreLean.PartitionUnity.formA_nonneg CoreLean.PartitionUnity.vector_lower_torus CoreLean.SFBounds.grad_conj CoreLean.SFBounds.dF_near_le CoreLean.SFBounds.bond_Q_conj
#assert_standard_axioms CoreLean.SFBounds.Q_conj CoreLean.SFBounds.kG_bound CoreLean.SFBounds.schur_kernel CoreLean.SFBounds.P_conj CoreLean.SFBounds.herm_P_eq CoreLean.SFBounds.conj_triv CoreLean.SFBounds.sum_u_sq_le CoreLean.SFBounds.gradU_conj
#assert_standard_axioms CoreLean.SFBounds.grad_pert_alg CoreLean.SFBounds.inner_pert CoreLean.SFBounds.bij_of_coercive CoreLean.SFBounds.hs_Dfw_conj_le CoreLean.SFBounds.pairJ_le CoreLean.SFBounds.pairK_le CoreLean.SFBounds.trace_Dbw CoreLean.SFBounds.decay_of_conj
#assert_standard_axioms CoreLean.SFBounds.pair1V_add CoreLean.SFBounds.ScalarHyp.PgenR CoreLean.SFBounds.ScalarHyp.PdiffA CoreLean.SFBounds.ScalarHyp.PdiffB1 CoreLean.SFBounds.ScalarHyp.PdiffB2 CoreLean.SFBounds.ScalarHyp.QG_gen CoreLean.SFBounds.ScalarHyp.QG_diff CoreLean.SFBounds.ScalarHyp.QG_avgdiff
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.PgenD CoreLean.SFBounds.ScalarHyp.PdiffB3 CoreLean.SFBounds.ScalarHyp.kerT_diff_le CoreLean.SFBounds.ScalarHyp.chain_mid CoreLean.SFBounds.ScalarHyp.Tinv_diff_le CoreLean.SFBounds.ScalarHyp.PdiffB4 CoreLean.SFBounds.ScalarHyp.Pdiff CoreLean.SFBounds.ScalarHyp.P_L2
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.Pdiff_L2 CoreLean.SFBounds.dsU_diff_L2 CoreLean.SFBounds.ScalarHyp.Pcomp CoreLean.SFBounds.ScalarHyp.P_conjU CoreLean.SFBounds.pair1V_Ds2 CoreLean.SFBounds.pair1V_D0 CoreLean.SFBounds.curl_comp CoreLean.SFBounds.div_comp
#assert_standard_axioms CoreLean.SFBounds.curl_div_triv CoreLean.SFBounds.lap_comp CoreLean.SFBounds.plaq_cfgX CoreLean.SFBounds.hess_bond_le CoreLean.SFBounds.hess_comp CoreLean.SFBounds.pairP_triv_eq CoreLean.SFBounds.ScalarHyp.conj_U CoreLean.SFBounds.pair_TU
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.decay_U CoreLean.LevelsBridge.up_add CoreLean.LevelsBridge.up_ofs CoreLean.LevelsBridge.up_img CoreLean.LevelsBridge.base_up CoreLean.LevelsBridge.mpow_level CoreLean.LevelsBridge.mpow_oneC CoreLean.LevelsBridge.levels_expX
#assert_standard_axioms CoreLean.RelativeAverage.kernel_step_diff CoreLean.RelativeAverage.accum_le CoreLean.RelativeAverage.average_kernels_diff CoreLean.LevelsBridge.oneC_gauge CoreLean.LevelsBridge.qcomp_diff CoreLean.PartitionUnity.box_scale_low CoreLean.SFBounds.region_scale CoreLean.SFBounds.baseOf_zero
#assert_standard_axioms CoreLean.SFBounds.region_field CoreLean.SFBounds.qseq_level_diff CoreLean.RelativeAverage.ptB_closed CoreLean.RelativeAverage.Dg_ptEquiv CoreLean.RelativeAverage.sum_ptB CoreLean.SFBounds.sum_fin_box CoreLean.SFBounds.qcomp_one_Qt CoreLean.SFBounds.card_QB_bond
#assert_standard_axioms CoreLean.SFBounds.ell1_le_Bq CoreLean.SFBounds.Xc_dF CoreLean.SFBounds.Qat_one_le CoreLean.SFBounds.Qat_diff_le CoreLean.SFBounds.sum_QB_Bq CoreLean.SFBounds.QBU_conj CoreLean.SFBounds.hQ_of_QBU CoreLean.SFBounds.QBUc_conj
#assert_standard_axioms CoreLean.SFBounds.crd_ef CoreLean.SFBounds.sum_LBond CoreLean.SFBounds.pair1V_constraintOp CoreLean.SFBounds.pair1V_constraintOp_QBUc CoreLean.SFBounds.constraintOp_hQ CoreLean.RelativeAverage.block_transports_close CoreLean.LevelsBridge.levels_data CoreLean.SFBounds.qpcomp_avg
#assert_standard_axioms CoreLean.SFBounds.qpcomp_avgW CoreLean.SFBounds.detB_region_field CoreLean.SFBounds.Wf_bounds CoreLean.SFBounds.sum_BPt CoreLean.SFBounds.pairForm0_DeltaP CoreLean.SFBounds.DeltaP_eq CoreLean.SFBounds.cinv_smul CoreLean.SFBounds.cinv_proj
#assert_standard_axioms CoreLean.SFBounds.Gp_eq CoreLean.SFBounds.DeltaS_comm_pi CoreLean.SFBounds.Gp_eq_Gc CoreLean.SFBounds.Wf_mem_Gc CoreLean.SFBounds.Gp_bridge CoreLean.SFBounds.Qpseq_eq CoreLean.SFBounds.QpseqStar_eq CoreLean.SFBounds.commute_cinv
#assert_standard_axioms CoreLean.SFBounds.kerApply_kerT CoreLean.SFBounds.Pop_eq CoreLean.SFBounds.Ps_eq CoreLean.SFBounds.Ps_bridge CoreLean.SFBounds.ScalarHyp.decay_U_comp CoreLean.SFBounds.hessOp'_scale CoreLean.SFBounds.hessLin_scale CoreLean.SFBounds.Pop_comm_pi
#assert_standard_axioms CoreLean.SFBounds.Ds1L_comm_pi CoreLean.SFBounds.DeltaA_piF1 CoreLean.SFBounds.Gs_eq CoreLean.SFBounds.Mc_isUnit CoreLean.SFBounds.ops_bridge_torus CoreLean.SFBounds.scalarHyp_Wf CoreLean.SFBounds.Gp_values_torus CoreLean.SFBounds.Ps_kernel_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_decay CoreLean.SFBounds.piF1_pair1V CoreLean.SFBounds.Gs_decay_torus CoreLean.SFBounds.Mc_inv_eq CoreLean.SFBounds.blockInv_eq CoreLean.SFBounds.blockInv_kernel_torus CoreLean.SFBounds.Dfw_comm_pi CoreLean.SFBounds.Gp_gradient_torus
#assert_standard_axioms CoreLean.SFBounds.Gp_Dstar_torus CoreLean.SFBounds.Gp_lap_torus CoreLean.SFBounds.Ps_gradient_torus CoreLean.SFBounds.Ps_Dstar_torus CoreLean.SFBounds.ScalarHyp.Dbw_gradient CoreLean.SFBounds.ScalarHyp.Gp_grad_values CoreLean.SFBounds.Gp_Dbw_torus CoreLean.SFBounds.Gp_grad_torus
#assert_standard_axioms CoreLean.SFBounds.coeff_rep CoreLean.SFBounds.hZs_Zc CoreLean.SFBounds.localEqn_G CoreLean.SFBounds.H1_of_decay CoreLean.SFBounds.ScalarHyp.hFu_G CoreLean.SFBounds.VecHyp.values CoreLean.SFBounds.hQloc_concrete CoreLean.SFBounds.vecHyp_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_bounds_torus CoreLean.SFBounds.VecHyp.lap CoreLean.SFBounds.hQpt_concrete CoreLean.SFBounds.Gs_lap_torus CoreLean.SFBounds.Gs_interchange_torus CoreLean.SFBounds.SFBHyp.l2_bounds CoreLean.SFBounds.Gp_l2_torus CoreLean.SFBounds.Gs_l2_torus
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.second CoreLean.SFBounds.Gp_second_torus CoreLean.SFBounds.holder_product CoreLean.SFBounds.Gp_exists CoreLean.SFBounds.Gs_exists CoreLean.SFBounds.Gp_symm CoreLean.SFBounds.lift_pair CoreLean.SFBounds.SFBHyp.mod_u
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.mod_du CoreLean.SFBounds.SFBHyp.mod_Du CoreLean.SFBounds.SFBHyp.holder_grad CoreLean.SFBounds.SFBHyp.holder_val CoreLean.SFBounds.Gp_holder_grad_torus CoreLean.SFBounds.Gp_holder_Dstar_torus CoreLean.SFBounds.SFBHyp.src_mod CoreLean.SFBounds.SFBHyp.mod_Du_g
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.holder_second CoreLean.SFBounds.Gp_holder_second_torus CoreLean.SFBounds.VecHyp.holder_second_K CoreLean.SFBounds.Gs_holder_torus CoreLean.SFLocal.SFHyp.sf_local_iv_w CoreLean.SFBounds.SFBHyp.box_second_w CoreLean.SFBounds.SFBHyp.l2_second_f CoreLean.SFBounds.Gp_l2_second_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_second_torus CoreLean.SFBounds.ScalarHyp.l2_dual CoreLean.SFBounds.Gp_l2_dual_torus CoreLean.SFBounds.blockInv_isUnit CoreLean.SFBounds.Gs_symm_of CoreLean.SFBounds.Gs_l2_dual_of CoreLean.SFBounds.Gs_l2_dual_torus CoreLean.SFCov.Mpow_gauge
#assert_standard_axioms CoreLean.SFCov.cinv_conj CoreLean.SFCov.Gp_gauge CoreLean.SFCov.blockInv_gauge CoreLean.SFCov.Ps_gauge CoreLean.SFCov.Rs_gauge CoreLean.SFCov.hessOp_gauge CoreLean.SFCov.DeltaA_gauge CoreLean.SFCov.Gs_gauge
#assert_standard_axioms CoreLean.SFBounds.fN_le_l2t CoreLean.SFBounds.SFBHyp.wnorm_t CoreLean.SFBounds.SFBHyp.l2_grad_bw CoreLean.SFBounds.Gp_l2_bw_torus CoreLean.SFBounds.Gs_l2_bw_of CoreLean.SFBounds.Gs_l2_bw_torus CoreLean.SFBounds.ScalarHyp.l2_fw CoreLean.SFBounds.Gp_l2_fw_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_fw_torus CoreLean.SFBounds.Gp_l2_fw_bw_torus CoreLean.SFBounds.SFBHyp.l2_second_bw_f CoreLean.SFBounds.Gp_l2_second_bw_torus CoreLean.SFBounds.Gs_l2_second_bw_torus CoreLean.SFBounds.Gp_l2_dual_fwbw_torus CoreLean.SFBounds.Gp_l2_dual_bwfw_torus CoreLean.SFBounds.Gp_l2_dual_fwfw_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_dual_fwbw_torus CoreLean.SFBounds.Gs_l2_dual_bwfw_torus CoreLean.SFBounds.Gs_l2_dual_fwfw_torus CoreLean.SFCov.Gp_gauge_loc CoreLean.SFCov.Rs_gauge_loc CoreLean.SFCov.Gs_gauge_loc CoreLean.SFBounds.QGood_torus CoreLean.SFBounds.cov0_torus
#assert_standard_axioms CoreLean.SFBounds.QGood1_torus CoreLean.SFBounds.cov1_torus CoreLean.SFBounds.Wf_mem_G CoreLean.SFBounds.DeltaP_pos_torus CoreLean.SFBounds.Gp_pos_torus CoreLean.SFBounds.Wf_mem_G CoreLean.SFBounds.DeltaP_pos_torus CoreLean.SFBounds.Gp_pos_torus
#assert_standard_axioms CoreLean.SFBounds.card_blocks_near CoreLean.SFBounds.Gp_holder_fw_torus CoreLean.SFBounds.Gs_holder_fw_torus CoreLean.SFBounds.holder_product_in CoreLean.SFBounds.SFBHyp.lip_X CoreLean.SFBounds.SFBHyp.holder_Dbw CoreLean.SFBounds.Gp_holder_Dbw_torus CoreLean.SFBounds.VecHyp.holder_Dbw_K
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_transfer_bw CoreLean.SFBounds.Gs_holder_Dbw_torus CoreLean.SFBounds.Dbw_eq_Dfw_a CoreLean.SFBounds.bw_of_fw_hs CoreLean.SFBounds.bw_of_fw_nsq CoreLean.SFBounds.Gp_second_bw_torus CoreLean.SFBounds.Gs_second_bw_torus CoreLean.SFBounds.SFBHyp.holder_Dbw_of
#assert_standard_axioms CoreLean.SFBounds.SFBHyp.holder_second_bw CoreLean.SFBounds.Gp_holder_second_bw_torus CoreLean.SFBounds.VecHyp.holder_second_bw_K CoreLean.SFBounds.Gs_holder_second_bw_torus CoreLean.SFBounds.B_eq_detB CoreLean.SFBounds.zeta_props CoreLean.SFBounds.card_Wset CoreLean.SFBounds.shf_decomp
#assert_standard_axioms CoreLean.SFBounds.pc_mod CoreLean.SFBounds.Gp_second_fw_torus CoreLean.SFBounds.Gp_holder_second_fw_torus CoreLean.SFBounds.Gp_second_bwfw_torus CoreLean.SFBounds.Gp_holder_second_bwfw_torus CoreLean.SFBounds.srcG_fw_decomp CoreLean.SFBounds.pcG_hyps CoreLean.SFBounds.Gs_second_fw_torus
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_second_fw_torus CoreLean.SFBounds.Gs_second_bwfw_torus CoreLean.SFBounds.Gs_holder_second_bwfw_torus CoreLean.SFBounds.QpStar_cstar CoreLean.SFBounds.Mop_pos_torus CoreLean.RelativeAverage.relative_average_lie CoreLean.QLie.fderiv_mem_real CoreLean.QLie.Qlin_mem_lie
#assert_standard_axioms CoreLean.QLie.Qcomp_mem_lie CoreLean.QLie.rayLie_of_regular CoreLean.SFBounds.exp_lie_of_mem CoreLean.SFBounds.QGoodLie_torus CoreLean.SFBounds.Qseq_mem_lie_torus CoreLean.SFBounds.hessForm_im CoreLean.SFBounds.Pop_cstar CoreLean.SFBounds.TU_pair_im
#assert_standard_axioms CoreLean.SFBounds.TU_pos_torus CoreLean.SFBounds.lie_of_pair_real CoreLean.SFBounds.DeltaA_Gs_pos_torus CoreLean.SFAnalytic.analyticAt_partial_fderiv CoreLean.SFAnalytic.relLog_pair_analyticAt CoreLean.SFAnalytic.Qlin_family_analyticAt CoreLean.SFAnalytic.Mpow_analyticAt CoreLean.SFAnalytic.Qcomp_analyticAt
#assert_standard_axioms CoreLean.SFBounds.Qseq_analyticAt_torus CoreLean.SFBounds.Wf_analyticAt_torus CoreLean.SFAnalytic.eclm_inverse CoreLean.SFAnalytic.eclm_analyticAt CoreLean.SFAnalytic.cinv_analyticAt CoreLean.SFBounds.Qpseq_analyticAt CoreLean.SFBounds.QpseqStar_analyticAt CoreLean.SFBounds.Gp_analyticAt_torus
#assert_standard_axioms CoreLean.SFBounds.PR_analyticAt_torus CoreLean.SFBounds.constraintOp_analyticAt_torus CoreLean.SFAnalytic.hessBil_cfgX_analyticAt CoreLean.SFAnalytic.hessOp_cfgX_analyticAt CoreLean.SFBounds.DeltaA_analyticAt_torus CoreLean.SFBounds.Gs_analyticAt_torus CoreLean.SFBounds.alpha_choice CoreLean.SFBounds.M_choice
#assert_standard_axioms CoreLean.SFBounds.small_field_setting CoreLean.SFBounds.Gs_analyticAt_sf CoreLean.SFBounds.Gp_values_sf CoreLean.SFBounds.DeltaA_Gs_pos_sf CoreLean.SFBounds.DeltaA_analyticAt_sf CoreLean.SFBounds.DeltaP_pos_sf CoreLean.SFBounds.Gp_Dbw_sf CoreLean.SFBounds.Gp_Dstar_sf
#assert_standard_axioms CoreLean.SFBounds.Gp_analyticAt_sf CoreLean.SFBounds.Gp_grad_sf CoreLean.SFBounds.Gp_gradient_sf CoreLean.SFBounds.Gp_holder_Dbw_sf CoreLean.SFBounds.Gp_holder_Dstar_sf CoreLean.SFBounds.Gp_holder_fw_sf CoreLean.SFBounds.Gp_holder_grad_sf CoreLean.SFBounds.Gp_holder_second_bw_sf
#assert_standard_axioms CoreLean.SFBounds.Gp_holder_second_bwfw_sf CoreLean.SFBounds.Gp_holder_second_fw_sf CoreLean.SFBounds.Gp_holder_second_sf CoreLean.SFBounds.Gp_l2_bw_sf CoreLean.SFBounds.Gp_l2_dual_bwfw_sf CoreLean.SFBounds.Gp_l2_dual_fwbw_sf CoreLean.SFBounds.Gp_l2_dual_fwfw_sf CoreLean.SFBounds.Gp_l2_dual_sf
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_fw_bw_sf CoreLean.SFBounds.Gp_l2_fw_sf CoreLean.SFBounds.Gp_l2_second_bw_sf CoreLean.SFBounds.Gp_l2_second_sf CoreLean.SFBounds.Gp_l2_sf CoreLean.SFBounds.Gp_lap_sf CoreLean.SFBounds.Gp_pos_sf CoreLean.SFBounds.Gp_second_bw_sf
#assert_standard_axioms CoreLean.SFBounds.Gp_second_bwfw_sf CoreLean.SFBounds.Gp_second_fw_sf CoreLean.SFBounds.Gp_second_sf CoreLean.SFBounds.Gs_bounds_sf CoreLean.SFBounds.Gs_fw_sf CoreLean.SFBounds.Gs_holder_Dbw_sf CoreLean.SFBounds.Gs_holder_fw_sf CoreLean.SFBounds.Gs_holder_second_bw_sf
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_second_bwfw_sf CoreLean.SFBounds.Gs_holder_second_fw_sf CoreLean.SFBounds.Gs_holder_sf CoreLean.SFBounds.Gs_interchange_sf CoreLean.SFBounds.Gs_l2_bw_sf CoreLean.SFBounds.Gs_l2_dual_bwfw_sf CoreLean.SFBounds.Gs_l2_dual_fwbw_sf CoreLean.SFBounds.Gs_l2_dual_fwfw_sf
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_dual_sf CoreLean.SFBounds.Gs_l2_second_bw_sf CoreLean.SFBounds.Gs_l2_second_sf CoreLean.SFBounds.Gs_l2_sf CoreLean.SFBounds.Gs_lap_sf CoreLean.SFBounds.Gs_second_bw_sf CoreLean.SFBounds.Gs_second_bwfw_sf CoreLean.SFBounds.Gs_second_fw_sf
#assert_standard_axioms CoreLean.SFBounds.Mop_pos_sf CoreLean.SFBounds.PR_analyticAt_sf CoreLean.SFBounds.Ps_Dstar_sf CoreLean.SFBounds.Ps_gradient_sf CoreLean.SFBounds.Ps_kernel_sf CoreLean.SFBounds.TU_pos_sf CoreLean.SFBounds.blockInv_kernel_sf CoreLean.SFBounds.ops_exist_sf
#assert_standard_axioms CoreLean.SFBounds.cov0_sf CoreLean.SFBounds.cov1_sf CoreLean.SFBounds.ops_exist_torus CoreLean.SFBounds.AlphaConds_congr CoreLean.SFBounds.null_vanish CoreLean.SFBounds.Pop_dir_le CoreLean.SFBounds.vector_lower_dir CoreLean.SFBounds.ScalarHyp.conj_U_dir
#assert_standard_axioms CoreLean.SFBounds.ScalarHyp.decay_U_comp_dir CoreLean.SFBounds.localEqn_G_dir CoreLean.SFBounds.H1_of_decay_dir CoreLean.SFBounds.ScalarHyp.hFu_G_dir CoreLean.SFBounds.VecHypD.sfbHyp_dir CoreLean.SFBounds.VecHypD.values_dir CoreLean.SFBounds.VecHypD.gradient_dir CoreLean.SFBounds.vecHyp_dir
#assert_standard_axioms CoreLean.SFBounds.piB_univ CoreLean.SFBounds.GsD_univ CoreLean.SFBounds.PsD_univ CoreLean.SFBounds.PsD_eq CoreLean.SFBounds.GsD_eq CoreLean.SFBounds.ops_bridge_dir CoreLean.SFBounds.Gp_values_dir CoreLean.SFBounds.Gp_gradient_dir
#assert_standard_axioms CoreLean.SFBounds.Gp_Dstar_dir CoreLean.SFBounds.Gp_lap_dir CoreLean.SFBounds.Ps_kernel_dir CoreLean.SFBounds.Ps_gradient_dir CoreLean.SFBounds.Ps_Dstar_dir CoreLean.SFBounds.Gp_Dbw_dir CoreLean.SFBounds.Gp_grad_dir CoreLean.SFBounds.Gp_holder_Dbw_dir
#assert_standard_axioms CoreLean.SFBounds.Gp_holder_Dstar_dir CoreLean.SFBounds.Gp_holder_fw_dir CoreLean.SFBounds.Gp_holder_grad_dir CoreLean.SFBounds.Gp_holder_second_dir CoreLean.SFBounds.Gp_holder_second_bw_dir CoreLean.SFBounds.Gp_holder_second_fw_dir CoreLean.SFBounds.Gp_holder_second_bwfw_dir CoreLean.SFBounds.Gp_l2_bw_dir
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_dual_bwfw_dir CoreLean.SFBounds.Gp_l2_dual_fwbw_dir CoreLean.SFBounds.Gp_l2_dual_fwfw_dir CoreLean.SFBounds.Gp_l2_dual_dir CoreLean.SFBounds.Gp_l2_fw_bw_dir CoreLean.SFBounds.Gp_l2_fw_dir CoreLean.SFBounds.Gp_l2_second_bw_dir CoreLean.SFBounds.Gp_l2_second_dir
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_dir CoreLean.SFBounds.Gp_second_dir CoreLean.SFBounds.Gp_second_bw_dir CoreLean.SFBounds.Gp_second_fw_dir CoreLean.SFBounds.Gp_second_bwfw_dir CoreLean.SFBounds.Gs_decay_dir CoreLean.SFBounds.Gs_values_of_dir CoreLean.SFBounds.Gs_gradient_of_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_Dbw_of_dir CoreLean.SFBounds.Gs_Dfw_src_of_dir CoreLean.SFBounds.Gs_second_of_dir CoreLean.SFBounds.Gs_holder_transfer_dir CoreLean.SFBounds.Gs_holder_transfer_val_dir CoreLean.SFBounds.Gs_holder_transfer_bw_dir CoreLean.SFBounds.Gs_l2_of_dir CoreLean.SFBounds.Gs_l2_second_of_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_second_bw_of_dir CoreLean.SFBounds.Gs_l2_bw_of_dir CoreLean.SFBounds.Gs_fw_one_of_dir CoreLean.SFBounds.Gs_fw_of_dir CoreLean.SFBounds.Gs_bounds_dir CoreLean.SFBounds.Gs_fw_dir CoreLean.SFBounds.Gs_holder_Dbw_dir CoreLean.SFBounds.Gs_holder_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_fw_dir CoreLean.SFBounds.Gs_holder_second_bw_dir CoreLean.SFBounds.Gs_holder_second_bwfw_dir CoreLean.SFBounds.Gs_holder_second_fw_dir CoreLean.SFBounds.Gs_interchange_dir CoreLean.SFBounds.Gs_l2_bw_dir CoreLean.SFBounds.Gs_l2_second_bw_dir CoreLean.SFBounds.Gs_l2_second_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_dir CoreLean.SFBounds.Gs_second_dir CoreLean.SFBounds.Gs_second_bw_dir CoreLean.SFBounds.Gs_second_fw_dir CoreLean.SFBounds.Gs_second_bwfw_dir CoreLean.SFBounds.Gp_exists_dir CoreLean.SFBounds.DeltaAD_ckern_eq CoreLean.SFBounds.Gs_exists_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_symm_of_dir CoreLean.SFBounds.blockInvD_apply CoreLean.SFBounds.blockInv_kernel_dir CoreLean.SFBounds.Gs_l2_dual_of_dir CoreLean.SFBounds.Gs_l2_dual_fwbw_of_dir CoreLean.SFBounds.Gs_l2_dual_fwfw_of_dir CoreLean.SFBounds.Gs_l2_dual_bwfw_of_dir CoreLean.SFBounds.Gs_l2_dual_dir
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_dual_fwbw_dir CoreLean.SFBounds.Gs_l2_dual_fwfw_dir CoreLean.SFBounds.Gs_l2_dual_bwfw_dir CoreLean.SFBounds.VecHypD.lap_dir CoreLean.SFBounds.Gs_lap_of_dir CoreLean.SFBounds.Gs_lap_dir CoreLean.SFBounds.DeltaP_pos_dir CoreLean.SFBounds.Gp_pos_dir
#assert_standard_axioms CoreLean.SFBounds.Gp_analyticAt_dir CoreLean.SFBounds.PR_analyticAt_dir CoreLean.SFBounds.DeltaA_analyticAt_dir CoreLean.SFBounds.Gs_analyticAt_dir CoreLean.SFBounds.ops_exist_dir CoreLean.SFBounds.TU_pair_im_dir CoreLean.SFBounds.TU_pos_dir CoreLean.SFBounds.DeltaA_Gs_pos_dir
#assert_standard_axioms CoreLean.SFBounds.Mop_pos_dir CoreLean.SFBounds.cov0_dir CoreLean.SFBounds.cov1_dir CoreLean.SFBounds.blockInvD_gauge_loc CoreLean.SFBounds.GsD_gauge_loc CoreLean.SFBounds.DeltaA_Gs_pos_sfD CoreLean.SFBounds.DeltaA_analyticAt_sfD CoreLean.SFBounds.DeltaP_pos_sfD
#assert_standard_axioms CoreLean.SFBounds.Gp_Dbw_sfD CoreLean.SFBounds.Gp_Dstar_sfD CoreLean.SFBounds.Gp_analyticAt_sfD CoreLean.SFBounds.Gp_grad_sfD CoreLean.SFBounds.Gp_gradient_sfD CoreLean.SFBounds.Gp_holder_Dbw_sfD CoreLean.SFBounds.Gp_holder_Dstar_sfD CoreLean.SFBounds.Gp_holder_fw_sfD
#assert_standard_axioms CoreLean.SFBounds.Gp_holder_grad_sfD CoreLean.SFBounds.Gp_holder_second_bw_sfD CoreLean.SFBounds.Gp_holder_second_bwfw_sfD CoreLean.SFBounds.Gp_holder_second_fw_sfD CoreLean.SFBounds.Gp_holder_second_sfD CoreLean.SFBounds.Gp_l2_bw_sfD CoreLean.SFBounds.Gp_l2_dual_bwfw_sfD CoreLean.SFBounds.Gp_l2_dual_fwbw_sfD
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_dual_fwfw_sfD CoreLean.SFBounds.Gp_l2_dual_sfD CoreLean.SFBounds.Gp_l2_fw_bw_sfD CoreLean.SFBounds.Gp_l2_fw_sfD CoreLean.SFBounds.Gp_l2_second_bw_sfD CoreLean.SFBounds.Gp_l2_second_sfD CoreLean.SFBounds.Gp_l2_sfD CoreLean.SFBounds.Gp_lap_sfD
#assert_standard_axioms CoreLean.SFBounds.Gp_pos_sfD CoreLean.SFBounds.Gp_second_bw_sfD CoreLean.SFBounds.Gp_second_bwfw_sfD CoreLean.SFBounds.Gp_second_fw_sfD CoreLean.SFBounds.Gp_second_sfD CoreLean.SFBounds.Gp_values_sfD CoreLean.SFBounds.Gs_analyticAt_sfD CoreLean.SFBounds.Gs_bounds_sfD
#assert_standard_axioms CoreLean.SFBounds.Gs_fw_sfD CoreLean.SFBounds.Gs_holder_Dbw_sfD CoreLean.SFBounds.Gs_holder_fw_sfD CoreLean.SFBounds.Gs_holder_second_bw_sfD CoreLean.SFBounds.Gs_holder_second_bwfw_sfD CoreLean.SFBounds.Gs_holder_second_fw_sfD CoreLean.SFBounds.Gs_holder_sfD CoreLean.SFBounds.Gs_interchange_sfD
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_bw_sfD CoreLean.SFBounds.Gs_l2_dual_bwfw_sfD CoreLean.SFBounds.Gs_l2_dual_fwbw_sfD CoreLean.SFBounds.Gs_l2_dual_fwfw_sfD CoreLean.SFBounds.Gs_l2_dual_sfD CoreLean.SFBounds.Gs_l2_second_bw_sfD CoreLean.SFBounds.Gs_l2_second_sfD CoreLean.SFBounds.Gs_l2_sfD
#assert_standard_axioms CoreLean.SFBounds.Gs_lap_sfD CoreLean.SFBounds.Gs_second_bw_sfD CoreLean.SFBounds.Gs_second_bwfw_sfD CoreLean.SFBounds.Gs_second_fw_sfD CoreLean.SFBounds.Mop_pos_sfD CoreLean.SFBounds.PR_analyticAt_sfD CoreLean.SFBounds.Ps_Dstar_sfD CoreLean.SFBounds.Ps_gradient_sfD
#assert_standard_axioms CoreLean.SFBounds.Ps_kernel_sfD CoreLean.SFBounds.TU_pos_sfD CoreLean.SFBounds.blockInv_kernel_sfD CoreLean.SFBounds.ops_exist_sfD CoreLean.SFBounds.cov0_sfD CoreLean.SFBounds.cov1_sfD CoreLean.SFBounds.ScalarHyp.toDir CoreLean.SFBounds.DeltaA_Gs_pos_sfL
#assert_standard_axioms CoreLean.SFBounds.DeltaA_analyticAt_sfL CoreLean.SFBounds.DeltaP_pos_sfL CoreLean.SFBounds.Gp_Dbw_sfL CoreLean.SFBounds.Gp_Dstar_sfL CoreLean.SFBounds.Gp_analyticAt_sfL CoreLean.SFBounds.Gp_grad_sfL CoreLean.SFBounds.Gp_gradient_sfL CoreLean.SFBounds.Gp_holder_Dbw_sfL
#assert_standard_axioms CoreLean.SFBounds.Gp_holder_Dstar_sfL CoreLean.SFBounds.Gp_holder_fw_sfL CoreLean.SFBounds.Gp_holder_grad_sfL CoreLean.SFBounds.Gp_holder_second_bw_sfL CoreLean.SFBounds.Gp_holder_second_bwfw_sfL CoreLean.SFBounds.Gp_holder_second_fw_sfL CoreLean.SFBounds.Gp_holder_second_sfL CoreLean.SFBounds.Gp_l2_bw_sfL
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_dual_bwfw_sfL CoreLean.SFBounds.Gp_l2_dual_fwbw_sfL CoreLean.SFBounds.Gp_l2_dual_fwfw_sfL CoreLean.SFBounds.Gp_l2_dual_sfL CoreLean.SFBounds.Gp_l2_fw_bw_sfL CoreLean.SFBounds.Gp_l2_fw_sfL CoreLean.SFBounds.Gp_l2_second_bw_sfL CoreLean.SFBounds.Gp_l2_second_sfL
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_sfL CoreLean.SFBounds.Gp_lap_sfL CoreLean.SFBounds.Gp_pos_sfL CoreLean.SFBounds.Gp_second_bw_sfL CoreLean.SFBounds.Gp_second_bwfw_sfL CoreLean.SFBounds.Gp_second_fw_sfL CoreLean.SFBounds.Gp_second_sfL CoreLean.SFBounds.Gp_values_sfL
#assert_standard_axioms CoreLean.SFBounds.Gs_analyticAt_sfL CoreLean.SFBounds.Gs_bounds_sfL CoreLean.SFBounds.Gs_fw_sfL CoreLean.SFBounds.Gs_holder_Dbw_sfL CoreLean.SFBounds.Gs_holder_fw_sfL CoreLean.SFBounds.Gs_holder_second_bw_sfL CoreLean.SFBounds.Gs_holder_second_bwfw_sfL CoreLean.SFBounds.Gs_holder_second_fw_sfL
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_sfL CoreLean.SFBounds.Gs_interchange_sfL CoreLean.SFBounds.Gs_l2_bw_sfL CoreLean.SFBounds.Gs_l2_dual_bwfw_sfL CoreLean.SFBounds.Gs_l2_dual_fwbw_sfL CoreLean.SFBounds.Gs_l2_dual_fwfw_sfL CoreLean.SFBounds.Gs_l2_dual_sfL CoreLean.SFBounds.Gs_l2_second_bw_sfL
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_second_sfL CoreLean.SFBounds.Gs_l2_sfL CoreLean.SFBounds.Gs_lap_sfL CoreLean.SFBounds.Gs_second_bw_sfL CoreLean.SFBounds.Gs_second_bwfw_sfL CoreLean.SFBounds.Gs_second_fw_sfL CoreLean.SFBounds.Mop_pos_sfL CoreLean.SFBounds.PR_analyticAt_sfL
#assert_standard_axioms CoreLean.SFBounds.Ps_Dstar_sfL CoreLean.SFBounds.Ps_gradient_sfL CoreLean.SFBounds.Ps_kernel_sfL CoreLean.SFBounds.TU_pos_sfL CoreLean.SFBounds.blockInv_kernel_sfL CoreLean.SFBounds.ops_exist_sfL CoreLean.SFBounds.cov0_sfL CoreLean.SFBounds.cov1_sfL
#assert_standard_axioms CoreLean.SFBounds.regField_truncD CoreLean.SFBounds.WideDom.hwide CoreLean.SFBounds.cov2_dir CoreLean.SFBounds.cov2_sfD CoreLean.SFBounds.cov2_sfL CoreLean.SFBounds.holderNorm_gauge_unitary CoreLean.SFBounds.hs2_Ad_unitary CoreLean.SFBounds.DsUc_gauge
#assert_standard_axioms CoreLean.SFBounds.ckern_conj_isUnit CoreLean.SFBounds.pairB_Ad CoreLean.SFBounds.Ad_mem_lie_iff CoreLean.SFBounds.DeltaA_Gs_pos_sfG CoreLean.SFBounds.DeltaP_pos_sfG CoreLean.SFBounds.Gp_Dbw_sfG CoreLean.SFBounds.Gp_Dstar_sfG CoreLean.SFBounds.Gp_grad_sfG
#assert_standard_axioms CoreLean.SFBounds.Gp_gradient_sfG CoreLean.SFBounds.Gp_holder_Dbw_sfG CoreLean.SFBounds.Gp_holder_Dstar_sfG CoreLean.SFBounds.Gp_holder_fw_sfG CoreLean.SFBounds.Gp_holder_grad_sfG CoreLean.SFBounds.Gp_holder_second_bw_sfG CoreLean.SFBounds.Gp_holder_second_bwfw_sfG CoreLean.SFBounds.Gp_holder_second_fw_sfG
#assert_standard_axioms CoreLean.SFBounds.Gp_holder_second_sfG CoreLean.SFBounds.Gp_l2_bw_sfG CoreLean.SFBounds.Gp_l2_dual_bwfw_sfG CoreLean.SFBounds.Gp_l2_dual_fwbw_sfG CoreLean.SFBounds.Gp_l2_dual_fwfw_sfG CoreLean.SFBounds.Gp_l2_dual_sfG CoreLean.SFBounds.Gp_l2_fw_bw_sfG CoreLean.SFBounds.Gp_l2_fw_sfG
#assert_standard_axioms CoreLean.SFBounds.Gp_l2_second_bw_sfG CoreLean.SFBounds.Gp_l2_second_sfG CoreLean.SFBounds.Gp_l2_sfG CoreLean.SFBounds.Gp_lap_sfG CoreLean.SFBounds.Gp_pos_sfG CoreLean.SFBounds.Gp_second_bw_sfG CoreLean.SFBounds.Gp_second_bwfw_sfG CoreLean.SFBounds.Gp_second_fw_sfG
#assert_standard_axioms CoreLean.SFBounds.Gp_second_sfG CoreLean.SFBounds.Gp_values_sfG CoreLean.SFBounds.Gs_bounds_sfG CoreLean.SFBounds.Gs_fw_sfG CoreLean.SFBounds.Gs_holder_Dbw_sfG CoreLean.SFBounds.Gs_holder_fw_sfG CoreLean.SFBounds.Gs_holder_second_bw_sfG CoreLean.SFBounds.Gs_holder_second_bwfw_sfG
#assert_standard_axioms CoreLean.SFBounds.Gs_holder_second_fw_sfG CoreLean.SFBounds.Gs_holder_sfG CoreLean.SFBounds.Gs_interchange_sfG CoreLean.SFBounds.Gs_l2_bw_sfG CoreLean.SFBounds.Gs_l2_dual_bwfw_sfG CoreLean.SFBounds.Gs_l2_dual_fwbw_sfG CoreLean.SFBounds.Gs_l2_dual_fwfw_sfG CoreLean.SFBounds.Gs_l2_dual_sfG
#assert_standard_axioms CoreLean.SFBounds.Gs_l2_second_bw_sfG CoreLean.SFBounds.Gs_l2_second_sfG CoreLean.SFBounds.Gs_l2_sfG CoreLean.SFBounds.Gs_lap_sfG CoreLean.SFBounds.Gs_second_bw_sfG CoreLean.SFBounds.Gs_second_bwfw_sfG CoreLean.SFBounds.Gs_second_fw_sfG CoreLean.SFBounds.Mop_pos_sfG
#assert_standard_axioms CoreLean.SFBounds.Ps_Dstar_sfG CoreLean.SFBounds.Ps_gradient_sfG CoreLean.SFBounds.Ps_kernel_sfG CoreLean.SFBounds.blockInv_kernel_sfG CoreLean.SFBounds.ops_exist_sfG CoreLean.SFBounds.Gp_analyticAt_sfG CoreLean.SFBounds.PR_analyticAt_sfG CoreLean.SFBounds.DeltaA_analyticAt_sfG
#assert_standard_axioms CoreLean.SFBounds.Gs_analyticAt_sfG CoreLean.SFBounds.regField_nhds CoreLean.SFLocality.Mpow_local CoreLean.SFLocality.Qcomp_local CoreLean.SFLocality.Qpcomp_local CoreLean.SFLocality.trans_local CoreLean.SFBounds.memD_detB CoreLean.SFBounds.memD_QB
#assert_standard_axioms CoreLean.SFBounds.coneB_QB CoreLean.SFBounds.coneP_detB CoreLean.SFBounds.Qpseq_local' CoreLean.SFBounds.Qseq_local' CoreLean.SFBounds.DeltaP_local CoreLean.SFBounds.Gp_local CoreLean.SFBounds.blockInvD_local CoreLean.SFBounds.PsD_local
#assert_standard_axioms CoreLean.SFBounds.RsD_local CoreLean.SFBounds.hess_local CoreLean.SFBounds.DeltaAD_local CoreLean.SFBounds.GsD_local CoreLean.SFBounds.ops_local CoreLean.SFBounds.ops_truncD CoreLean.WalkBridge.dT_eq CoreLean.WalkBridge.toDomains
#assert_standard_axioms CoreLean.WalkBridge.hW_sum CoreLean.WalkBridge.hW_lip CoreLean.WalkBridge.card_le_48 CoreLean.WalkLocal.LocalSpec.toSeqDom CoreLean.WalkLocal.mem_cellUnion CoreLean.WalkLocal.LocalSpec.sep_bound CoreLean.WalkLocal.cubeSpec CoreLean.WalkLocal.fine_ne_half
#assert_standard_axioms CoreLean.WalkLocal.own_cell_subset CoreLean.WalkLocal.near_mem_prev CoreLean.WalkLocal.near_not_mem_succ2 CoreLean.WalkLocal.agree CoreLean.WalkLocal.sc_local_eq CoreLean.WalkLocal.Wf_local_eq CoreLean.WalkLocal.Ncon_congr CoreLean.WalkLocal.DeltaS_local_eq
#assert_standard_axioms CoreLean.WalkLocal.hDG_eq CoreLean.WalkLocal.isWalkCube_of_InD CoreLean.WalkLocal.hloc_cube CoreLean.SFBounds.hK_sfL CoreLean.SFBounds.DeltaS_gauge_comm CoreLean.SFBounds.hK_sfG CoreLean.SFBounds.DeltaP_local_piD CoreLean.SFBounds.DeltaS_local_piD
#assert_standard_axioms CoreLean.SFBounds.Gp'_local CoreLean.SFBounds.ckern_local CoreLean.SFBounds.cinv_conj CoreLean.SFBounds.Gp'_gauge CoreLean.SFBounds.fine_ops_sfG CoreLean.WalkLocal.rho_zero_ge CoreLean.WalkLocal.cubeDir_wide CoreLean.WalkLocal.small_field_B
#assert_standard_axioms CoreLean.WalkLocal.sum_sp_le CoreLean.WalkLocal.rho_zero_add_le CoreLean.WalkLocal.near_mem_tcube CoreLean.WalkLocal.layer_le CoreLean.WalkLocal.regB CoreLean.WalkLocal.cube_fine_ops CoreLean.WalkLocal.Lap_comm CoreLean.WalkLocal.Ncon_comm
#assert_standard_axioms CoreLean.WalkLocal.DeltaS_comm CoreLean.WalkLocal.norm_avg_le CoreLean.WalkLocal.DeltaS_comm_bound CoreLean.WalkLocal.hpu_periodic CoreLean.WalkLocal.lift_add_unit CoreLean.WalkLocal.hW_add_unit CoreLean.WalkLocal.hW_sub_unit CoreLean.WalkLocal.hW_first
#assert_standard_axioms CoreLean.WalkLocal.hW_second CoreLean.WalkLocal.scale_mono CoreLean.WalkLocal.wdist_mono CoreLean.WalkLocal.Ωl_subset CoreLean.WalkLocal.dF_cube_ge CoreLean.WalkLocal.aseq_le_one CoreLean.WalkLocal.bc_of_mem_blk CoreLean.WalkLocal.factor_site
#assert_standard_axioms CoreLean.WalkLocal.sum_blkPart CoreLean.WalkLocal.commE_sum CoreLean.WalkLocal.factor_frame CoreLean.WalkLocal.commE_local CoreLean.WalkLocal.commE_piD CoreLean.WalkLocal.commE_gauge CoreLean.WalkLocal.factor_U CoreLean.WalkLocal.sc_le_of_near
#assert_standard_axioms CoreLean.WalkLocal.dinf_blk_mates CoreLean.WalkLocal.near_of_ptsQ CoreLean.WalkLocal.sum_conv CoreLean.WalkLocal.factor_S CoreLean.WalkLocal.consts_nonneg CoreLean.WalkLocal.commE_vanish CoreLean.WalkLocal.Kfac_le CoreLean.WalkLocal.nrmB_le
#assert_standard_axioms CoreLean.WalkLocal.nrmB_le_of CoreLean.WalkLocal.norm_le_nrmB CoreLean.WalkLocal.norm_le_of_nrmB CoreLean.WalkLocal.nrmB_sum_le CoreLean.WalkLocal.Efac_apply CoreLean.WalkLocal.Efac_vanish CoreLean.WalkLocal.InD_of_ptsQ CoreLean.WalkLocal.sum_ptsQ_eq
#assert_standard_axioms CoreLean.WalkLocal.GC_apply CoreLean.WalkLocal.Efac_bound CoreLean.WalkLocal.Ffac_bound CoreLean.WalkLocal.values_frame CoreLean.WalkLocal.Ffac_vanish CoreLean.WalkLocal.card_near_le CoreLean.WalkLocal.card_ptsB_le CoreLean.WalkLocal.hpart_inst
#assert_standard_axioms CoreLean.WalkLocal.hloc_inst CoreLean.WalkLocal.hsum_inst CoreLean.WalkLocal.walks_Gp CoreLean.WalkLocal.Cw_c1_congr CoreLean.WalkLocal.exists_mw CoreLean.WalkLocal.Cw_mono CoreLean.WalkLocal.walks_Gp_M CoreLean.Blocks.DomSeq.wide_class_lift20
#assert_standard_axioms CoreLean.WalkLocal.site_of_walkCube CoreLean.WalkLocal.proj_liftZ CoreLean.WalkLocal.vma_add_of CoreLean.WalkLocal.liftZ_add_unit CoreLean.WalkLocal.norm_site_sub_half CoreLean.WalkLocal.cubeC_eq CoreLean.WalkLocal.mem_tcube_iff CoreLean.WalkLocal.cubeC0_aligned
#assert_standard_axioms CoreLean.WalkLocal.lift_bond CoreLean.WalkLocal.wide_bnd1 CoreLean.WalkLocal.wide_bnd2 CoreLean.WalkLocal.walk_small CoreLean.WalkLocal.SmallOn.mono CoreLean.WalkLocal.tcube_mono CoreLean.WalkLocal.walks_wide CoreLean.CompressedInverse.cinv_one
#assert_standard_axioms CoreLean.WalkLocal.Gp'_univ CoreLean.WalkLocal.inverse_toCLM_apply CoreLean.WalkLocal.Gp_walks CoreLean.SFBounds.VBchain_mem CoreLean.SFBounds.Wf_mem_Gc_wide CoreLean.WalkLocal.Gp_walks_wide CoreLean.WalkLocal.values_shift CoreLean.WalkLocal.DF_fw
#assert_standard_axioms CoreLean.WalkLocal.FD_bw CoreLean.WalkLocal.LapF CoreLean.WalkLocal.frame_sum CoreLean.WalkLocal.units_i_one CoreLean.WalkLocal.units_i_lap CoreLean.WalkLocal.cube_fine_ops_U CoreLean.WalkLocal.Lap_gauge_at CoreLean.WalkLocal.units_i_gauge
#assert_standard_axioms CoreLean.WalkLocal.S_level CoreLean.WalkLocal.units_i_S CoreLean.WalkLocal.Cu1_le CoreLean.WalkLocal.Cu2_le CoreLean.WalkLocal.DF_vanish CoreLean.WalkLocal.DFfac_bound CoreLean.WalkLocal.walks_Gp_D CoreLean.WalkLocal.L2_F
#assert_standard_axioms CoreLean.WalkLocal.L2_DF_fw CoreLean.WalkLocal.l2_sum_le CoreLean.WalkLocal.L2_Ncomm CoreLean.WalkLocal.L2_E CoreLean.WalkLocal.S_level_L2 CoreLean.WalkLocal.ptsQ_scale CoreLean.WalkLocal.ptsQ_T CoreLean.WalkLocal.E_gauge_hs
#assert_standard_axioms CoreLean.WalkLocal.units_iv_F CoreLean.WalkLocal.units_iv_E CoreLean.WalkLocal.walks_Gp_L2 CoreLean.WalkLocal.units_iv_DF CoreLean.WalkLocal.walks_Gp_L2_D CoreLean.WalkLocal.l2_shift CoreLean.WalkLocal.l2_shift_src CoreLean.WalkLocal.l2_sub_le
#assert_standard_axioms CoreLean.WalkLocal.L2_FD_fw CoreLean.WalkLocal.shift_ref_neg CoreLean.WalkLocal.l2_bw_one CoreLean.WalkLocal.l2_shift_neg CoreLean.WalkLocal.l2_shift_src_neg CoreLean.WalkLocal.L2_FD_bw CoreLean.SFBounds.SFBHyp.wnorm_M CoreLean.WalkLocal.Dd_hmul
#assert_standard_axioms CoreLean.WalkLocal.Dd_add CoreLean.WalkLocal.hm1_sh CoreLean.WalkLocal.fr_vals CoreLean.WalkLocal.fr_grad CoreLean.WalkLocal.fr_second CoreLean.WalkLocal.L2_DDF CoreLean.WalkLocal.P0_hmul CoreLean.WalkLocal.P0_Dd
#assert_standard_axioms CoreLean.WalkLocal.L2_FDD CoreLean.WalkLocal.hmul_Dd CoreLean.WalkLocal.Dd_sub CoreLean.WalkLocal.Dbw_as_Ds1 CoreLean.WalkLocal.fr_tilde CoreLean.WalkLocal.fr_GD CoreLean.WalkLocal.fr_Gsh CoreLean.WalkLocal.l2_Tsh
#assert_standard_axioms CoreLean.WalkLocal.L2_DF CoreLean.WalkLocal.L2_DFD CoreLean.WalkLocal.L2_commE_abs CoreLean.WalkLocal.L2_ED CoreLean.WalkLocal.P0_commE CoreLean.WalkLocal.L2_Ep CoreLean.WalksG.chain_step CoreLean.WalksG.chain_apply_last
#assert_standard_axioms CoreLean.WalksG.walk_bound_last CoreLean.WalkLocal.S_level_L2g CoreLean.WalkLocal.bc_mem_ptsQ_of_near CoreLean.WalksG.Kw_nonneg' CoreLean.WalksG.chain_stepw CoreLean.WalksG.exp_shift_le CoreLean.WalksG.chain_apply_lastw CoreLean.WalksG.walk_bound_lastw
#assert_standard_axioms CoreLean.WalkLocal.Dd_congr_at CoreLean.WalkLocal.dinf_sh_le CoreLean.WalkLocal.units_iv_DFbw CoreLean.WalkLocal.units_iv_FDfw CoreLean.WalkLocal.units_iv_FDbw CoreLean.WalkLocal.units_iv_DFb CoreLean.WalkLocal.units_iv_FDb CoreLean.WalkLocal.walks_Gp_L2_Db
#assert_standard_axioms CoreLean.WalkLocal.DdL_apply CoreLean.WalkLocal.Dd_gauge_at CoreLean.WalkLocal.AdInv_Dd CoreLean.WalkLocal.gauge_DFD CoreLean.WalkLocal.units_iv_DFD CoreLean.WalkLocal.units_iv_ED CoreLean.WalksG.applyE_comp_last CoreLean.WalkLocal.pow_sc_le_dF
#assert_standard_axioms CoreLean.WalkLocal.logL_div_le CoreLean.WalkLocal.walks_Gp_L2_DD CoreLean.WalkLocal.walks_Gp_L2_DD0 CoreLean.WalksG.applyE_append CoreLean.WalksG.B_Kp CoreLean.WalksG.B_Ffac CoreLean.WalksG.B_Efac CoreLean.WalksG.B_applyE
#assert_standard_axioms CoreLean.WalksG.B_walkTerm CoreLean.WalksG.IsLow_of_nonpos CoreLean.WalkLocal.P0_AdL0 CoreLean.WalkLocal.P0_block_le CoreLean.WalkLocal.GC_symm CoreLean.WalkLocal.walks_GpT_L2_D CoreLean.WalkLocal.ptsQ_sub_ptsQ2 CoreLean.WalkLocal.near_of_ptsQ2
#assert_standard_axioms CoreLean.WalkLocal.ptsQ2_scale CoreLean.WalkLocal.ptsQ2_T CoreLean.WalkLocal.ptsQ2_nbr_mem_cubeD CoreLean.WalkLocal.ptsQ2_mem_cubeD CoreLean.WalkLocal.mem_ptsB2 CoreLean.WalkLocal.ptsB_sub_ptsB2 CoreLean.WalkLocal.hW_zero_of_not_ptsB2 CoreLean.WalksG.walk_bound_out
#assert_standard_axioms CoreLean.WalkLocal.norm_vsh_le CoreLean.WalkLocal.lift_sh CoreLean.WalkLocal.hW_sh CoreLean.WalkLocal.hW_sh2 CoreLean.WalkLocal.hW_second_sh CoreLean.WalkLocal.gauge_DDF CoreLean.WalkLocal.DDF_zero CoreLean.WalkLocal.units_iv_DDF
#assert_standard_axioms CoreLean.WalkLocal.InD_of_ptsQ2 CoreLean.WalkLocal.walks_Gp_L2_DDr CoreLean.WalkLocal.walks_GpT_L2_DD CoreLean.Transports.holderNorm_smul_le CoreLean.Transports.isPath_chain CoreLean.Transports.pend_eq_endpt CoreLean.Transports.expMul_triv CoreLean.Transports.regA_of_regField
#assert_standard_axioms CoreLean.Transports.cfgX_transport CoreLean.Transports.gauge_transport CoreLean.Transports.holderNorm_scale_le CoreLean.Transports.holderNorm_cmp CoreLean.Transports.telescope_le CoreLean.WalkLocal.holderNorm_add_le' CoreLean.WalkLocal.d1_add_add CoreLean.WalkLocal.le_mul_rpow_div
#assert_standard_axioms CoreLean.WalkLocal.holder_DF CoreLean.WalkLocal.holder_vi_triv CoreLean.WalkLocal.normX_cube CoreLean.WalkLocal.step_v CoreLean.WalkLocal.holder_DF2 CoreLean.Transports.pend_mem_plus CoreLean.Transports.holderNorm_cmp_end CoreLean.WalkLocal.tilde_mem_cubeD
#assert_standard_axioms CoreLean.WalkLocal.S_level_H CoreLean.LipSteps.cd_step CoreLean.LipSteps.d1_step CoreLean.LipSteps.lip_of_steps CoreLean.WalkLocal.holder_DF2' CoreLean.WalkLocal.Cu1_mono CoreLean.WalkLocal.val_gauge_of_near CoreLean.WalkLocal.units_ii_DF_S
#assert_standard_axioms CoreLean.WalkLocal.QV_nonneg CoreLean.WalkLocal.holder_src CoreLean.WalkLocal.holder_FD CoreLean.WalkLocal.sup_shift CoreLean.WalkLocal.units_ii_assemble CoreLean.WalkLocal.units_ii_FD_S CoreLean.WalkLocal.Ncomm_supp_bd CoreLean.WalkLocal.commE_split
#assert_standard_axioms CoreLean.WalkLocal.holder_Ep CoreLean.WalkLocal.ptsQ_of_near_h CoreLean.WalkLocal.commE_S_far CoreLean.WalkLocal.commE_T_far CoreLean.WalkLocal.commE_transfer CoreLean.WalkLocal.QS_nonneg CoreLean.WalkLocal.sup_src CoreLean.WalkLocal.sup_Ep
#assert_standard_axioms CoreLean.WalkLocal.blkPart_P CoreLean.WalkLocal.S_level_HP CoreLean.WalkLocal.S_level_VP CoreLean.WalkLocal.commE_T_zero_off CoreLean.WalkLocal.units_ii_assembleP CoreLean.WalkLocal.conv_Ep CoreLean.WalksG.walk_bound_phi CoreLean.WalksG.walk_bound_phi_last
#assert_standard_axioms CoreLean.WalkLocal.commE_sub CoreLean.WalkLocal.units_ii_Ep_S CoreLean.WalkLocal.QDF_le CoreLean.WalkLocal.Cu1_two_le CoreLean.WalkLocal.HDFfac_bound CoreLean.WalkLocal.walks_Gp_H_D CoreLean.WalkLocal.FD_vanish CoreLean.WalkLocal.FDfac_bound
#assert_standard_axioms CoreLean.WalkLocal.units_i_Ep_S CoreLean.WalksG.walk_bound_phi_lastw CoreLean.WalkLocal.QV_mul CoreLean.WalkLocal.QS_mul CoreLean.WalkLocal.Epfac_apply CoreLean.WalkLocal.Ep_vanish CoreLean.WalkLocal.EpFac_bound CoreLean.WalksG.applyE_append_last
#assert_standard_axioms CoreLean.WalksG.lastCube_append CoreLean.WalkLocal.hsum_inst38 CoreLean.WalkLocal.r1_716_le CoreLean.WalkLocal.walks_GpT_D CoreLean.WalkLocal.HEpfac_bound CoreLean.WalkLocal.walks_GpT_H CoreLean.WalkLocal.HFDfac_bound CoreLean.Transports.exists_shortest
#assert_standard_axioms CoreLean.WalkLocal.sec_div CoreLean.WalkLocal.sec_fw CoreLean.WalkLocal.near_src CoreLean.WalkLocal.sec_v1 CoreLean.WalkLocal.near_vals CoreLean.WalkLocal.near_grad CoreLean.WalkLocal.near_Dstar CoreLean.WalkLocal.mu_bounds
#assert_standard_axioms CoreLean.WalkLocal.hmul_mod CoreLean.WalkLocal.sup_DFD CoreLean.WalkLocal.commE_site_u CoreLean.WalkLocal.sup_EDp CoreLean.WalkLocal.near_src_gen CoreLean.WalkLocal.M0_le CoreLean.WalkLocal.hol_blk_val CoreLean.WalkLocal.hol_blk_valD
#assert_standard_axioms CoreLean.WalkLocal.hol_blk_grad CoreLean.WalkLocal.hol_near_val CoreLean.WalkLocal.hol_near_grad CoreLean.WalkLocal.hol_near_Dstar CoreLean.WalkLocal.KS_nonneg CoreLean.WalkLocal.hol_sec_piece CoreLean.WalkLocal.hol_sec_v1 CoreLean.WalkLocal.cut1_mod
#assert_standard_axioms CoreLean.WalkLocal.cut2_mod CoreLean.WalkLocal.holder_DFD CoreLean.Transports.mod_of_holder CoreLean.Transports.holderNorm_cmp_end2 CoreLean.WalkLocal.near_of_ptsQt CoreLean.WalkLocal.ptsQt_T CoreLean.WalkLocal.ptsQt_cubeD CoreLean.WalkLocal.hmulD_zero_of_not_ptsQt
#assert_standard_axioms CoreLean.WalkLocal.hmulDd_gauge CoreLean.WalkLocal.units_iii_DFD_S CoreLean.WalkLocal.units_iii_EDp_S CoreLean.WalksG.FBound_weight CoreLean.WalksG.IsLow_append CoreLean.WalksG.walk_bound_last1 CoreLean.WalkLocal.KDV1_le CoreLean.WalkLocal.ptsQt_scale
#assert_standard_axioms CoreLean.WalkLocal.Ffac_of_hmul_zero CoreLean.WalkLocal.Efac_of_hmul_zero CoreLean.WalkLocal.DDF_fac CoreLean.WalkLocal.EDF_fac CoreLean.WalksG.applyE_snoc CoreLean.WalkLocal.walks_Gp_DD CoreLean.WalkLocal.walks_Gp_DD0 CoreLean.WalkLocal.units_iii_HDFD_S
#assert_standard_axioms CoreLean.WalksG.walk_bound_phi_last1 CoreLean.WalkLocal.ball_facts CoreLean.WalkLocal.holder_DFD2 CoreLean.WalkLocal.HDFD2_le CoreLean.WalkLocal.HDFD_fac CoreLean.WalkLocal.walks_Gp_H_DD CoreLean.WalkLocal.walks_Gp_H_DD0 CoreLean.WalksG.nrm_tsum_le
#assert_standard_axioms CoreLean.WalksG.G0_kernel CoreLean.WalksG.inverse_kernel CoreLean.WalkLocal.nrmB_add_le CoreLean.WalkLocal.nrmB_neg CoreLean.WalkLocal.Gp_ker CoreLean.WalkLocal.domain_diff_ii CoreLean.WalkLocal.Zq_zero_near CoreLean.BlockCalc.zpow_ratio_le
#assert_standard_axioms CoreLean.BlockCalc.BB_comp CoreLean.SFBounds.Wf_bounds_wide CoreLean.WalkLocal.ncon_norm_le CoreLean.WalkLocal.lap_norm_le_of_zero CoreLean.WalkLocal.Zq_in CoreLean.WalkLocal.Zq_out CoreLean.WalkLocal.sc_cube_le CoreLean.WalkLocal.sc_cube_zero_bdry
#assert_standard_axioms CoreLean.WalkLocal.Zq_bound CoreLean.WalkLocal.dist_le_dist1 CoreLean.WalkLocal.dF_far_cube CoreLean.WalkLocal.exp_chain_far CoreLean.WalkLocal.diff_value_of CoreLean.WalkLocal.dist_blk_le CoreLean.WalkLocal.local_value CoreLean.SFBounds.region_scale_gen
#assert_standard_axioms CoreLean.SFBounds.Wlev_bounds_wide CoreLean.WalksG.AG0_kernel CoreLean.WalksG.inverse_kernel_op CoreLean.WalkLocal.Gp_ker_D CoreLean.WalkLocal.WfT_eq_Wlev CoreLean.WalkLocal.WfT_bounds_of CoreLean.WalkLocal.diff_value_op_of CoreLean.GroupMean.norm_Ad_le
#assert_standard_axioms CoreLean.WalkLocal.norm_expU_le CoreLean.WalkLocal.Ad_bond_le CoreLean.WalkLocal.d1_add_unit_le CoreLean.WalkLocal.d1_sub_unit_le CoreLean.WalkLocal.dF_nbr_le CoreLean.WalkLocal.dF_bcT_le CoreLean.WalkLocal.blk_near_cubeD CoreLean.WalkLocal.domain_diff_iii_val
#assert_standard_axioms CoreLean.WalkLocal.domain_diff_iii_D CoreLean.WalkLocal.local_value_D CoreLean.WalkLocal.blk_nbr_cubeD CoreLean.WalkLocal.Dd_zero_out CoreLean.WalkLocal.domain_diff_iii_Dsrc CoreLean.WalkLocal.local_value_T CoreLean.WalkLocal.sc_cube_le_succ CoreLean.WalkLocal.local_value_sq
#assert_standard_axioms CoreLean.WalkLocal.chain_pow_bound CoreLean.WalkLocal.domain_diff_iii_sq CoreLean.WalkLocal.sc_near_eq CoreLean.WalkLocal.avgW_local_eq CoreLean.WalkLocal.QpStar_h_local CoreLean.WalkLocal.chiC_hW CoreLean.WalkIdentities.first_remainder_block_cube' CoreLean.WalkIdentities.first_remainder_block'
#assert_standard_axioms CoreLean.WalkLocal.truncD_lieC CoreLean.WalkLocal.local_C_kernel CoreLean.WalkIdentities.first_remainder_block_cube_E CoreLean.WalkIdentities.first_remainder_block_E CoreLean.WalkLocal.hW_zero_of_not_InD CoreLean.WalkLocal.chiq_hq CoreLean.WalkLocal.hpart_End CoreLean.WalkLocal.detB_near_iff
#assert_standard_axioms CoreLean.WalkLocal.BD_near CoreLean.WalkLocal.hX_cube CoreLean.WalkLocal.extB_RpL CoreLean.WalkLocal.hY_cube CoreLean.WalkLocal.hq_zero CoreLean.WalkLocal.first_remainder_block_fine CoreLean.WalkIdentities.corner_identity CoreLean.WalkIdentities.corner_series
#assert_standard_axioms CoreLean.WalkIdentities.corner_inverse_spec CoreLean.WalkLocal.avgW_norm_le CoreLean.WalkLocal.QpStar_nrmB_le CoreLean.BlockCalc.BB_diag_left CoreLean.BlockCalc.BB_diag_right CoreLean.BlockCalc.BB_mono CoreLean.WalkLocal.aB_up CoreLean.WalkLocal.aB_dn
#assert_standard_axioms CoreLean.WalkLocal.X_BB CoreLean.BlockCalc.BB_comp_far CoreLean.WalkLocal.sum_BPtT_le CoreLean.WalkLocal.hCh_kernel CoreLean.WalkLocal.XgD_eq CoreLean.WalkLocal.X_kernel CoreLean.BlockCalc.BB_rate_mono CoreLean.WalkLocal.dF_far_near
#assert_standard_axioms CoreLean.WalkLocal.hCh_kernel_pts CoreLean.WalkLocal.RC_far CoreLean.BlockCalc.BB_comp_on CoreLean.BlockCalc.BBon_rate_mono CoreLean.WalkLocal.RC_mid_on CoreLean.WalkLocal.RC_mid CoreLean.WalkLocal.cubeT_Ω_empty CoreLean.WalkLocal.hW_lip_dT
#assert_standard_axioms CoreLean.WalkLocal.XqD_eq CoreLean.WalkLocal.Xq_kernel CoreLean.WalkLocal.mul_exp_le CoreLean.WalkLocal.comm_kernel_T CoreLean.WalkLocal.Cq_kernel_T CoreLean.WalkLocal.comm_apply CoreLean.WalkLocal.sum_BpT_le CoreLean.WalkLocal.RC_comm
#assert_standard_axioms CoreLean.BlockCalc.BB_out_univ CoreLean.BlockCalc.BB_add CoreLean.BlockCalc.BB_sum_count CoreLean.WalkLocal.nrmD_EB_le CoreLean.WalkLocal.RCterm_eq CoreLean.WalkLocal.RC_term_E CoreLean.WalkLocal.RC_E_total CoreLean.WalksG.series_kernel
#assert_standard_axioms CoreLean.WalkLocal.EB_idem CoreLean.WalkLocal.EB_XgD CoreLean.WalkLocal.EB_hCh CoreLean.WalkLocal.EB_C0 CoreLean.WalkLocal.norm_le_of_detB CoreLean.WalkLocal.C0_kernel CoreLean.WalkLocal.block_inverse_walk CoreLean.WalkLocal.regOn_of_reg
#assert_standard_axioms CoreLean.WalkLocal.local_ckern_unit

-- lem:parameter-continuity, cor:block-form-dirichlet, thm:walks
#assert_standard_axioms CoreLean.ParameterContinuity.parameter_continuity_of_identity CoreLean.ParameterContinuity.parameter_continuity
#assert_standard_axioms CoreLean.BlockFormDirichlet.block_form_dirichlet_of_test_field CoreLean.BlockFormDirichletGeom.layer_bond_support
#assert_standard_axioms CoreLean.BlockFormDirichlet.block_form_dirichlet_lattice
#assert_standard_axioms CoreLean.BlockFormDirichletGeom.layer_blocks_in_dirichlet
#assert_standard_axioms CoreLean.BlockFormDirichlet.dirichlet_projection_idem CoreLean.BlockFormDirichlet.dirichlet_projection_bounds CoreLean.BlockFormDirichlet.lattice_energy_decomposition
#assert_standard_axioms CoreLean.BlockFormDirichlet.compressed_transpose_mem_lie CoreLean.BlockFormDirichlet.block_solution_mem_lie
#assert_standard_axioms CoreLean.BlockFormDirichlet.retained_of_scale_pos CoreLean.BlockFormDirichlet.extendLayerData_zero CoreLean.BlockFormDirichlet.extendLayerData_mem_lie CoreLean.BlockFormDirichlet.extendLayerData_weight
#assert_standard_axioms CoreLean.BlockFormDirichlet.test_correction_supported CoreLean.BlockFormDirichlet.test_field_supported CoreLean.BlockFormDirichlet.test_field_compressed CoreLean.BlockFormDirichlet.lattice_energy_of_test_field_bounds
#assert_standard_axioms CoreLean.BlockFormDirichlet.extendLayerData_pair CoreLean.BlockFormDirichlet.transported_bump_test_field
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.coefficient_le CoreLean.BlockFormDirichlet.LayerBump.coefficient_diff CoreLean.BlockFormDirichlet.LayerBump.coefficient_support_pos CoreLean.BlockFormDirichlet.LayerBump.coefficient_zero_outside
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.coefficient_count CoreLean.BlockFormDirichlet.LayerBump.difference_coefficient_count CoreLean.BlockFormDirichlet.LayerBump.transportPath_shortest
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.field_dirichlet CoreLean.BlockFormDirichlet.LayerBump.field_weighted_bound
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.bumpSupport_card CoreLean.BlockFormDirichlet.LayerBump.forward_strip
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.displacement_bound CoreLean.BlockFormDirichlet.LayerBump.displacement_add_unit
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.transport_strip_hs CoreLean.BlockFormDirichlet.LayerBump.transport_strip_small
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.gradientTerm_bound CoreLean.BlockFormDirichlet.LayerBump.field_gradient_bound
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.coefficient_average_same_scale
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.averagedBump_support CoreLean.BlockFormDirichlet.LayerBump.averagedBump_two_raises_zero
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.raisingError_sq_zero CoreLean.BlockFormDirichlet.LayerBump.averagedField_decomposition
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.raisingEntry_bound CoreLean.BlockFormDirichlet.LayerBump.correctedField_average
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.correctedData_supported
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.raising_center_coarse
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.raisingRow_card CoreLean.BlockFormDirichlet.LayerBump.raisingColumn_card
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.raisingError_weighted_bound
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.sameScaleError_apply CoreLean.BlockFormDirichlet.LayerBump.sameScaleEntry_scale_zero
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.sameScaleRow_card CoreLean.BlockFormDirichlet.LayerBump.sameScaleColumn_card
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.sameScaleError_weighted_bound CoreLean.BlockFormDirichlet.LayerBump.sameScaleEntry_gauge
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.Qat_diff_le_of_local CoreLean.BlockFormDirichlet.LayerBump.Qat_diff_le_of_box_logs
#assert_standard_axioms CoreLean.SFBounds.QGood1_of_region CoreLean.BlockFormDirichlet.LayerBump.Qseq_gauge_of_box_logs
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.transportPath_Ad_sub_le CoreLean.BlockFormDirichlet.LayerBump.sameScaleEntry_bound_of_gauge_logs
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.Xc_subset_rowBox CoreLean.BlockFormDirichlet.LayerBump.rowBox_mem_dirichlet
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.transportPath_in_rowBox CoreLean.BlockFormDirichlet.LayerBump.rowBox_gauge_logs
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.sameScaleEntry_bound_of_plaquettes CoreLean.BlockFormDirichlet.LayerBump.sameScaleError_weighted_of_plaquettes
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.Qat_norm_le_of_plaquettes CoreLean.BlockFormDirichlet.LayerBump.correctedField_estimates_of_plaquettes
#assert_standard_axioms CoreLean.SFBounds.QGoodLie_of_region CoreLean.BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes
#assert_standard_axioms CoreLean.WalkBridge.hWDir_sum CoreLean.WalkBridge.hCDir_partition
#assert_standard_axioms CoreLean.WalkBridge.inD_of_inDdir CoreLean.WalkBridge.hWDir_support CoreLean.WalkBridge.hWDir_lip
#assert_standard_axioms CoreLean.WalksG.first_remainder_compressed CoreLean.WalksG.scalar_cinv_series_compressed
#assert_standard_axioms CoreLean.WalkBridge.scalar_first_remainder_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.scalar_first_remainder_cubes CoreLean.WalkLocal.scalar_series_cubes
#assert_standard_axioms CoreLean.WalkLocal.dir_cutoff_second CoreLean.WalkLocal.factor_dirichlet CoreLean.WalkLocal.scalar_remainder_cubes_norm_lt_one
#assert_standard_axioms CoreLean.WalkLocal.scalar_remainder_cubes_profile CoreLean.WalkLocal.clipped_frame_values CoreLean.WalkLocal.clipped_frame_block_values CoreLean.WalkLocal.clipped_scalar_first_factor CoreLean.WalkLocal.scalar_first_approx_profile
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_green_profile CoreLean.WalkLocal.block_scalar_green_value_le CoreLean.WalkLocal.clipped_block_green_values CoreLean.WalkLocal.block_scalar_green_profile
#assert_standard_axioms CoreLean.WalkLocal.cube_first_layer_subset CoreLean.WalkLocal.clipped_scalar_frame_of_small_on CoreLean.WalkLocal.scalar_dirichlet_remainder_of_small_on
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_series_of_wide
#assert_standard_axioms CoreLean.WalkLocal.walk_gridCell CoreLean.WalkLocal.site_of_walk_gridCell CoreLean.WalkLocal.walk_small_on_region
#assert_standard_axioms CoreLean.WalkLocal.site_of_dirichlet_walkCube CoreLean.WalkLocal.dirichlet_walk_box_subset
#assert_standard_axioms CoreLean.WalkLocal.clipped_scalar_frame_of_agree CoreLean.WalkLocal.scalar_dirichlet_remainder_of_agree CoreLean.WalkLocal.scalar_dirichlet_series_of_wide_on
#assert_standard_axioms CoreLean.WalkLocal.regCovField_truncD CoreLean.WalkLocal.scalar_dirichlet_series_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_data_of_agree CoreLean.WalkLocal.dirichlet_vector_partition
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_block_vector_units
#assert_standard_axioms CoreLean.WalkLocal.first_remainder_vec_dirichlet CoreLean.WalkLocal.vector_series_cubes
#assert_standard_axioms CoreLean.WalkLocal.piF1_nested CoreLean.WalkLocal.Ds1L_piF1_fixed CoreLean.WalkLocal.As_sub_Delta_retained
#assert_standard_axioms CoreLean.WalkLocal.vectorCubeProjectionPart_active CoreLean.WalkLocal.vector_factor_dirichlet CoreLean.WalkLocal.vector_factor_transposed_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.dir_cutoff_signed_first CoreLean.WalkLocal.dir_cutoff_signed_second CoreLean.WalkLocal.dir_cutoff_weighted_variation
#assert_standard_axioms CoreLean.WalkLocal.walk_cutoff_diff_dF CoreLean.WalkLocal.walk_cutoff_weighted_variation
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_estimates_of_agree CoreLean.WalkLocal.clipped_cube_projection_gradient
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_l2_of_agree
#assert_standard_axioms CoreLean.WalkGSeries.sum_blocks_on_output CoreLean.WalkGSeries.remainder_L2_of_transpose_output
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_factor_vanish CoreLean.WalkLocal.vector_dirichlet_transpose_vanish CoreLean.WalkLocal.vector_remainder_compressed_norm_lt_one
#assert_standard_axioms CoreLean.WalkLocal.blockOnSites_mul CoreLean.WalkLocal.blockSiteCorner_apply CoreLean.WalkLocal.blockSiteCorner_idem CoreLean.WalkLocal.blockSiteCorner_hmul
#assert_standard_axioms CoreLean.WalkLocal.blockSiteOp_transport CoreLean.WalkLocal.blockSiteCorner_inverse CoreLean.WalkLocal.blockSiteOp_inverse
#assert_standard_axioms CoreLean.WalkLocal.block_data_clip_near_iff CoreLean.WalkLocal.blockDirichlet_partition CoreLean.WalkLocal.first_remainder_block_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.block_inverse_of_site_corner CoreLean.WalkLocal.block_inverse_dirichlet_series
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_block_kernel CoreLean.WalkLocal.blockDirichlet_first_approx_entry
#assert_standard_axioms CoreLean.WalkLocal.block_scalar_defect_vanish CoreLean.WalkLocal.block_green_clip_difference CoreLean.WalkLocal.block_site_projection_formula CoreLean.WalkLocal.projection_difference_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.block_scalar_defect_vanish_near CoreLean.WalkLocal.block_scalar_defect_apply CoreLean.WalkLocal.block_scalar_defect_profile CoreLean.WalkLocal.block_green_clip_quantitative CoreLean.WalkLocal.clipped_green_values_at_given_distance
#assert_standard_axioms CoreLean.WalkLocal.dir_cutoff_first CoreLean.WalkLocal.clipped_scalar_cube_profile CoreLean.WalkLocal.scalar_dirichlet_green_profile_of_first_approx
#assert_standard_axioms CoreLean.WalkLocal.scalarGradientCoeff CoreLean.WalkLocal.scalarFirstGradientCoeff CoreLean.WalkLocal.scalarFirstGradientCoeff_nonneg CoreLean.WalkLocal.clipped_scalar_first_factor_Dfw CoreLean.WalkLocal.scalar_first_approx_Dfw_profile CoreLean.WalkLocal.scalar_dirichlet_green_gradient_profile
#assert_standard_axioms CoreLean.WalkLocal.block_scalar_green_Dfw_le CoreLean.WalkLocal.block_scalar_green_gradient_profile CoreLean.WalkLocal.block_scalar_clip_defect_profile CoreLean.WalkLocal.block_green_clip_gradient_quantitative
#assert_standard_axioms CoreLean.WalkLocal.scalar_kernel_of_block_values CoreLean.WalkLocal.block_green_clip_square_identity CoreLean.WalkLocal.block_scalar_green_kernel CoreLean.WalkLocal.clipped_block_green_square_profile CoreLean.WalkLocal.block_green_clip_square_quantitative
#assert_standard_axioms CoreLean.WalkLocal.scalar_kernel_of_block_values_order CoreLean.WalkLocal.block_scalar_green_gradient_kernel
#assert_standard_axioms CoreLean.WalkLocal.block_dirichlet_projection_forward_bound
#assert_standard_axioms CoreLean.WalkLocal.clipped_block_green_Dbw_values CoreLean.WalkLocal.clipped_green_Dbw_profile_at_given_distance CoreLean.WalkLocal.block_green_clip_Dbw_quantitative
#assert_standard_axioms CoreLean.WalkLocal.dirichlet_cube_of_source_stencil CoreLean.WalkLocal.scalarSourceGradientCoeff CoreLean.WalkLocal.block_scalar_green_Dbw_kernel CoreLean.WalkLocal.block_dirichlet_projection_Dfw_Dbw_bound
#assert_standard_axioms CoreLean.WalkLocal.block_green_clip_Dfw_inner_values CoreLean.WalkLocal.block_dirichlet_projection_first_term_bound
#assert_standard_axioms CoreLean.WalkLocal.clipped_green_Dfw_inner_values CoreLean.WalkLocal.block_green_clip_Dbw_inner_values CoreLean.WalkLocal.block_inverse_clip_inner_bound
#assert_standard_axioms CoreLean.WalkLocal.block_dirichlet_projection_middle_terms_bound CoreLean.WalkLocal.block_dirichlet_projection_middle_terms_of_scalar_comparison
#assert_standard_axioms CoreLean.WalkLocal.projectionNearF CoreLean.WalkLocal.projectionNearF_distance CoreLean.WalkLocal.ptsB_subset_projectionNearF CoreLean.WalkLocal.block_dirichlet_projection_outside_bound
#assert_standard_axioms CoreLean.WalkLocal.projection_exterior_chain_bound CoreLean.WalkLocal.projectionExteriorCoeff CoreLean.WalkLocal.projection_exterior_with_averages CoreLean.WalkLocal.block_dirichlet_projection_exterior_terms_bound
#assert_standard_axioms CoreLean.WalkLocal.block_dirichlet_projection_sum_five_terms CoreLean.WalkLocal.block_dirichlet_projection_difference_bound
#assert_standard_axioms CoreLean.WalkLocal.D0L_scalar_Ds1L_component CoreLean.WalkLocal.BB_vector_of_mixed_scalar CoreLean.WalkLocal.vector_dirichlet_projection_difference_BB
#assert_standard_axioms CoreLean.WalkLocal.clipped_order_minus_two_outside_bound CoreLean.WalkLocal.block_dirichlet_projection_difference_all_outputs
#assert_standard_axioms CoreLean.WalkLocal.dir_cutoff_block_mem CoreLean.WalkLocal.vectorCubeGreen_active CoreLean.WalkLocal.vector_cutoff_green_block_profile CoreLean.WalkLocal.vector_cutoff_green_BB
#assert_standard_axioms CoreLean.WalkLocal.vector_projection_difference_contribution_bound CoreLean.WalkLocal.vector_projection_difference_all_outputs_bound
#assert_standard_axioms CoreLean.WalkLocal.vector_transposed_projection_difference_bound CoreLean.WalkLocal.vector_transposed_projection_exterior_bound CoreLean.WalkLocal.vector_factor_transposed_exterior CoreLean.WalkLocal.vector_factor_transposed_terms
#assert_standard_axioms CoreLean.WalkLocal.projectionDifferenceConstant_nonneg CoreLean.WalkLocal.projectionDifferenceCoeff_le_inverse_size CoreLean.WalkLocal.projectionDifferenceConstant_congr
#assert_standard_axioms CoreLean.WalkLocal.block_dirichlet_projection_difference_uniform CoreLean.WalkLocal.vector_transposed_interior_projection_bound
#assert_standard_axioms CoreLean.WalkLocal.vector_projection_cutoff_commutator_site CoreLean.WalkLocal.vector_dirichlet_local_projection_commutator_bound
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_transposed_projection_commutator CoreLean.WalkLocal.vector_dirichlet_transposed_projection_commutator_bound CoreLean.WalkLocal.vector_dirichlet_transposed_projection_commutator_inner
#assert_standard_axioms CoreLean.WalkLocal.vectorDirichletDP_zero CoreLean.WalkLocal.vector_dirichlet_projection_commutator_zero_far CoreLean.WalkLocal.vector_dirichlet_projection_commutator_global
#assert_standard_axioms CoreLean.WalkLocal.vector_projection_difference_uniform_forward CoreLean.WalkLocal.vector_dirichletDP_BB_of_scalar CoreLean.WalkLocal.vector_BB_zero_single
#assert_standard_axioms CoreLean.WalkLocal.projected_vector_dirichlet_factor_bound CoreLean.WalkLocal.vector_dirichlet_contraction_and_series CoreLean.WalkLocal.vector_dirichlet_curvature_for_cube CoreLean.WalkLocal.exists_vector_dirichlet_contraction_size
#assert_standard_axioms CoreLean.WalkLocal.HL_pairForm1_symm CoreLean.WalkLocal.Asop_pairForm1_symm CoreLean.WalkLocal.vectorDirichletDP_pairForm1_symm
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_factors_adjoint CoreLean.WalkLocal.vector_dirichlet_factor_families_adjoint CoreLean.WalkLocal.vector_dirichlet_remainder_bounds
#assert_standard_axioms CoreLean.WalkLocal.projected_vector_dirichlet_transposed_factor_bound
#assert_standard_axioms CoreLean.WalkLocal.vector_transposed_projection_difference_of_BB CoreLean.WalkLocal.vector_dirichlet_transposed_remainder_of_factors
#assert_standard_axioms CoreLean.WalkLocal.vectorDfw_apply CoreLean.WalkLocal.vector_cutoff_green_Dfw_single CoreLean.WalkLocal.vector_dirichlet_first_approx_Dfw_single CoreLean.WalkLocal.vector_dirichlet_first_approx_Dfw_weighted
#assert_standard_axioms CoreLean.WalkLocal.vector_operator_weighted_profile CoreLean.WalkLocal.vector_dirichlet_green_Dfw_weighted CoreLean.WalkLocal.vectorDbw_apply CoreLean.WalkLocal.vector_dirichlet_green_Dbw_weighted
#assert_standard_axioms CoreLean.WalkLocal.vector_Dfw_weighted_series_norm CoreLean.WalkLocal.vector_Dbw_weighted_series_norm
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_series_left
#assert_standard_axioms CoreLean.WalkLocal.vector_cutoff_green_source_Dbw CoreLean.WalkLocal.vector_dirichlet_first_approx_source_Dbw
#assert_standard_axioms CoreLean.WalkLocal.vector_mixed_cutoff_split
#assert_standard_axioms CoreLean.WalkLocal.ClippedVectorL2Kernel.single CoreLean.WalkLocal.clipped_vector_mixed_cutoff_l2
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_mixed_cutoff_l2_of_summability CoreLean.WalkLocal.vector_dirichlet_factor_mixed_l2 CoreLean.WalkLocal.vector_dirichlet_factor_mixed_l2_original CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_l2
#assert_standard_axioms CoreLean.WalkLocal.constraint_cutoff_comm_row CoreLean.WalkLocal.constraint_cutoff_comm_pair CoreLean.WalkLocal.constraint_cutoff_comm_block_l2 CoreLean.WalkLocal.constraint_cutoff_comm_zero_far CoreLean.WalkLocal.constraint_cutoff_comm_block_profile_l2 CoreLean.WalkLocal.vector_dirichlet_constraint_comm_l2
#assert_standard_axioms CoreLean.WalkLocal.laplacian_cutoff_comm_l2 CoreLean.WalkLocal.laplacian_cutoff_comm_profile_l2 CoreLean.WalkLocal.vector_dirichlet_laplacian_comm_l2
#assert_standard_axioms CoreLean.WalkLocal.n2_translated_block_profile_le CoreLean.WalkLocal.curvature_cutoff_comm_l2 CoreLean.WalkLocal.curvature_cutoff_comm_profile_l2 CoreLean.WalkLocal.vector_dirichlet_curvature_comm_l2 CoreLean.WalkLocal.elliptic_cutoff_comm_decomp CoreLean.WalkLocal.vector_dirichlet_elliptic_comm_l2
#assert_standard_axioms CoreLean.WalkLocal.cutoff_divergence_profile_l2 CoreLean.WalkLocal.vector_dirichlet_cutoff_divergence_support CoreLean.WalkLocal.vector_dirichlet_cutoff_divergence_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_BB_pair_block_l2 CoreLean.WalkLocal.vector_dirichlet_projection_difference_block_l2 CoreLean.WalkLocal.vector_dirichlet_projection_difference_profile_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_BB_pair_profile_l2 CoreLean.WalkLocal.projection_cutoff_comm_BB CoreLean.WalkLocal.projection_cutoff_comm_block_l2 CoreLean.WalkLocal.vector_dirichlet_local_projection_comm_l2 CoreLean.WalkLocal.vector_cube_inverse_spacing_profile_original CoreLean.WalkLocal.vector_dirichlet_projection_commutator_original_l2
#assert_standard_axioms CoreLean.WalkLocal.clipped_order_minus_two_exterior_source_bound CoreLean.WalkLocal.block_dirichlet_projection_difference_bilateral CoreLean.WalkLocal.vector_dirichlet_projection_difference_all_blocks_l2
#assert_standard_axioms CoreLean.WalkLocal.n2_restr_piF1_le CoreLean.WalkLocal.vector_dirichlet_factor_block_l2_of_terms CoreLean.WalkLocal.vector_dirichlet_factor_input_pi CoreLean.WalkLocal.vector_dirichlet_cutoff_source_Dbw_zero_off CoreLean.WalkLocal.vector_dirichlet_remainder_source_Dbw_l2_of_factors
#assert_standard_axioms CoreLean.WalkLocal.n2_smul CoreLean.WalkLocal.n2_Tsh_false_le CoreLean.WalkLocal.vector_cube_spacing_profile_original CoreLean.WalkLocal.clipped_vector_cutoff_source_l2 CoreLean.WalkLocal.vector_dirichlet_local_source_l2 CoreLean.WalkLocal.vector_dirichlet_local_source_original_profiles_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_remainder_source_Dbw_l2
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_forward_cutoff_l2 CoreLean.WalkLocal.vector_dirichlet_factor_Dfw_l2_original CoreLean.WalkLocal.vector_dirichlet_first_approx_Dfw_l2 CoreLean.WalkLocal.vector_dirichlet_first_approx_Dfw_l2_profile
#assert_standard_axioms CoreLean.WalkLocal.vector_operator_l2_inverse_spacing_profile CoreLean.WalkLocal.vector_remainder_pow_l2_inverse_spacing_profile CoreLean.WalkLocal.continuous_n2_restr CoreLean.WalkLocal.vector_remainder_neumann_l2_inverse_spacing_profile CoreLean.WalkLocal.vector_dirichlet_green_mixed_l2_of_remainder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_remainder_block_l2 CoreLean.WalkLocal.vector_dirichlet_green_mixed_l2_of_factors CoreLean.WalkLocal.vector_dirichlet_green_mixed_l2
#assert_standard_axioms CoreLean.WalkLocal.vectorDfw_eq_Dbw_shift CoreLean.WalkLocal.n2_Tsh_true_le CoreLean.WalkLocal.vector_operator_forward_source_l2 CoreLean.WalkLocal.vector_operator_backward_output_l2 CoreLean.WalkLocal.vector_mixed_l2_signed
#assert_standard_axioms CoreLean.WalkLocal.Dfw_Dfw_frame_hs_le CoreLean.WalkLocal.clipped_cube_vector_second_l2_of_agree CoreLean.WalkLocal.clipped_vector_second_cutoff_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_factor_Dfw_Dfw_l2_original CoreLean.WalkLocal.card_ptsB2_le CoreLean.WalkLocal.vector_dirichlet_first_approx_Dfw_Dfw_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_operator_l2_profile CoreLean.WalkLocal.vector_remainder_neumann_l2_profile CoreLean.WalkLocal.vector_dirichlet_green_Dfw_Dfw_l2_of_remainder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_remainder_contracting_rows CoreLean.WalkLocal.vector_dirichlet_green_Dfw_Dfw_l2_of_factors CoreLean.WalkLocal.signedDiff_signedDiff_frame_hs_le
#assert_standard_axioms CoreLean.WalkLocal.vectorSignedDiff_apply CoreLean.WalkLocal.clipped_cube_vector_signed_second_l2_of_agree
#assert_standard_axioms CoreLean.WalkLocal.vectorSignedDiff_scale CoreLean.WalkLocal.clipped_vector_forward_gradient_row CoreLean.WalkLocal.clipped_vector_backward_gradient_row CoreLean.WalkLocal.clipped_vector_signed_gradient_row
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_signed_second_cutoff_l2 CoreLean.WalkLocal.vector_dirichlet_factor_signed_second_l2_original CoreLean.WalkLocal.vector_dirichlet_first_approx_signed_second_l2
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_signed_second_l2_of_remainder CoreLean.WalkLocal.vector_dirichlet_green_signed_second_l2_of_factors
#assert_standard_axioms CoreLean.WalkLocal.vector_second_source_l2_of_symmetric CoreLean.WalkLocal.vector_dirichlet_green_signed_second_source_l2_of_factors
#assert_standard_axioms CoreLean.WalkLocal.stencil_block_copy CoreLean.WalkLocal.vector_first_source_l2_of_symmetric CoreLean.WalkLocal.vector_dirichlet_green_gradient_l2_of_remainder CoreLean.WalkLocal.vector_dirichlet_green_source_gradient_l2_of_remainder
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_value_row_l2 CoreLean.WalkLocal.vector_dirichlet_factor_value_l2 CoreLean.WalkLocal.vector_dirichlet_first_approx_value_l2 CoreLean.WalkLocal.vector_dirichlet_first_approx_value_l2_profile CoreLean.WalkLocal.vector_dirichlet_green_value_l2_of_remainder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_value_single CoreLean.WalkLocal.vector_dirichlet_first_approx_value_weighted CoreLean.WalkLocal.vector_dirichlet_green_value_weighted
#assert_standard_axioms CoreLean.WalkLocal.vectorBlockTransports_expMul CoreLean.WalkLocal.vector_block_holder_of_weighted_gradient CoreLean.WalkLocal.vector_cutoff_holder_le_of_local
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_value_holder_of_remainder CoreLean.WalkLocal.vector_dirichlet_green_cutoff_value_holder_of_remainder
#assert_standard_axioms CoreLean.WalkLocal.signedDiff_frame_eq CoreLean.WalkLocal.positive_scale_holder_sites_retained CoreLean.WalkLocal.positive_scale_holder_path_retained
#assert_standard_axioms CoreLean.WalkLocal.signed_gradient_holder_frame_positive CoreLean.WalkLocal.vector_holder_pair_scale_zero CoreLean.WalkLocal.signed_gradient_cutoff_holder_frame_positive
#assert_standard_axioms CoreLean.WalkLocal.vector_cutoff_signed_gradient_holder_leibniz CoreLean.WalkLocal.holder_test_mul_of_lipschitz
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_forward_holder_of_agree
#assert_standard_axioms CoreLean.WalkLocal.holder_test_mul_of_lipschitz_on_support CoreLean.WalkLocal.dirichlet_gradient_holder_cutoffs CoreLean.WalkLocal.holderCutoffCube_scales CoreLean.WalkLocal.card_holderCutoffCubes_le
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_holder_value_profile CoreLean.WalkLocal.clipped_vector_forward_cutoff_holder CoreLean.WalkLocal.vector_weighted_holder_of_block_rows
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_gradient_holder CoreLean.WalkLocal.vector_dirichlet_green_gradient_holder_of_remainder CoreLean.WalkLocal.vector_dirichlet_factor_forward_holder CoreLean.WalkLocal.vector_dirichlet_green_forward_holder_of_kernels
#assert_standard_axioms CoreLean.WalkLocal.cutoff_holder_scale_zero_le CoreLean.WalkLocal.vector_dirichlet_green_forward_holder_scale_zero
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_signed_holder_of_agree CoreLean.WalkLocal.clipped_cube_vector_signed_holder_kernel_of_agree CoreLean.WalkLocal.signedHolderGradientShift_nonneg
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_signed_holder_value_profile CoreLean.WalkLocal.clipped_vector_signed_cutoff_holder CoreLean.WalkLocal.vector_dirichlet_first_approx_signed_gradient_holder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_signed_gradient_holder_of_remainder CoreLean.WalkLocal.vector_dirichlet_factor_signed_holder CoreLean.WalkLocal.vector_dirichlet_green_signed_holder_of_kernels CoreLean.WalkLocal.vector_dirichlet_green_backward_holder_scale_zero
#assert_standard_axioms CoreLean.WalkLocal.vector_signed_source_cutoff_leibniz CoreLean.WalkLocal.piF1_signed_source_frame_eq CoreLean.WalkLocal.holderNorm_const_smul_le CoreLean.WalkLocal.cutoff_holder_frame_positive
#assert_standard_axioms CoreLean.WalkLocal.vectorSignedDivergence_single CoreLean.WalkLocal.clipped_cube_vector_signed_source_holder_of_agree
#assert_standard_axioms CoreLean.WalkLocal.vector_signed_source_slope_bound CoreLean.WalkLocal.clipped_vector_value_cutoff_holder_row CoreLean.WalkLocal.vector_signed_source_cutoff_holder_split CoreLean.WalkLocal.vector_weighted_holder_of_order_one_input
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_signed_source_cutoff_holder CoreLean.WalkLocal.clipped_cube_vector_signed_source_holder_kernel_of_agree
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_factor_signed_source_holder CoreLean.WalkLocal.vector_dirichlet_first_approx_signed_source_holder
#assert_standard_axioms CoreLean.WalkLocal.holderNorm_hasSum_le_majorant CoreLean.WalkLocal.vector_holder_left_neumann_of_rows
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_signed_source_profile CoreLean.WalkLocal.vector_dirichlet_green_signed_source_holder_of_rows
#assert_standard_axioms CoreLean.WalkLocal.vector_weighted_holder_of_scaled_input CoreLean.WalkLocal.clipped_vector_holder_inverse_square_input CoreLean.WalkLocal.clipped_vector_transposed_projection_commutator_holder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_factor_value_holder_row CoreLean.WalkLocal.vector_dirichlet_transposed_projection_holder_of_BB CoreLean.WalkLocal.vector_dirichlet_piF1_holder_positive
#assert_standard_axioms CoreLean.WalkLocal.VecUnits.op_iv_DFD CoreLean.WalkLocal.VecUnits.op_iv_DDF CoreLean.WalkLocal.VecUnits.op_iv_FDD
#assert_standard_axioms CoreLean.WalkLocal.vectorBlockSpacing_pos CoreLean.WalkLocal.vector_operator_scaled_profile
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_source_Dbw CoreLean.WalkLocal.vector_dirichlet_green_source_Dfw
#assert_standard_axioms CoreLean.WalkLocal.K_far_of_support CoreLean.WalkLocal.K_near_eq_for_cutoff CoreLean.WalkLocal.clipped_vector_site_profiles
#assert_standard_axioms CoreLean.WalkLocal.elliptic_stencil_scale_distance CoreLean.WalkLocal.elliptic_cutoff_commutator_scaled CoreLean.WalkLocal.vector_dirichlet_elliptic_bound_of_site_profiles CoreLean.WalkLocal.vector_dirichlet_elliptic_bound
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_divergence_site_profile CoreLean.WalkLocal.clipped_vector_backward_source_profile CoreLean.WalkLocal.clipped_vector_backward_source_blocks CoreLean.WalkLocal.clipped_vector_forward_source_blocks
#assert_standard_axioms CoreLean.WalkLocal.vector_elliptic_commutator_divergence CoreLean.WalkLocal.clipped_vector_elliptic_divergence_bound CoreLean.WalkLocal.clipped_vector_elliptic_divergence_single CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_divergence
#assert_standard_axioms CoreLean.WalkLocal.vector_laplacian_divpart_as_backward CoreLean.WalkLocal.Asop_eq_laplacian_add_curvature CoreLean.WalkLocal.Kop_cutoff_commutator CoreLean.WalkLocal.Kop_cutoff_commutator_bound
#assert_standard_axioms CoreLean.WalkLocal.Lap_cutoff_divergence_add_second CoreLean.WalkLocal.vector_elliptic_commutator_divergence_remainder CoreLean.WalkLocal.vector_elliptic_remainder_site CoreLean.WalkLocal.clipped_vector_scaled_source_blocks
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_elliptic_remainder_near CoreLean.WalkLocal.vector_elliptic_remainder_zero_far_source CoreLean.WalkLocal.vector_dirichlet_elliptic_divergence_zero_far CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_single
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_elliptic_source_local CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_bound
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_remainder_profile CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_remainder_holder
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_elliptic_divergence_holder CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_holder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_transfer_holder_test CoreLean.WalkLocal.vector_dirichlet_transposed_elliptic_holder_original
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_transposed_projection_commutator_holder_original CoreLean.WalkLocal.vector_dirichlet_exterior_projection_BB
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_transposed_factor_holder_of_terms CoreLean.WalkLocal.vector_dirichlet_transposed_remainder_holder_of_factors CoreLean.WalkLocal.vector_dirichlet_transposed_remainder_holder_of_kernels
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_transposed_remainder_holder
#assert_standard_axioms CoreLean.WalkLocal.pure_clipped_vector_mixed_holder CoreLean.WalkLocal.clipped_source_modulus_from_holder CoreLean.WalkLocal.holderNorm_dominates_sup_on_block CoreLean.WalkLocal.clipped_cube_vector_mixed_holder_of_agree
#assert_standard_axioms CoreLean.WalkLocal.vector_signed_mixed_cutoff_split CoreLean.WalkLocal.vector_mixed_source_holder_cutoff CoreLean.WalkLocal.clipped_vector_mixed_cutoff_holder CoreLean.WalkLocal.clipped_cube_vector_mixed_holder_kernel_of_agree
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_holder_of_local CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_holder
#assert_standard_axioms CoreLean.WalkLocal.vector_operator_integer_spacing_profile CoreLean.WalkLocal.vector_mixed_holder_right_neumann
#assert_standard_axioms CoreLean.WalkLocal.block_holder_cutoff_peak CoreLean.WalkLocal.clipped_vector_mixed_site_profile CoreLean.WalkLocal.clipped_vector_weighted_site_profiles CoreLean.WalkLocal.clipped_vector_signed_source_site_profiles
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_elliptic_bound_of_site_profiles_local CoreLean.WalkLocal.vector_dirichlet_source_elliptic_bound_of_site_profiles
#assert_standard_axioms CoreLean.WalkLocal.vector_BB_order_minus_two_of_spacing_one CoreLean.WalkLocal.vector_inverse_spacing_decay_cube_transfer
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_source_factor_of_site_profiles CoreLean.WalkLocal.vector_dirichlet_remainder_signed_source_of_factors CoreLean.WalkLocal.vector_dirichlet_remainder_signed_source_profile
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_mixed_holder_of_rows
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_forward_pointwise CoreLean.WalkLocal.vector_signed_pointwise_of_forward CoreLean.WalkLocal.vector_mixed_pointwise_right_neumann
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_green_mixed_pointwise CoreLean.WalkLocal.vector_mixed_holder_scale_zero_of_pointwise
#assert_standard_axioms CoreLean.WalkLocal.walk_mixed_decay_conditions CoreLean.WalkLocal.exists_vector_walk_size_thresholds CoreLean.WalkLocal.walk_spacing_comparison CoreLean.WalkLocal.walk_holder_le_of_le_exponent
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_frame_of_boundary CoreLean.WalkLocal.clipped_vector_kernel_mono CoreLean.WalkLocal.retained_vector_walk_kernel_uniform_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_kernel_and_units_of_boundary CoreLean.WalkLocal.retained_vector_walk_elliptic_data_of_boundary CoreLean.WalkLocal.retained_vector_global_curvature
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_average_transports_of_boundary CoreLean.WalkLocal.retained_scalar_projection_block_data
#assert_standard_axioms CoreLean.WalkLocal.retained_projection_global_block_bound CoreLean.WalkLocal.retained_projection_clipped_block_bound
#assert_standard_axioms CoreLean.WalkLocal.scalarSourceGradientCoeff_le_uniform CoreLean.WalkLocal.projectionGlobalGradientCoeff_le_uniform
#assert_standard_axioms CoreLean.WalkLocal.block_dirichlet_projection_Dfw_Dbw_uniform CoreLean.WalkLocal.clipped_scalar_projection_two_derivative_uniform
#assert_standard_axioms CoreLean.WalkLocal.exists_walk_projection_size_threshold CoreLean.WalkLocal.walk_projection_coefficients_congr
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_projection_difference_bilateral_BB
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_walk_projection_rows
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_projection_bounds CoreLean.WalkLocal.retained_vector_walk_projection_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.exists_mixed_holder_coefficient_bound CoreLean.WalkLocal.exists_block_holder_plateau CoreLean.WalkLocal.block_holder_plateau_cover CoreLean.WalkLocal.block_holder_cutoff_weaken
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_mixed_holder_kernel_all_exponents CoreLean.WalkLocal.clipped_cube_vector_mixed_holder_kernel_uniform
#assert_standard_axioms CoreLean.WalkLocal.clipped_vector_mixed_holder_exponent_gain CoreLean.WalkLocal.clipped_vector_mixed_holder_on_range
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_transports_truncD CoreLean.WalkLocal.retained_vector_walk_mixed_holder_uniform_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.exists_vector_mixed_summation_threshold CoreLean.WalkLocal.vector_dirichlet_remainder_signed_source_profile_uniform CoreLean.WalkLocal.retained_vector_walk_signed_source_remainder
#assert_standard_axioms CoreLean.WalkLocal.vector_projection_forward_comp_of_BB CoreLean.WalkLocal.retained_vector_walk_contraction_and_series
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_signed_holder_kernel_all_exponents CoreLean.WalkLocal.clipped_cube_vector_signed_source_holder_kernel_all_exponents CoreLean.WalkLocal.exists_one_sided_holder_coefficient_bound
#assert_standard_axioms CoreLean.WalkLocal.clipped_cube_vector_signed_gradient_holder_uniform CoreLean.WalkLocal.clipped_cube_vector_signed_source_holder_uniform CoreLean.WalkLocal.retained_vector_walk_one_sided_holder_uniform_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_holder_uniform CoreLean.WalkLocal.retained_vector_walk_mixed_first_approximation CoreLean.WalkLocal.retained_vector_walk_mixed_green_holder
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_first_approx_mixed_forward_pointwise_uniform CoreLean.WalkLocal.retained_vector_walk_mixed_first_pointwise CoreLean.WalkLocal.retained_vector_walk_mixed_green_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_mixed_green_holder_gain CoreLean.WalkLocal.retained_walk_holder_compare_truncD CoreLean.WalkLocal.retained_vector_walk_mixed_green_holder_background
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_value_and_gradient CoreLean.WalkLocal.retained_vector_walk_value_holder_background
#assert_standard_axioms CoreLean.WalkLocal.vector_cutoff_holder_of_geometric_series CoreLean.WalkLocal.block_holder_cutoff_weaken_of_near_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_gradient_holder CoreLean.WalkLocal.retained_vector_walk_gradient_holder_background
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_transposed_factor CoreLean.WalkLocal.retained_vector_walk_transposed_remainder
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_left_series_and_remainder_l2
#assert_standard_axioms CoreLean.WalkLocal.dirichlet_plaquette_curvature_bound_at_site CoreLean.WalkLocal.retained_vector_global_curvature_at_site
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_qat_of_clipped CoreLean.WalkLocal.retained_vector_walk_l2_kernel_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_hs_transport_truncD
#assert_standard_axioms CoreLean.WalkLocal.vector_dirichlet_differentiated_remainder_coeff_mono CoreLean.WalkLocal.retained_vector_walk_mixed_l2_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_second_l2_kernel_of_boundary CoreLean.WalkLocal.retained_vector_walk_pure_second_l2_of_boundary CoreLean.WalkLocal.retained_vector_walk_all_pure_second_l2_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_source_gradient_of_boundary CoreLean.WalkLocal.retained_vector_walk_transposed_remainder_holder CoreLean.WalkLocal.retained_vector_walk_source_holder_of_boundary
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_source_holder_background
#assert_standard_axioms CoreLean.WalkLocal.dirichlet_plaquette_curvature_pair_bound CoreLean.WalkLocal.retained_curvature_observation_cube
#assert_standard_axioms CoreLean.SFBounds.constraint_site_bound_of_averages CoreLean.SFBounds.constraint_weighted_value_profile CoreLean.WalkLocal.vector_curvature_weighted_value_profile
#assert_standard_axioms CoreLean.WalkLocal.vector_BB_order_minus_two_of_spacing_two CoreLean.WalkLocal.retained_vector_laplacian_le CoreLean.WalkLocal.exterior_vector_laplacian_weighted_le CoreLean.WalkLocal.retained_vector_walk_laplacian_of_boundary
#assert_standard_axioms CoreLean.Transports.holderNorm_unitary_scale_upper
#assert_standard_axioms CoreLean.WalkLocal.Qat_dirichlet_bound_of_agree CoreLean.WalkLocal.dirichlet_plaquette_curvature_bound
#assert_standard_axioms CoreLean.WalkLocal.block_middle_source CoreLean.WalkLocal.block_middle_entry
#assert_standard_axioms CoreLean.WalkLocal.blockSiteInverse_corner CoreLean.WalkLocal.block_corner_on_h CoreLean.WalkLocal.blockDirichlet_windowed_inv_entry CoreLean.WalkLocal.block_data_BBon_of_single CoreLean.WalkLocal.block_middle_bound_on CoreLean.WalkLocal.blockDirichlet_windowed_inv_bound CoreLean.WalkLocal.blockDirichlet_middle_remainder_bound
#assert_standard_axioms CoreLean.WalkLocal.blockDirichlet_windowed_inv_fixed CoreLean.WalkLocal.block_site_corner_norm CoreLean.WalkLocal.block_site_kernel_bound CoreLean.WalkLocal.blockDirichlet_far_remainder_bound CoreLean.WalkLocal.blockDirichlet_remainder_norm CoreLean.WalkLocal.blockDirichlet_remainder_contracts CoreLean.WalkLocal.comm_kernel_local
#assert_standard_axioms CoreLean.WalkLocal.hWDir_lip_dT CoreLean.WalkLocal.clipped_block_scalar_green_kernel CoreLean.WalkLocal.block_site_inverse_bound CoreLean.WalkLocal.blockDirichlet_comm_remainder_bound CoreLean.WalkLocal.restrict_single_det
#assert_standard_axioms CoreLean.WalkLocal.dirichletBlockRemainderConstant_congr CoreLean.WalkLocal.exists_dirichlet_block_sizes CoreLean.WalkLocal.blockDirichlet_remainder_contracts_of_size CoreLean.WalkLocal.block_inverse_dirichlet_series_of_cube_smallness
#assert_standard_axioms CoreLean.WalkLocal.dirichlet_regular_ball_of_near CoreLean.WalkLocal.dirichlet_regular_box_of_near CoreLean.WalkLocal.positive_average_region_retained
#assert_standard_axioms CoreLean.Blocks.DomSeq.wide_plaquettes_of_box_coverage CoreLean.WalkLocal.wide_plaquettes_retained
#assert_standard_axioms CoreLean.SFBounds.Wlev_bounds_dirichlet CoreLean.SFBounds.Wf_bounds_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.blockDirichlet_remainder_bound CoreLean.WalkLocal.blockDirichlet_remainder_norm_of_bound CoreLean.WalkLocal.blockDirichlet_remainder_bound_of_terms CoreLean.WalkLocal.blockDirichlet_remainder_bound_of_size CoreLean.WalkLocal.exists_dirichlet_block_sizes_half CoreLean.WalkLocal.dirichletBlockRemainderKernelConstant_nonneg
#assert_standard_axioms CoreLean.WalkLocal.weightedBlockKernel_norm_le CoreLean.WalkLocal.blockDirichlet_first_approx_bound CoreLean.WalkLocal.block_inverse_dirichlet_weighted_series CoreLean.WalkLocal.block_inverse_dirichlet_weighted_of_cube_smallness
#assert_standard_axioms CoreLean.WalkLocal.block_chiq_corner CoreLean.WalkLocal.block_mixed_chi CoreLean.WalkLocal.blockSiteInverse_op CoreLean.WalkLocal.block_inverse_clip_difference CoreLean.WalkLocal.block_inverse_clip_difference_inner CoreLean.WalkLocal.block_inverse_clip_near_bound
#assert_standard_axioms CoreLean.WalkLocal.block_inverse_clip_near_bound_from_kernel CoreLean.WalkLocal.block_inverse_clip_local_far_bound CoreLean.WalkLocal.block_inverse_clip_difference_bound CoreLean.WalkLocal.block_inverse_clip_difference_of_scalar_comparison
#assert_standard_axioms CoreLean.WalkLocal.projection_chain_BB CoreLean.WalkLocal.block_site_projection_chain_bound CoreLean.WalkLocal.Gp_clip_ker_Dfw CoreLean.WalkLocal.Gp_clip_ker_Dbw CoreLean.WalkLocal.clipped_scalar_frame_and_bonds
#assert_standard_axioms CoreLean.WalkLocal.clipped_scalar_green_derivative_bounds CoreLean.WalkLocal.clipped_cube_scalar_derivative_bounds CoreLean.WalkLocal.clipped_scalar_projection_two_derivative_bound
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.correctedField_dirichlet
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.curl_energy_le_gradient CoreLean.BlockFormDirichlet.LayerBump.divergence_energy_le_gradient
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.divergence_mem_lie CoreLean.BlockFormDirichlet.LayerBump.hessian_energy_split
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.curvature_energy_le_weighted CoreLean.BlockFormDirichlet.LayerBump.block_form_dirichlet_from_real_operators
#assert_standard_axioms CoreLean.CompressedInverse.cinv_commutes CoreLean.BlockFormDirichlet.GsD_mem_lie_of_pair_real
#assert_standard_axioms CoreLean.BlockFormDirichlet.RsD_hermitian_of_scalar_averages CoreLean.BlockFormDirichlet.Qpseq_commutes_of_unitary_transports CoreLean.BlockFormDirichlet.QpseqStar_commutes_of_unitary_transports
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.block_form_dirichlet_small_field CoreLean.BlockFormDirichlet.LayerBump.block_form_dirichlet_trivial_gauge
#assert_standard_axioms CoreLean.BlockFormDirichlet.fixed_real_decomposition CoreLean.BlockFormDirichlet.GpD_cstar_of_scalar_averages
#assert_standard_axioms CoreLean.BlockFormDirichlet.scalar_avg_kernel_support CoreLean.BlockFormDirichlet.scalar_avg_kernel_delta_supported CoreLean.BlockFormDirichlet.scalar_dirichlet_projection_range CoreLean.BlockFormDirichlet.scalar_projection_eq_torus_at_margin CoreLean.BlockFormDirichlet.scalar_average_retained CoreLean.BlockFormDirichlet.deltaAD_eq_torus_at_margin
#assert_standard_axioms CoreLean.BlockFormDirichlet.scalar_dirichlet_unit_of_torus CoreLean.BlockFormDirichlet.block_dirichlet_unit_of_scalar CoreLean.BlockFormDirichlet.vector_dirichlet_unit_of_real_positivity CoreLean.BlockFormDirichlet.block_form_dirichlet_of_torus_positivity
#assert_standard_axioms CoreLean.SFBounds.Wf_mem_G_of_scaled_plaquettes CoreLean.WalkLocal.clipped_cube_vector_real_positive CoreLean.WalkLocal.vector_torus_first_approx_positive
#assert_standard_axioms CoreLean.BlockFormDirichlet.torus_vector_walk_green_positive CoreLean.BlockFormDirichlet.torus_vector_operator_positive_of_walk CoreLean.BlockFormDirichlet.torus_vector_positive_of_wide_gauge
#assert_standard_axioms CoreLean.BlockFormDirichlet.block_form_dirichlet_wide_gauge CoreLean.BlockFormDirichlet.block_form_dirichlet_gauge
#assert_standard_axioms CoreLean.WalkLocal.walks_wide_threshold CoreLean.WalkIdentities.corner_series_compressed
#assert_standard_axioms CoreLean.WalkLocal.walkTerm_zero_outside_first CoreLean.WalkLocal.walkTerm_zero_outside_last
#assert_standard_axioms CoreLean.WalkLocal.scalar_factor_cubes_profile CoreLean.WalkLocal.scalar_remainder_cubes_convolution CoreLean.WalkLocal.scalar_factor_and_remainder_block
#assert_standard_axioms CoreLean.WalkLocal.card_grid_corners_le CoreLean.WalkLocal.walk_cube_scales_of_near CoreLean.WalkLocal.card_walk_cube_neighbours_le CoreLean.WalkLocal.card_chains_from_le
#assert_standard_axioms CoreLean.WalkLocal.card_scalar_dirichlet_adjacent_le CoreLean.WalkLocal.scalar_dirichlet_factor_disjoint CoreLean.WalkLocal.scalar_dirichlet_walk_level CoreLean.WalkLocal.scalar_dirichlet_walk_hasSum CoreLean.WalkLocal.card_scalar_dirichlet_walks_at_block_le
#assert_standard_axioms CoreLean.WalkLocal.scalar_cube_green_mul_cutoff_piD CoreLean.WalkLocal.scalar_dirichlet_walk_block_factors CoreLean.WalkLocal.scalar_dirichlet_walk_term_block_bound
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walks_summable_at_site
#assert_standard_axioms CoreLean.WalkLocal.L2_commE_abs_on CoreLean.WalkLocal.L2_ED_on CoreLean.WalkLocal.clipped_scalar_mixed_factor_gauge CoreLean.WalkLocal.clipped_scalar_mixed_factor_L2 CoreLean.WalkLocal.scalar_dirichlet_walk_single_mixed_L2
#assert_standard_axioms CoreLean.WalkLocal.clipped_scalar_source_in_frame CoreLean.WalkLocal.clipped_scalar_factor_Dd_gauge CoreLean.WalkLocal.scalar_dirichlet_walk_first_Dd_L2
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_cutoff_source_Dd_zero CoreLean.WalkLocal.scalar_dirichlet_commE_frame_L2 CoreLean.WalkLocal.scalar_dirichlet_walk_end_Dd_L2 CoreLean.WalkLocal.scalar_L2_E_on CoreLean.WalkLocal.scalar_dirichlet_walk_interior_L2
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_apply_with_compression CoreLean.WalkLocal.scalar_dirichlet_first_L2_blocks CoreLean.WalkLocal.scalar_dirichlet_interior_L2_blocks CoreLean.WalkLocal.scalar_dirichlet_last_L2_block CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_L2
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_empty_mixed_L2 CoreLean.WalkLocal.scalar_walk_mixed_L2_coefficients CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_L2_of_small_on
#assert_standard_axioms CoreLean.WalkLocal.clipped_scalar_source_frame_modulus CoreLean.WalkLocal.scalar_dirichlet_walk_single_mixed_sup CoreLean.WalkLocal.holder_DFD2_on
#assert_standard_axioms CoreLean.WalkLocal.clipped_scalar_output_holder_from_frame CoreLean.WalkLocal.scalar_dirichlet_walk_single_mixed_holder
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_commE_frame_at CoreLean.WalkLocal.scalar_dirichlet_factor_first_sup CoreLean.WalkLocal.scalar_dirichlet_first_Dd_sup_blocks CoreLean.WalkLocal.scalar_dirichlet_walk_end_mixed_sup
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_sup CoreLean.WalkLocal.scalar_dirichlet_walk_empty_mixed_sup CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_sup_all_lengths
#assert_standard_axioms CoreLean.WalkLocal.ptsQt_mem_walk_cube CoreLean.WalkLocal.ptsB_mem_walk_cube CoreLean.WalkLocal.scalar_dirichlet_walk_source_support CoreLean.WalkLocal.scalar_dirichlet_walk_output_support
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_factor_local CoreLean.WalkLocal.scalar_dirichlet_walk_local_on_cubes
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_factor_intertwines_frame CoreLean.WalkLocal.scalar_dirichlet_factors_covariant CoreLean.WalkLocal.scalar_dirichlet_walk_covariant CoreLean.WalkLocal.scalar_dirichlet_walk_gauge_extension_independent
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_factor_lap_sup CoreLean.WalkLocal.scalar_dirichlet_first_lap_sup_blocks CoreLean.WalkLocal.scalar_dirichlet_walk_first_and_lap_pointwise
#assert_standard_axioms CoreLean.WalkLocal.scalar_delta_analyticAt_of_links CoreLean.WalkLocal.scalar_dirichlet_commutator_local_expression CoreLean.WalkLocal.scalar_dirichlet_factors_analyticAt_of_local CoreLean.WalkLocal.scalar_dirichlet_factors_analyticAt_relative CoreLean.WalkLocal.scalar_dirichlet_walk_analyticAt_relative
#assert_standard_axioms CoreLean.WalkLocal.summableIn_of_hasSum CoreLean.WalkLocal.dirichlet_walk_series_converge
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_pairing
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_source_support CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_output_support
#assert_standard_axioms CoreLean.WalkLocal.holder_DF2_on CoreLean.WalkLocal.holder_DF2_on'
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_first_factor_holder CoreLean.WalkLocal.scalar_dirichlet_first_holder_blocks CoreLean.WalkLocal.scalar_dirichlet_walk_first_holder
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_of_first_bound CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_holder
#assert_standard_axioms CoreLean.WalkLocal.L2_DDF_on CoreLean.WalkLocal.clipped_scalar_second_Dd_frame_hs
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_value_L2 CoreLean.WalkLocal.scalar_dirichlet_walk_first_L2 CoreLean.WalkLocal.scalar_dirichlet_walk_second_L2
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_holder_of_pointwise CoreLean.WalkLocal.scalar_dirichlet_walk_holder_outside_first
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_local_on_cubes CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_derivatives_L2
#assert_standard_axioms CoreLean.WalksG.isLow_reverse_swap_ends CoreLean.WalkLocal.walk_spacing_ratio_at_rate CoreLean.WalkLocal.block_inverse_physical_bound_of_weighted
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_first_holder_all CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_holder_all
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_transpose_factor_frame CoreLean.WalkLocal.scalar_dirichlet_transpose_factor_blocks CoreLean.WalkLocal.scalar_dirichlet_transpose_factor_holder_blocks
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_transpose_walk_source_sup CoreLean.WalkLocal.scalar_dirichlet_transpose_walk_holder_all
#assert_standard_axioms CoreLean.WalkLocal.common_walk_decay_of_rates CoreLean.WalkLocal.common_walk_size_of_rate
#assert_standard_axioms CoreLean.WalkLocal.retained_block_inverse_series_of_boundary CoreLean.WalkLocal.retained_walk_common_series
#assert_standard_axioms CoreLean.WalkLocal.block_inverse_dirichlet_weighted_with_remainder CoreLean.WalkLocal.block_data_remainder_entry_normalized
#assert_standard_axioms CoreLean.WalkLocal.scalar_walk_holder_of_stronger_exponent CoreLean.WalkLocal.retained_vector_walk_holder_common
#assert_standard_axioms CoreLean.WalkLocal.exists_scalar_walk_holder_catalogue CoreLean.WalkLocal.exists_scalar_walk_common_step_envelope
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_first_holder_uniform CoreLean.WalkLocal.scalar_dirichlet_walk_mixed_holder_uniform CoreLean.WalkLocal.scalar_dirichlet_walk_transpose_holder_uniform
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_walk_data_of_boundary CoreLean.WalkLocal.scalar_dirichlet_walk_expansion CoreLean.WalkLocal.scalar_dirichlet_transpose_walk_hasSum
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_plain_pointwise CoreLean.WalkLocal.scalar_dirichlet_walk_plain_L2 CoreLean.WalkLocal.retained_walk_holder_transfer
#assert_standard_axioms CoreLean.WalkLocal.scalar_walk_full_holder_of_local CoreLean.WalkLocal.vector_walk_full_holder_of_local
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_walk_pointwise_bounds CoreLean.WalkLocal.retained_vector_walk_plain_l2_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_product_geometry CoreLean.WalkLocal.retained_walk_series_and_holder_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_plain_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_source_difference
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_mixed_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_block_L2
#assert_standard_axioms CoreLean.WalkLocal.ptsQt_strict_mem_walk_cube CoreLean.WalkLocal.ptsQt_walk_cube_scales CoreLean.WalkLocal.card_scalar_dirichlet_walks_at_enlarged_block_le
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_cutoff_Dd_zero CoreLean.WalkLocal.scalar_dirichlet_transpose_cutoff_zero
#assert_standard_axioms CoreLean.WalkLocal.scalar_dirichlet_walk_zero_of_inactive_end CoreLean.WalkLocal.scalar_dirichlet_transpose_zero_of_inactive_end
#assert_standard_axioms CoreLean.WalkLocal.scalarCutoffHolderBound_of_eval_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_cutoff_output_holder CoreLean.WalkLocal.retained_scalar_inverse_cutoff_source_holder
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_inverse_cutoff_mixed_holder
#assert_standard_axioms CoreLean.WalkLocal.block_transpose_single_apply CoreLean.WalkLocal.block_transpose_single_bounds CoreLean.WalkLocal.block_transpose_sum_single
#assert_standard_axioms CoreLean.WalkLocal.physical_Gp_apply_lieC CoreLean.WalkLocal.physicalScalarDifference_apply CoreLean.WalkLocal.physical_Gp_difference_apply_lieC
#assert_standard_axioms CoreLean.WalkLocal.projectionLeftKernel_sum CoreLean.WalkLocal.retained_projection_left_kernel_bounds
#assert_standard_axioms CoreLean.WalkLocal.trace_transpose_lieC_norm_le CoreLean.WalkLocal.retained_projection_trace_pair
#assert_standard_axioms CoreLean.WalkLocal.physicalScalarDifference_trace_transpose CoreLean.WalkLocal.retained_projection_right_kernel_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_projection_middle_kernel_bound CoreLean.WalkLocal.projectionMiddleKernel_mem_lieC
#assert_standard_axioms CoreLean.WalkLocal.projectionKernel_three_factors CoreLean.WalkLocal.retained_projection_kernel_bound
#assert_standard_axioms CoreLean.WalkLocal.projection_summation_of_separation CoreLean.WalkLocal.retained_projection_four_kernel_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_propagator_projection_bounds
#assert_standard_axioms CoreLean.WalkLocal.exists_projection_separation_exponent
#assert_standard_axioms CoreLean.WalkLocal.retained_propagator_wide_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_first_approx_positive CoreLean.WalkLocal.retained_vector_positive_of_walk
#assert_standard_axioms CoreLean.BlockFormDirichlet.scalar_pair_star_nonneg_and_null CoreLean.BlockFormDirichlet.scalar_energy_nonneg_and_null CoreLean.BlockFormDirichlet.block_pair_eq_scalar_energy
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_real_positive CoreLean.WalkLocal.retained_scalar_block_real_positive
#assert_standard_axioms CoreLean.SFBounds.Wf_mem_G_of_scaled_plaquettes_on CoreLean.BlockFormDirichlet.LayerBump.Qseq_mem_lie_of_plaquettes_uniform_on
#assert_standard_axioms CoreLean.BlockFormDirichlet.retained_propagators_positive_of_wide_gauge CoreLean.WalkLocal.RetainedWalkSeriesClaims.units
#assert_standard_axioms CoreLean.SFBounds.Dfw_analyticAt_of_links CoreLean.SFBounds.Dbw_analyticAt_of_links CoreLean.SFAnalytic.hessOp_analyticAt_of_links
#assert_standard_axioms CoreLean.SFBounds.Gp_analyticAt_of_transports CoreLean.SFBounds.PRD_analyticAt_of_scalar_inverse
#assert_standard_axioms CoreLean.SFBounds.constraintOp_analyticAt_of_average CoreLean.SFBounds.DeltaAD_analyticAt_of_constituents CoreLean.SFBounds.retained_propagators_analyticAt_of_averages
#assert_standard_axioms CoreLean.BlockFormDirichlet.wide_scaled_plaquettes CoreLean.BlockFormDirichlet.LayerBump.Qseq_analyticAt_of_box_logs_uniform CoreLean.BlockFormDirichlet.LayerBump.Qseq_analyticAt_of_wide_regular
#assert_standard_axioms CoreLean.SFAnalytic.averagingBoxesGood_of_perturbed_levels CoreLean.SFAnalytic.WB_analyticAt_of_boxes
#assert_standard_axioms CoreLean.SFBounds.Wlev_bounds_and_boxes_good_dirichlet CoreLean.WalkLocal.Wf_analyticAt_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.retained_propagators_analyticAt_of_wide_regular
#assert_standard_axioms CoreLean.SFCov.QGood1_local CoreLean.SFCov.QGood1_gauge_unitary CoreLean.SFAnalytic.QGood_of_boxes
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.Qseq_analyticAt_and_good_of_wide_regular CoreLean.WalkLocal.Wf_analyticAt_and_good_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.retained_propagators_covariant_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.projectionMiddleKernel_covariant_of_block_inverse CoreLean.WalkLocal.projectionMiddleKernel_bound_gauge_iff CoreLean.WalkLocal.projectionKernel_covariant_of_projection
#assert_standard_axioms CoreLean.WalkLocal.regWide_gauge_of_mem CoreLean.WalkLocal.regCovFieldOn_gauge_of_mem CoreLean.WalkLocal.truncated_moveC_gauge CoreLean.WalkLocal.retained_field_norms_gauge_of_mem
#assert_standard_axioms CoreLean.WalkLocal.RetainedWalkSeriesClaims.scalarKernelUnit CoreLean.WalkLocal.retained_scalar_propagator_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_propagator_block_L2
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_propagator_cutoff_holder
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_propagator_mixed_pointwise
#assert_standard_axioms CoreLean.WalkLocal.physicalScalarDivergence_backward
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_propagator_source_pointwise CoreLean.WalkLocal.retained_scalar_propagator_source_cutoff_holder
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_propagator_family_block_L2
#assert_standard_axioms CoreLean.WalkLocal.physicalVectorDivergence_backward CoreLean.WalkLocal.retained_vector_propagator_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_propagator_cutoff_holder CoreLean.WalkLocal.retained_vector_propagator_output_L2
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_propagator_source_L2
#assert_standard_axioms CoreLean.WalkLocal.physical_propagator_bounds_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.retained_propagators_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.gauge_trivial_relative_field
#assert_standard_axioms CoreLean.WalkLocal.retained_propagators_qualitative_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.RetainedPropagatorTheorem
#assert_standard_axioms CoreLean.WalkLocal.retained_projection_kernels_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.scalar_propagator_pointwise_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.scalar_propagator_mixed_pointwise_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.scalar_propagator_first_holder_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.scalar_propagator_mixed_holder_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.scalar_propagator_blockL2_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.vector_operator_forward_source_l2_at
#assert_standard_axioms CoreLean.WalkLocal.vector_l2_kernel_of_gauge_rows
#assert_standard_axioms CoreLean.WalkLocal.vector_l2_kernel_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.vector_physical_l2_rows_of_kernel
#assert_standard_axioms CoreLean.WalkLocal.vector_signed_l2_rows_of_kernel
#assert_standard_axioms CoreLean.WalkLocal.gauge_trivial_vector_link_hs_bounds
#assert_standard_axioms CoreLean.WalkLocal.vector_signed_l2_rows_of_kernel_at
#assert_standard_axioms CoreLean.WalkLocal.vector_physical_propagator_block_l2
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_second_l2_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_l2_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_block_l2_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_plain_pointwise_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_mixed_pointwise_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_pointwise_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.gauge_trivial_cutoff_of_stronger_local
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_holder_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_physical_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.retained_propagators_of_gauge_trivial
#assert_standard_axioms CoreLean.WalkLocal.RetainedPropagatorConclusion.weaken
#assert_standard_axioms CoreLean.WalkLocal.retained_propagator_theorem
#assert_standard_axioms CoreLean.WalkLocal.qseqStar_site_le_of_rows CoreLean.WalkLocal.qseq_weighted_bounds_of_rows
#assert_standard_axioms CoreLean.WalkLocal.scaledLayerAverageGreenEntry_le CoreLean.WalkLocal.retained_vector_green_weighted_of_pointwise CoreLean.WalkLocal.retained_scaled_layer_green_entry_le
#assert_standard_axioms CoreLean.WalkLocal.hpiTransposeCurrent_eq CoreLean.WalkLocal.hpiTransposeCurrent_le CoreLean.WalkLocal.delta2_weighted_of_probe
#assert_standard_axioms CoreLean.WalkLocal.compressed_inverse_weighted_of_contraction CoreLean.WalkLocal.pair_g1_weighted_of_corrections
#assert_standard_axioms CoreLean.PairConcrete.deltaPi_current_vertex CoreLean.PairConcrete.currentVertex_weighted_sizes
#assert_standard_axioms CoreLean.PairConcrete.deltaPiFor_symm CoreLean.PairConcrete.deltaPi_current_vertex_for CoreLean.PairConcrete.currentVertex_weighted_sizes_for
#assert_standard_axioms CoreLean.PairConcrete.all_sites_coarse_inverse_singular CoreLean.PairConcrete.dirichletGaugeFunction_average CoreLean.PairConcrete.dirichlet_Rs_idem
#assert_standard_axioms CoreLean.PairConcrete.dirichletGaugeFunction_torus CoreLean.PairConcrete.dirichlet_scalar_response_split CoreLean.PairConcrete.dirichletDeltaPi_torus CoreLean.PairConcrete.dirichletDeltaPi_current_vertex CoreLean.PairConcrete.dirichletGpi_torus CoreLean.PairConcrete.dirichletGpi_symm
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_divergence_weighted_holder CoreLean.WalkLocal.retained_scalar_difference_weighted_holder CoreLean.WalkLocal.scalar_cutoff_holder_of_covariant_edges
#assert_standard_axioms CoreLean.WalkLocal.retained_block_weighted_sum CoreLean.WalkLocal.retained_pointwise_weighted_of_blocks
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_plain_weighted_pointwise CoreLean.WalkLocal.retained_scalar_divergence_weighted_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retained_scalar_projection_weighted_pointwise CoreLean.WalkLocal.scalar_cutoff_holder_of_weighted_orders
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_scalar_response_weighted_holder
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_gauge_weighted_pointwise CoreLean.WalkLocal.retained_dirichlet_divergence_of_forward_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_current_vertex_weighted_holder
#assert_standard_axioms CoreLean.WalkLocal.determiningCutoff_sum CoreLean.WalkLocal.determiningCutoff_holder CoreLean.WalkLocal.determiningCutoff_lower
#assert_standard_axioms CoreLean.WalkLocal.scalarGradientSource_divergence CoreLean.WalkLocal.retained_vector_scalar_gradient_weighted
#assert_standard_axioms CoreLean.WalkLocal.scalarCutoffNorm_background_le CoreLean.WalkLocal.retained_dirichlet_current_gradient_weighted
#assert_standard_axioms CoreLean.WalkLocal.retained_pointwise_weighted_of_blocks_for CoreLean.WalkLocal.retained_vector_plain_weighted_pointwise CoreLean.WalkLocal.retained_dirichlet_current_vertex_weighted_bounds
#assert_standard_axioms CoreLean.WalkLocal.compressed_solution_eq_add CoreLean.WalkLocal.compressed_inverse_of_size_contraction CoreLean.WalkLocal.compressed_inverse_hasSum_of_size_contraction
#assert_standard_axioms CoreLean.WalkLocal.dirichletWeightedFieldNorm_le_iff CoreLean.WalkLocal.dirichletWeightedFieldNorm_add_le CoreLean.WalkLocal.norm_le_dirichletWeightedFieldNorm_div_spacing
#assert_standard_axioms CoreLean.WalkLocal.dirichletFirstOrderCoefficient_nonneg CoreLean.WalkLocal.retained_dirichlet_first_order_pointwise CoreLean.WalkLocal.retained_dirichlet_first_order_contraction
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_Gpi_of_small_current CoreLean.WalkLocal.retained_dirichlet_Gpi_hasSum_of_small_current
#assert_standard_axioms CoreLean.PairConcrete.deltaPiCurrentL_apply CoreLean.PairConcrete.dirichletGpi_analyticAt_current CoreLean.PairConcrete.dirichletGpi_analyticAt_current_field

#assert_standard_axioms CoreLean.WalkLocal.sum_retained_layer_exp CoreLean.WalkLocal.retainedLayerGreenKernel_apply CoreLean.WalkLocal.retainedLayerGreenKernel_coercive CoreLean.WalkLocal.retainedLayerGreenKernel_inverse CoreLean.WalkLocal.retained_dirichlet_Gpi_scaled_layer_entry_sub_le
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerGreenKernel_solve CoreLean.WalkLocal.scaledLayerAverageGreenEntry_analyticAt CoreLean.WalkLocal.retained_scaled_layer_green_entry_move_sub_le CoreLean.WalkLocal.retained_dirichlet_Gpi_layer_inverse_of_disc CoreLean.WalkLocal.retainedLayerGreenInverse_weighted
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerGreenSolve_projected CoreLean.WalkLocal.retainedLayerInverseL_symm CoreLean.WalkLocal.dirichletHpi_transpose_current CoreLean.WalkLocal.layer_quadratic_weighted_of_probe CoreLean.WalkLocal.dirichletDelta2_minimiser_pair CoreLean.WalkLocal.dirichletHpiTransposeCurrent_le CoreLean.WalkLocal.dirichletDelta2_weighted_of_probe
#assert_standard_axioms CoreLean.WalkLocal.C2_eq_polar_line CoreLean.WalkLocal.layer_remMap_congr_support CoreLean.WalkLocal.C2_congr_support CoreLean.WalkLocal.C2_single_eq_zero_off_support CoreLean.WalkLocal.C2_single_le_of_level_kernel CoreLean.WalkLocal.layer_remMap_contDiffAt_of_boxes CoreLean.WalkLocal.C2_single_le_of_small_level_data CoreLean.WalkLocal.dirichletDelta2_weighted_of_small_level_data
#assert_standard_axioms CoreLean.SFBounds.dirichlet_regional_average_levels CoreLean.SFBounds.Wlev_bounds_and_boxes_good_dirichlet CoreLean.WalkLocal.C2_single_le_of_small_level_data_uniform CoreLean.WalkLocal.layerAverageLevelData_of_wide_regular CoreLean.WalkLocal.dirichletDelta2_weighted_of_wide_regular CoreLean.WalkLocal.dirichletPcalT_transpose CoreLean.WalkLocal.retained_dirichlet_Pcal_weighted_value CoreLean.WalkLocal.retained_dirichlet_G_PcalT_weighted CoreLean.WalkLocal.dirichletPcal_mem_lieC CoreLean.WalkLocal.dirichlet_G_PcalT_compress_source
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerGreenInverse_of_disc CoreLean.WalkLocal.retained_dirichlet_G1_of_weighted_corrections CoreLean.WalkLocal.retained_dirichlet_G1_of_small_current CoreLean.WalkLocal.dirichletG1_symm CoreLean.WalkLocal.retained_dirichlet_G1_scaled_layer_entry_sub_le CoreLean.WalkLocal.retained_dirichlet_G1_layer_inverse_of_disc CoreLean.WalkLocal.retainedLayerInverseL_weighted CoreLean.WalkLocal.retained_dirichlet_H1_weighted CoreLean.WalkLocal.Qat_row_bound_of_small_level_data CoreLean.WalkLocal.Qat_row_bound_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.regCovFieldOn_scale CoreLean.WalkLocal.retained_background_disc_analytic_and_rows CoreLean.WalkLocal.retained_background_disc_claims
#assert_standard_axioms CoreLean.WalkLocal.retained_scaled_layer_entry_sub_le_of_weighted_diff CoreLean.WalkLocal.retained_layer_reference_of_gauge CoreLean.WalkLocal.retainedLayerGreenInverse_of_wide_disc CoreLean.WalkLocal.retainedLayerInverseL_analyticAt CoreLean.WalkLocal.dirichletHpiTransposeCurrent_analyticAt CoreLean.WalkLocal.dirichletG1_analyticAt_current CoreLean.WalkLocal.dirichletH1_analyticAt_current
#assert_standard_axioms CoreLean.WalkLocal.Bseq_joint_analyticAt CoreLean.WalkLocal.remMap_joint_analyticAt CoreLean.WalkLocal.C2_background_analyticAt CoreLean.WalkLocal.C2_background_analyticAt_of_wide_regular CoreLean.WalkLocal.layer_transpose_analyticAt CoreLean.WalkLocal.pairForm1_analyticAt
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerInverseL_background_analyticAt CoreLean.WalkLocal.dirichletDeltaPi_background_analyticAt CoreLean.WalkLocal.dirichlet_corrected_background_analyticAt CoreLean.WalkLocal.dirichlet_corrected_background_analyticAt_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_perturbed_vector_weighted CoreLean.WalkLocal.retained_layer_response_weighted CoreLean.WalkLocal.retained_layer_response_transpose
#assert_standard_axioms CoreLean.WalkLocal.dirichletGc CoreLean.WalkLocal.dirichletH0 CoreLean.WalkLocal.retained_dirichlet_Gc_of_weighted_correction CoreLean.WalkLocal.retained_dirichlet_Gc_of_wide_regular CoreLean.WalkLocal.retained_dirichlet_H0_weighted
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerLift_background_analyticAt CoreLean.WalkLocal.dirichletDelta2_background_analyticAt CoreLean.WalkLocal.dirichletGc_analyticAt CoreLean.WalkLocal.dirichletH0_analyticAt
#assert_standard_axioms CoreLean.WalkLocal.dirichletH1TransposeCurrent_le CoreLean.WalkLocal.dirichletHpiTransposeCurrent_zero CoreLean.WalkLocal.layer_quadratic_local_of_probe CoreLean.WalkLocal.dirichletDelta2_local_of_probe
#assert_standard_axioms CoreLean.WalkLocal.retainedLayerGreenInverse_of_small_wide_pair
#assert_standard_axioms CoreLean.RelativeAverage.retained_Qpcomp_eq_transport_sum
#assert_standard_axioms CoreLean.WalkLocal.analyticAt_linearMap_apply CoreLean.WalkLocal.Ds1L_background_analyticAt CoreLean.WalkLocal.D0L_background_analyticAt
#assert_standard_axioms CoreLean.WalkLocal.dirichletGaugeFunction_supported CoreLean.WalkLocal.dirichletGaugeFunction_compressed_lap CoreLean.WalkLocal.dirichletGpi_analyticAt_divergence_current CoreLean.WalkLocal.dirichletDeltaPi_divergence_vertex CoreLean.WalkLocal.retained_landau_divergence_inverse_of_contraction
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_Qpseq_Gp_RsD_zero CoreLean.WalkLocal.retained_landauGaugeFunction_gradient CoreLean.WalkLocal.retained_landau_gradient_supported CoreLean.WalkLocal.retainedLandauD_transpose CoreLean.WalkLocal.retained_landau_green_directions_of_ward
#assert_standard_axioms CoreLean.WalkLocal.retained_dirichlet_G1_correction_contraction CoreLean.WalkLocal.landauTwoFormDivergence_eq CoreLean.WalkLocal.retained_landau_vector_divergence_weighted
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_Qcomp_Dfine CoreLean.WalkLocal.retained_landau_Qpcomp_zero_on_outside_cell CoreLean.WalkLocal.retained_landau_Qseq_gradient_zero
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_analyticAt CoreLean.WalkLocal.retainedFluctuation_analyticAt_of_wide_regular
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_QH1 CoreLean.WalkLocal.retainedFluctuation_QH1Q CoreLean.RelativeAverage.exists_upperBlockExtension
#assert_standard_axioms CoreLean.WalkLocal.landauScalarCutoffNorm_le_localHolder CoreLean.WalkLocal.retained_landau_vector_plain_weighted CoreLean.WalkLocal.retainedFluctuation_projection_identities
#assert_standard_axioms CoreLean.RelativeAverage.retainedAverageTransport_congr_on_block CoreLean.RelativeAverage.retainedAverageGaugeTransport_congr_on_block CoreLean.RelativeAverage.retainedBlockAverageTransports_of_twoBlocks
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuationD_adjoint CoreLean.WalkLocal.retainedFluctuation_gauge_transpose CoreLean.WalkLocal.retainedFluctuation_RDsH1_zero CoreLean.WalkLocal.retainedFluctuation_RDsG1DR
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuationCovariance_symm CoreLean.WalkLocal.retainedFluctuationCovariance_eq_green_transpose CoreLean.WalkLocal.retainedFluctuation_gauge_identities
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_weighted_gradient_response CoreLean.WalkLocal.retainedFluctuation_block_bounds_of_weighted
#assert_standard_axioms CoreLean.WalkLocal.dirichletWeightedFieldNorm_sub_le CoreLean.WalkLocal.retained_landau_divergence_contraction_of_parts CoreLean.WalkLocal.landau_near_weight_spacing CoreLean.WalkLocal.landauMtilde_weighted_of_envelopes
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_normalized_gaussian
#assert_standard_axioms CoreLean.RelativeAverage.twoBlockAverageTransportEstimates CoreLean.RelativeAverage.retained_block_average_transports
#assert_standard_axioms CoreLean.WalkLocal.retainedLandauChart_ward CoreLean.WalkLocal.retainedLandauPhysicalWard CoreLean.WalkLocal.retained_landau_hessian_gauge_current CoreLean.WalkLocal.retained_landau_green_directions
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_Pcal_hessian_current CoreLean.WalkLocal.retained_landau_hessian_gauge_invariant CoreLean.WalkLocal.retainedLandau_gauge_identities
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_gauge_identities_at_current
#assert_standard_axioms CoreLean.WalkLocal.retained_pointwise_weighted_of_blocks_in_weight CoreLean.WalkLocal.retained_landau_scalar_green_weighted CoreLean.WalkLocal.retained_landau_scalar_projection_weighted CoreLean.WalkLocal.retained_projection_gradient_in_weight
#assert_standard_axioms CoreLean.WalkLocal.retained_global_green_bounds CoreLean.WalkLocal.retained_global_boundary_bounds CoreLean.WalkLocal.retained_global_bounds
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuationFinePrecision_green CoreLean.WalkLocal.retainedFluctuation_green_mem_real CoreLean.WalkLocal.retainedFluctuationFinePrecision_symm CoreLean.WalkLocal.retainedFluctuation_precision_pair_of_constraints
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_rawQ_zero CoreLean.WalkLocal.retainedFluctuation_RsD_piF0 CoreLean.WalkLocal.retainedFluctuation_precision_pair_real CoreLean.WalkLocal.retainedFluctuation_real_range_and_form CoreLean.WalkLocal.retainedFluctuation_bilinear_posdef_path
#assert_standard_axioms CoreLean.WalkLocal.retained_global_holder
#assert_standard_axioms CoreLean.WalkLocal.retained_divergence_sources CoreLean.WalkLocal.retained_shift_ladder_bound
#assert_standard_axioms CoreLean.WalkLocal.retained_schauder_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_schauder_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_cube_small_field_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_small CoreLean.WalkLocal.retained_walk_small_truncD_with_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_small_truncD_local_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_cube_domains CoreLean.WalkLocal.retained_walk_cube_local_geometry CoreLean.WalkLocal.retained_walk_cube_local_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_cube_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_units_pointwise_local CoreLean.WalkLocal.retained_walk_unit_DF_holder_local CoreLean.WalkLocal.retained_walk_unit_FD_holder_local
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_unit_Ep_holder_local CoreLean.WalkLocal.retained_walk_units_mixed_pointwise_local CoreLean.WalkLocal.retained_walk_unit_mixed_holder_local
#assert_standard_axioms CoreLean.WalkLocal.retained_block_composition
#assert_standard_axioms CoreLean.WalkLocal.retained_domain_difference
#assert_standard_axioms CoreLean.WalkLocal.retained_projection_difference
#assert_standard_axioms CoreLean.WalkLocal.retained_kernel_inverse
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.retained_function_field
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.retained_test_field
#assert_standard_axioms CoreLean.BlockFormDirichlet.retained_torus_block_form CoreLean.BlockFormDirichlet.retained_torus_block_form_at
#assert_standard_axioms CoreLean.WalkLocal.retained_average_weighted_lie_of_initial CoreLean.WalkLocal.retainedAverageLieTranspose_spec
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_disc_geometry CoreLean.WalkLocal.retained_pair_disc_all_exponents CoreLean.WalkLocal.retained_pair_disc_landau_divergence_at
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_disc_all_exponents_at_global_separation
#assert_standard_axioms CoreLean.WalkLocal.retained_walk_units CoreLean.WalkLocal.retained_walk_units_blockL2_local
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_operators_uniform CoreLean.WalkLocal.retained_pair_operators_of_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_reference_real_of_local_plaquettes
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_reference_physical_of_local_plaquettes
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.correctedField_estimates_of_row_plaquettes
#assert_standard_axioms CoreLean.BlockFormDirichlet.LayerBump.curvature_energy_le_weighted_on
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_moved_plaquettes
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_divergence_with_global_constants_positive
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_divergence_with_global_constants_positive_uniform
#assert_standard_axioms CoreLean.WalkLocal.retained_divergence_operators_of_physical_bounds
#assert_standard_axioms CoreLean.WalkLocal.retained_divergence_operator_uniform_chart
#assert_standard_axioms CoreLean.WalkLocal.retained_divergence_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_divergence_fixed_points
#assert_standard_axioms CoreLean.WalkLocal.retained_two_fixed_points
#assert_standard_axioms CoreLean.WalkLocal.retained_triple_fixed_points
#assert_standard_axioms CoreLean.WalkLocal.retainedTripleSet_hessian_bound
#assert_standard_axioms CoreLean.WalkLocal.retainedTripleSet_row_reference
#assert_standard_axioms CoreLean.WalkLocal.retained_triple_set
#assert_standard_axioms CoreLean.WalkLocal.retained_critical_slice_minimum
#assert_standard_axioms CoreLean.WalkLocal.retained_critical_configurations
#assert_standard_axioms CoreLean.WalkLocal.retained_critical_configurations_with_estimates
#assert_standard_axioms CoreLean.WalkLocal.retained_base_divergence_setting
#assert_standard_axioms CoreLean.WalkLocal.retained_base_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_regular_pair_setting_with_source
#assert_standard_axioms CoreLean.WalkLocal.retained_regular_pair_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_operator_locality
#assert_standard_axioms CoreLean.WalkLocal.retained_cube_pair_operator_locality
#assert_standard_axioms CoreLean.WalkLocal.retained_cube_pair_setting_with_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_nested_dirichlet
#assert_standard_axioms CoreLean.WalkLocal.retained_nested_fixed_point_data_from_point25
#assert_standard_axioms CoreLean.WalkLocal.retained_nested_triple_solution_coe
#assert_standard_axioms CoreLean.WalkLocal.retained_continuation_independence
#assert_standard_axioms CoreLean.WalkLocal.retained_continuation_ambient_fixed_point
#assert_standard_axioms CoreLean.RetainedVariational.retained_data_extension
#assert_standard_axioms CoreLean.RetainedVariational.dataExtension_regular_lower_data
#assert_standard_axioms CoreLean.RetainedVariational.dataExtension_last_layer_average
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_initial
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_data_family
#assert_standard_axioms CoreLean.RetainedVariational.minimalOrbit_regularField_next
#assert_standard_axioms CoreLean.RetainedVariational.minimalOrbit_nearby_data
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_cover_clauses
#assert_standard_axioms CoreLean.RetainedVariational.retained_nearby_critical_of_critical_configurations
#assert_standard_axioms CoreLean.RetainedVariational.retained_nearby_critical
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_prefix_regional
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_continued_prefix
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_torus_reblocked
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_supported_initial
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_interior_data_continued
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_constraint_continued
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_correction_continued
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_apriori_continued
#assert_standard_axioms CoreLean.RetainedVariational.retained_landau_gauge_continued
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_supported_landau
#assert_standard_axioms CoreLean.WalkLocal.retained_critical_supported_current_witness CoreLean.WalkLocal.retained_critical_fixed_maps_current_local CoreLean.WalkLocal.retained_critical_supported_fixed_reference
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_kernel_equation CoreLean.RetainedVariational.retained_critical_supported_converse_of_variation
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_slice_minimum CoreLean.RetainedVariational.retained_critical_supported_compare_landau_field CoreLean.RetainedVariational.retained_critical_supported_first_zero
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_landau_representative CoreLean.RetainedVariational.retained_critical_supported_first_data CoreLean.RetainedVariational.retained_critical_supported_first_identification
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_same_fibre_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_moved_base_bounds CoreLean.RetainedVariational.retained_critical_supported_three_norms
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_correction_with_residual_continued CoreLean.WalkLocal.retained_critical_nearby_chart_of_local_plaquettes CoreLean.WalkLocal.retained_critical_nearby_corrected_fields_on_domain
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_nearby_chart CoreLean.RetainedVariational.retained_critical_supported_nearby_minimum CoreLean.RetainedVariational.retained_critical_supported_of_principal_ambient_minimum
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_first_solution_at CoreLean.RetainedVariational.retained_plaquette_critical_supported_at
#assert_standard_axioms CoreLean.WalkLocal.retained_critical_zero_supported
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_global_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_global_uniqueness
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit_of_critical_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimal_orbit
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_torus
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_regular_iteration
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_plaquette_geometry
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_plaquettes_from_observations
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_transfer_current_pairing
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_averaged_data_plaquette
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_top_plaquettes
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_observation_data_on_ball
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_continued_cube_critical
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_observation_auxiliary_domain
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_axial_gauge_from_block_plaquettes
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_top_gauge
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_lower_link
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_continued_field_regular
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_observation_plaquette_stencil
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_landau_solution
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_plaquette_of_observation_solution
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_periodic_top_gauge
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_periodic_axial_gauge
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_inner_data
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_inner_constraint_reads
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_regular_at_least
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_bond_summation
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_direction
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_background_direction
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_background_eq_first_solution
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_original_orbit_uniform
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_field_at
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_field
#assert_standard_axioms CoreLean.RetainedVariational.retained_background_direction_cover_geometry
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_nested_kernel
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_restrict_critical
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_restrict_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_segment
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_of_supported_background
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_inner_subset
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_inner_wide
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_inner_neighbourhood
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_inner_prefix
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_inner_reblocked
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_fibre_exterior_agrees
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_problem_covariance
#assert_standard_axioms CoreLean.RetainedVariational.SupportedCriticalField.gauge_of_qGood1
#assert_standard_axioms CoreLean.RetainedVariational.exists_supportedCriticalField_gaugeSupportedConfig
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_apply
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_one
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_gaugeSupportedConfig
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_inv_gaugeSupportedConfig
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_gaugeSupportedConfig_inv
#assert_standard_axioms CoreLean.RetainedVariational.gaugeSupportedConfig_injective
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_axial_unique
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_axial_chart
#assert_standard_axioms CoreLean.RetainedVariational.retained_two_moves_relative
#assert_standard_axioms CoreLean.RetainedVariational.retained_two_moves_principal_gauge_bound
#assert_standard_axioms CoreLean.RetainedVariational.retained_two_moves_of_supported_background
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_form_analytic
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_move_data
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_current_boundary
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_projected_current_eq
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_Qseq
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_critical
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_constraint_inner
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_constraint_zero
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_gauge_eq
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_assemble
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_restrict_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_first_bounds
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_second_bounds
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_bounds
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_in_landau
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_form_analytic
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_form_of_inner_data
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_from_inner
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_gauge
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_continuation_eq
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_exterior_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_segment
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_two_moves
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_two_moves_uniform
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_two_moves_of_moved_charts
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_two_moves_of_minimiser_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_prefix_boundary_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimal_orbit_data_family
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimal_orbit_initial
#assert_standard_axioms CoreLean.RetainedVariational.retained_nearby_critical_chart_of_row_plaquettes
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimal_orbit_induction
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimal_orbit_of_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_critical_regular_at_least
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_minimal_orbit_cover_clauses
#assert_standard_axioms CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitCoverAt.minimiserCoverData
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_minimiser_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_layer_eq_of_real
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_layer_chart_at
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_continued_determining_plaquettes
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_minimiser_of_inner
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_minimiser
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_moved_background_on_critical_grid
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_uniform_with_zero_slice_and_background
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_real_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_real_join
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_reference_uniform
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_residual_uniform
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_reference_with_residual
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_same_grid
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_torus_of_supported
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_landau_torus_of_supported
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_of_critical_provider
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported_uniform
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields
#assert_standard_axioms CoreLean.RetainedVariational.retained_plaquette_fields_with_zero_slice
#assert_standard_axioms CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitAt.minimum_of_critical
#assert_standard_axioms CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitAt.regular_of_critical
#assert_standard_axioms CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitAt.shrink_cutoff
#assert_standard_axioms CoreLean.RetainedVariational.RetainedSupportedMinimalOrbitAt.axial_minimum_unique
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_minimiser_continuation
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimiser_comparison
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_dirichlet_domain
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_reference_on_neighbourhood
#assert_standard_axioms CoreLean.RetainedVariational.retained_comparison_base_in_orbit
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_minimiser_comparison_of_moved_charts
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimiser_comparison_and_two_moves
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_layerData_mem
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_inner_rows
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_inner_background_congr_base
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_inner_background_of_fixed_charts
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_minimal_orbit_of_physical_providers
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_minimal_orbit_to_torus
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_minimal_orbit
#assert_standard_axioms CoreLean.RetainedVariational.retained_support
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_with_continuation
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_gauge_critical_at_raw_scale
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_moved_closed_chart
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_trivial_constraint_bound
#assert_standard_axioms CoreLean.RetainedVariational.critical_regular_observation_response
#assert_standard_axioms CoreLean.RetainedVariational.retained_minimiser_regular
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_regular_step_from_plaquettes
#assert_standard_axioms CoreLean.WalkLocal.retained_vector_commutator_theorem CoreLean.WalkLocal.retained_vector_factor_estimates
#assert_standard_axioms CoreLean.WalkLocal.retained_propagator_corollary
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_psi_localHolder_of_weak_sources CoreLean.WalkLocal.retained_landau_divergence
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_divergence_with_global_constants
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_first_precision_real CoreLean.WalkLocal.retained_landau_corrected_precision_real CoreLean.WalkLocal.retained_landau_C2_mem_lie_of_plaquettes
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_Hpi_real CoreLean.WalkLocal.retainedFluctuation_H1_real CoreLean.WalkLocal.retainedFluctuationProjection_real_gauge
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_measure_of_representer CoreLean.WalkLocal.retainedFluctuation_RDs_cutoff_bound CoreLean.WalkLocal.retainedFluctuation_covariance_weighted
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_Qseq_complex_of_wide_regular CoreLean.WalkLocal.retained_landau_quadratic_vertex_of_wide_regular CoreLean.WalkLocal.retained_landau_precisions_positive CoreLean.WalkLocal.retained_landau_current_clauses
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_G1_weighted_cutoff CoreLean.WalkLocal.retainedFluctuation_real_covariance_at_current CoreLean.WalkLocal.retainedFluctuation_claims_at_pair
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_uncorrected_positive_of_moved_wide CoreLean.WalkLocal.retained_landau_current_of_wide_regular CoreLean.WalkLocal.retained_landau_layer_kernel_inv_bound CoreLean.WalkLocal.retained_landau_minimiser_kernel_pointwise
#assert_standard_axioms CoreLean.WalkLocal.retainedFluctuation_claims_at_pair_of_landau
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_operators_cutoff_of_determining CoreLean.WalkLocal.retainedFluctuation_claims_of_weighted_landau_pair
#assert_standard_axioms CoreLean.WalkLocal.retained_fluctuation_propagator_theorem
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_landau_and_fluctuation_theorems
#assert_standard_axioms CoreLean.WalkLocal.retained_vertex CoreLean.WalkLocal.retained_vertex_of_wide_regular

-- §8: the active layers, admissible transformation, and close transports
#assert_standard_axioms CoreLean.Lattices.SeqDom.truncate_layer_of_lt
#assert_standard_axioms CoreLean.Lattices.SeqDom.truncate_layer_last
#assert_standard_axioms CoreLean.Lattices.SeqDom.truncate_full
#assert_standard_axioms CoreLean.RetainedGauge.averagedGauge_eq_siteFactor
#assert_standard_axioms CoreLean.RetainedCloseTransports.retained_close_transports
#assert_standard_axioms CoreLean.RetainedGauge.linear_average_le_of_relative
#assert_standard_axioms CoreLean.RetainedGauge.constraintOp_order_three
#assert_standard_axioms CoreLean.RetainedGauge.current_stencil_in_previous_domain
#assert_standard_axioms CoreLean.RetainedGauge.current_second_difference_at
#assert_standard_axioms CoreLean.RetainedGauge.gauge_curvature_terms_at
#assert_standard_axioms CoreLean.RetainedGauge.hasFDerivAt_averagedGaugeLog
#assert_standard_axioms CoreLean.RetainedGauge.gaugeDivergenceEstimates
#assert_standard_axioms CoreLean.RetainedGauge.gaugeCorrectionFieldProperties
#assert_standard_axioms CoreLean.RetainedGauge.admissibilityProduct_eq_averagedGauge
#assert_standard_axioms CoreLean.RetainedGauge.hasFDerivAt_admissibilityRemainder_zeroLeft
#assert_standard_axioms CoreLean.RetainedGauge.gauge_field_norm_of_source
#assert_standard_axioms CoreLean.RetainedAxialSmallness.retained_axial_smallness_mean
#assert_standard_axioms CoreLean.RetainedAxialSmallness.retained_axial_smallness
#assert_standard_axioms CoreLean.RetainedGauge.gauge_apriori_source_at
#assert_standard_axioms CoreLean.RetainedGauge.gauge_apriori_first_order_of_remainder_bound
#assert_standard_axioms CoreLean.RetainedInteriorStraddling.retained_interior_straddling_of_level_plaquettes
#assert_standard_axioms CoreLean.RetainedInteriorAverages.retained_interior_averages
#assert_standard_axioms CoreLean.RetainedGauge.gauge_apriori_layer_data
#assert_standard_axioms CoreLean.RetainedGauge.gauge_divergence_gradient_at
#assert_standard_axioms CoreLean.RetainedGauge.gaugeStepOperatorProperties
#assert_standard_axioms CoreLean.RetainedGauge.gaugeStepOperators_supported_real
#assert_standard_axioms CoreLean.RetainedGauge.correctionFixedPoint_solves
#assert_standard_axioms CoreLean.RetainedAxialSmallness.retained_axial_smallness_one_block
#assert_standard_axioms CoreLean.RetainedAxialStraight.retained_axial_straight_all_bonds
#assert_standard_axioms CoreLean.RetainedAxialRepresentative.retained_axial_representative
#assert_standard_axioms CoreLean.RetainedGaugedBound.retained_gauged_bound
#assert_standard_axioms CoreLean.RetainedGauge.admissible_size
#assert_standard_axioms CoreLean.RetainedGauge.admissible_size_with_covariance
#assert_standard_axioms CoreLean.RetainedGauge.existsUnique_admissibleTransformation_on_charts
#assert_standard_axioms CoreLean.RetainedGauge.expMeanLogWith_principal_mem_carrier
#assert_standard_axioms CoreLean.RetainedGauge.expMeanLogWith_principal_mem_complexified
#assert_standard_axioms CoreLean.RetainedGauge.existsUnique_principalAdmissibleTransformation
#assert_standard_axioms CoreLean.RetainedGauge.existsUnique_principalAdmissibleTransformation_real
#assert_standard_axioms CoreLean.RetainedGauge.existsUnique_principalAdmissibleTransformation_complexified
#assert_standard_axioms CoreLean.RetainedGauge.admissibleTransformationWith_chainRecursion
#assert_standard_axioms CoreLean.RetainedGauge.principalAdmissibleTransformation_eq_of_landau_representation
#assert_standard_axioms CoreLean.RetainedGauge.principalAdmissibleTransformation_move_congr_on_determining_block
#assert_standard_axioms CoreLean.RetainedGauge.principalAdmissibleTransformation_move_analyticAt_on_determining_block
#assert_standard_axioms CoreLean.RetainedAdmissiblePair.retained_admissible_pair
#assert_standard_axioms CoreLean.WalkLocal.retained_second_operators
#assert_standard_axioms CoreLean.WalkLocal.retained_second_operators_at_of_pair
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_divergence_conversion
#assert_standard_axioms CoreLean.WalkLocal.retained_pair_small_cube_gauges
#assert_standard_axioms CoreLean.WalkLocal.retained_regular_pair_setting
#assert_standard_axioms CoreLean.WalkLocal.retained_cube_pair_setting
#assert_standard_axioms CoreLean.WalkLocal.retained_base_pair_setting
#assert_standard_axioms CoreLean.WalkLocal.retained_base_pair_setting_available
#assert_standard_axioms CoreLean.WalkLocal.retained_solution_holder
#assert_standard_axioms CoreLean.RetainedVariational.constraintChartMove_zero
#assert_standard_axioms CoreLean.RetainedVariational.constraintChartMove_action_deriv
#assert_standard_axioms CoreLean.RetainedVariational.constraintChartMove_action_curve
#assert_standard_axioms CoreLean.RetainedVariational.constraintChartMove_data_eq
#assert_standard_axioms CoreLean.RetainedVariational.constraintChartMove_relative_eq
#assert_standard_axioms CoreLean.RetainedVariational.retained_cubic_gradient
#assert_standard_axioms CoreLean.analyticAt_N0
#assert_standard_axioms CoreLean.Critical.critical_analytic_curve
#assert_standard_axioms CoreLean.Critical.critical_analytic_curve_of_submodules
#assert_standard_axioms CoreLean.RetainedVariational.relativeAverage_kernel_curve
#assert_standard_axioms CoreLean.RetainedVariational.retained_constraintChart_kernel_curves
#assert_standard_axioms CoreLean.RetainedVariational.retained_constraintChart_representative
#assert_standard_axioms CoreLean.RetainedVariational.axialChartCoordinate_decomposition
#assert_standard_axioms CoreLean.RetainedVariational.axialChartCoordinate_analyticAt
#assert_standard_axioms CoreLean.RetainedVariational.axialChartCoordinate_base
#assert_standard_axioms CoreLean.RetainedVariational.retained_constraintChart_nearby_fields
#assert_standard_axioms CoreLean.RetainedVariational.retained_constraintChart_data_fibre
#assert_standard_axioms CoreLean.RetainedVariational.retained_kernel_variation_curve
#assert_standard_axioms CoreLean.RetainedVariational.retained_fibre_curve_action_derivative
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_torus_iff_stationary
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_of_minimum_torus
#assert_standard_axioms CoreLean.RetainedVariational.retained_supported_constraint_chart_theorem
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_supported
#assert_standard_axioms CoreLean.RetainedAdmissiblePair.retained_admissible_pair_small_fields_all_scales
#assert_standard_axioms CoreLean.RetainedAdmissiblePair.retained_admissible_pair_small_fields_of_block_charts
#assert_standard_axioms CoreLean.RetainedGauge.determiningBlock_chart_plaquettes_local
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_continuation
#assert_standard_axioms CoreLean.RetainedVariational.retained_support_restriction
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_current
#assert_standard_axioms CoreLean.RetainedVariational.retained_critical_current_torus
#assert_standard_axioms CoreLean.RetainedVariational.retained_Qseq_surjective_torus
#assert_standard_axioms CoreLean.RetainedVariational.retained_complex_current_analytic_inverse
#assert_standard_axioms CoreLean.RetainedVariational.retained_complex_current
#assert_standard_axioms CoreLean.WalkLocal.retained_constraint_remainder
#assert_standard_axioms CoreLean.WalkLocal.retained_linearising_pair
#assert_standard_axioms CoreLean.WalkLocal.retained_linearising_pair_joint
#assert_standard_axioms CoreLean.WalkLocal.retained_linearising
#assert_standard_axioms CoreLean.WalkLocal.retained_real_preimage
#assert_standard_axioms CoreLean.WalkLocal.retained_functional
#assert_standard_axioms CoreLean.WalkLocal.retained_potentials
#assert_standard_axioms CoreLean.WalkLocal.retained_potentials_of_fixedPoint
#assert_standard_axioms CoreLean.WalkLocal.retained_potentials_joint
#assert_standard_axioms CoreLean.WalkLocal.retainedPotentialGradient_joint_analytic
#assert_standard_axioms CoreLean.WalkLocal.retained_potential_gradient_lemma
#assert_standard_axioms CoreLean.WalkLocal.retained_potential_gradients
#assert_standard_axioms CoreLean.WalkLocal.retained_potential_hessian_minimiser
#assert_standard_axioms CoreLean.RetainedVariational.retained_problem_covariance
#assert_standard_axioms CoreLean.RetainedVariational.RegularData.gauge
#assert_standard_axioms CoreLean.RetainedVariational.variationalRowCharts_of_plaquettes
#assert_standard_axioms CoreLean.RetainedVariational.variationalRowCharts_of_rowPlaquettes
#assert_standard_axioms CoreLean.RetainedVariational.CriticalField.gauge_of_qGood1
#assert_standard_axioms CoreLean.RetainedChainTransport.retained_chain_transport_covariance
#assert_standard_axioms CoreLean.RetainedChainTransport.retained_chain_transport_trivialisation
#assert_standard_axioms CoreLean.RetainedChainTransport.retained_straight_extension_averages
#assert_standard_axioms CoreLean.RetainedGauge.gauge_apriori_regional_of_first_order
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_apriori_of_global_green
#assert_standard_axioms CoreLean.RetainedGauge.retainedLandauCorrectionAt_of_admissibilityRemainder
#assert_standard_axioms CoreLean.RetainedGauge.retainedLandauCorrectionAt_uniform
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_steps
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_initial
#assert_standard_axioms CoreLean.RetainedGauge.RegularField.gauge
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_induction_from_prefixes
#assert_standard_axioms CoreLean.RetainedGauge.gauge_ambient_field_norm_of_source
#assert_standard_axioms CoreLean.RetainedGauge.gauge_exterior_field_norm
#assert_standard_axioms CoreLean.RetainedGauge.gauge_exterior_constraint_bound
#assert_standard_axioms CoreLean.RetainedGauge.gauge_exterior_source_bound
#assert_standard_axioms CoreLean.RetainedGauge.retained_layerRepresentative_constraint
#assert_standard_axioms CoreLean.RetainedGauge.retained_layerConstraintData_bound
#assert_standard_axioms CoreLean.RetainedGauge.constraintField_injective_on_chart
#assert_standard_axioms CoreLean.Logarithm.principalLog_domain_of_norm_lt_one
#assert_standard_axioms CoreLean.Logarithm.exp_principalLog
#assert_standard_axioms CoreLean.Logarithm.principalLog_eq_LogM
#assert_standard_axioms CoreLean.Logarithm.principalLog_analyticAt
#assert_standard_axioms CoreLean.RetainedGauge.principalConstraintField_injective
#assert_standard_axioms CoreLean.RetainedGauge.retained_principal_layerConstraintIdentityAt
#assert_standard_axioms CoreLean.RetainedGauge.principalScaledRelativeForm_step
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_gauge_torus
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_gauge
#assert_standard_axioms CoreLean.RetainedGauge.retained_landau_box

-- thm:unit-lattice (i)–(iv)
#assert_standard_axioms CoreLean.RetainedUnit.unit_lattice_i_bg CoreLean.RetainedUnit.unit_lattice_i_final
#assert_standard_axioms CoreLean.RetainedUnit.GamR_coercive_final CoreLean.RetainedUnit.unit_lattice_ii_final
#assert_standard_axioms CoreLean.RetainedUnit.unit_lattice_iii CoreLean.RetainedUnit.unit_lattice_iv

-- lem:unit-local-field, lem:unit-maps, lem:local-units, lem:block-extension, lem:local-inverse
#assert_standard_axioms CoreLean.RetainedUnit.unitLocalField CoreLean.RetainedUnit.unitMaps
#assert_standard_axioms CoreLean.WalkFamilies.local_units CoreLean.WalkFamilies.block_extension
#assert_standard_axioms CoreLean.WalkFamilies.local_inverse
