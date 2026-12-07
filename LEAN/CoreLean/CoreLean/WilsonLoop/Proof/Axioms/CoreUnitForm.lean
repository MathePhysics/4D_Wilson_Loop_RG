import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.ConeMeanTransports
import CoreLean.WilsonLoop.Core.PairConcreteBridge
import CoreLean.WilsonLoop.Core.PairMeanTransports
import CoreLean.WilsonLoop.Core.SFCovBridge
import CoreLean.WilsonLoop.Core.SequenceMeanTransports
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Core.UnitCovariance
import CoreLean.WilsonLoop.Core.UnitForm
import CoreLean.WilsonLoop.Core.UnitGaugeFixing
import CoreLean.WilsonLoop.Core.UnitLattice
import CoreLean.WilsonLoop.Core.UnitLatticeKernel

/-!
# Axiom guards: CoreUnitForm

The guards of the form of the unit lattice of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`): upstream's `symOp` as `symmCompOfNondegenerate` and `(Q G_1 Q^*)^{-1} - 𝖺`
(`Core/PairConcreteBridge.lean`); the cone conditions on the transports read by the operators of a
sequence (`Core/SequenceMeanTransports.lean`), their identification with upstream's
(`Core/SFCovBridge.lean`), their reduction to one scale at a time (`Core/ConeMeanTransports.lean`)
and their proof for the pairs of regular fields (`Core/PairMeanTransports.lean`); the transports of
the blocks and the gauge-fixing form `𝐆^{(2)}`
(`Core/UnitGaugeFixing.lean`); the form `Δ^{(n)}` (`Core/UnitForm.lean`); the truncation of a
sequence (`Core/SequenceTruncate.lean`); `Γ_T`, `C^{(n)}` and `μ_{C^{(n)}}`
(`Core/UnitCovariance.lean`); and `thm:unit-lattice`(i), (ii), (iv), stated with a `sorry`, whose
guards record `sorryAx` (directly or through (i), for the positive definiteness)
(`Core/UnitLattice.lean`).  The guards of the data, the setting and the points of a step are in
`CoreStepPoints.lean`.  The guards are grouped by the module which declares the result; each fails
the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.BlockMeanTransports` -/

/--
info: 'CoreLean.RelativeAverage.expsG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.expsG_apply

/--
info: 'CoreLean.RelativeAverage.quotG_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.quotG_gauge

/--
info: 'CoreLean.RelativeAverage.quotG_eq_hol_append' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.quotG_eq_hol_append

/--
info: 'CoreLean.RelativeAverage.length_stair_append_rv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.length_stair_append_rv_le

/--
info: 'CoreLean.RelativeAverage.norm_expsG_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_expsG_apply_le

/--
info: 'CoreLean.RelativeAverage.goodAt_of_norm_quotG_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_of_norm_quotG_sub_one_lt

/--
info: 'CoreLean.RelativeAverage.goodAt_congr_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_congr_conj

/--
info: 'CoreLean.RelativeAverage.goodAt_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_gauge_iff

/--
info: 'CoreLean.RelativeAverage.goodAt_of_forall_norm_apply_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_of_forall_norm_apply_sub_one_le

/--
info: 'CoreLean.RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_quotG_sub_one_le_of_plaqBoundHS

/--
info: 'CoreLean.RelativeAverage.goodAt_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_gauge_apply_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_gauge_apply_sub_one_le

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_of_mem

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_minus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_minus

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_plus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_plus

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_minus_of_le_unitNearRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_minus_of_le_unitNearRadius

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_plus_of_le_unitNearRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.goodAt_plus_of_le_unitNearRadius

/--
info: 'CoreLean.Config.hasBlockMeanTransports_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hasBlockMeanTransports_of_plaqBoundHS

/--
info: 'CoreLean.Config.hasBlockMeanTransports_of_isNearTrivialWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hasBlockMeanTransports_of_isNearTrivialWith

/-! ### `Core.ConeMeanTransports` -/

/--
info: 'CoreLean.BlockHolonomies.mem_regB_of_bm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.mem_regB_of_bm

/--
info: 'CoreLean.BlockHolonomies.mem_regB_cPlus_of_bp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.mem_regB_cPlus_of_bp

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_of_goodAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_of_goodAt

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_of_goodAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_of_goodAt

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_of_plaqBoundHS

/--
info: 'CoreLean.MultiscaleAverages.cPlus_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.cPlus_up

/-! ### `Core.PairConcreteBridge` -/

/--
info: 'CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate

/--
info: 'CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate_of_isSymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.symOp_eq_symmCompOfNondegenerate_of_isSymm

/--
info: 'CoreLean.PairConcrete.H1_eq_blockFormInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.H1_eq_blockFormInverse

/--
info: 'CoreLean.PairConcrete.constraintOp_eq_comp_constraintMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.constraintOp_eq_comp_constraintMul

/-! ### `Core.PairMeanTransports` -/

/--
info: 'CoreLean.WilsonLoop.Scales.cast_mem_centresIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.cast_mem_centresIn_iff

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_centresIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_cast_centresIn

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_Mpow_centresIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_Mpow_centresIn

/--
info: 'CoreLean.WilsonLoop.Scales.meanTransportsConeBond_of_plaqDev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTransportsConeBond_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.Scales.meanTransportsConeSite_of_plaqDev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTransportsConeSite_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasMeanTransports_pairData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasMeanTransports_pairData

/--
info: 'CoreLean.WilsonLoop.Scales.isBlockClosed_centresIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isBlockClosed_centresIn

/--
info: 'CoreLean.WilsonLoop.meanTransportConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportConst_pos

/--
info: 'CoreLean.WilsonLoop.le_regAvgSmallConst_of_two_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.le_regAvgSmallConst_of_two_mul_le

/--
info: 'CoreLean.WilsonLoop.mul_le_one_of_le_meanTransportConst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mul_le_one_of_le_meanTransportConst

/--
info: 'CoreLean.WilsonLoop.Scales.centresIn_eq_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centresIn_eq_image

/-! ### `Core.SFCovBridge` -/

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_logM_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_logM_iff

/-! ### `Core.SequenceMeanTransports` -/

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_apply_eq_avgM_of_loopsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_apply_eq_avgM_of_loopsIn

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeBond_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeBond_zero

/--
info: 'CoreLean.WilsonLoop.meanTransportsConeSite_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.meanTransportsConeSite_zero

/-! ### `Core.SequenceTruncate` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_Ω

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_Ω_of_lt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_eq_self_of_Ω_succ_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_eq_self_of_Ω_succ_eq_empty

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_k' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_k

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toSeqDom_truncate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toSeqDom_truncate

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_Ω_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_Ω_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.torus_Ω_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.torus_Ω_of_lt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_torus

/--
info: 'CoreLean.WilsonLoop.DomainSeq.truncate_Ω_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.truncate_Ω_subset

/-! ### `Core.UnitCovariance` -/

/--
info: 'CoreLean.WilsonLoop.lieQuadForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieQuadForm_apply

/--
info: 'CoreLean.WilsonLoop.associated_lieQuadForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.associated_lieQuadForm

/--
info: 'CoreLean.WilsonLoop.unitRealForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRealForm_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_unitGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_unitGamma

/--
info: 'CoreLean.WilsonLoop.unitCovariance_eq_ringInverse_unitGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCovariance_eq_ringInverse_unitGamma

/--
info: 'CoreLean.WilsonLoop.unitGamma_mul_unitCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGamma_mul_unitCovariance

/--
info: 'CoreLean.WilsonLoop.unitCovariance_mul_unitGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCovariance_mul_unitGamma

/--
info: 'CoreLean.WilsonLoop.isProbabilityMeasure_unitGaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isProbabilityMeasure_unitGaussian

/--
info: 'CoreLean.WilsonLoop.map_unitGaussian_eq_multivariateGaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.map_unitGaussian_eq_multivariateGaussian

/--
info: 'CoreLean.WilsonLoop.fluctPairing_lieRestrict_le_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_lieRestrict_le_of_subset

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.lieForm_lieRestrict_unitProj_lieForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.lieForm_lieRestrict_unitProj_lieForm

/--
info: 'CoreLean.WilsonLoop.IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj

/--
info: 'CoreLean.WilsonLoop.UnitFormData.proj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.proj_apply

/--
info: 'CoreLean.WilsonLoop.fluctPairing_self_eq_sum_hs2_lieForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_self_eq_sum_hs2_lieForm

/--
info: 'CoreLean.WilsonLoop.fluctPairing_lieAd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctPairing_lieAd

/-! ### `Core.UnitForm` -/

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_apply

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_self

/--
info: 'CoreLean.WilsonLoop.layerEmbed_apply_of_scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerEmbed_apply_of_scale_eq

/--
info: 'CoreLean.WilsonLoop.layerEmbed_apply_of_scale_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerEmbed_apply_of_scale_ne

/--
info: 'CoreLean.WilsonLoop.unitFormBlock_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormBlock_apply

/--
info: 'CoreLean.WilsonLoop.unitFormCurrent_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormCurrent_apply

/--
info: 'CoreLean.WilsonLoop.unitForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_apply

/--
info: 'CoreLean.WilsonLoop.unitForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_self

/--
info: 'CoreLean.WilsonLoop.unitForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_comm

/--
info: 'CoreLean.WilsonLoop.isSymm_unitForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSymm_unitForm

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_apply_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_apply_congr_config

/-! ### `Core.UnitGaugeFixing` -/

/--
info: 'CoreLean.WilsonLoop.mem_blockPtsNonCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_blockPtsNonCentre

/--
info: 'CoreLean.WilsonLoop.unitTransport_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransport_def

/--
info: 'CoreLean.WilsonLoop.unitTransport_log_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransport_log_zero

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitTransportLin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitTransportLin

/--
info: 'CoreLean.WilsonLoop.unitTransportLin_oneC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransportLin_oneC

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_apply

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_self

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_comm

/--
info: 'CoreLean.WilsonLoop.isSymm_unitGaugeForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSymm_unitGaugeForm

/--
info: 'CoreLean.Config.hasBlockMeanTransports_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hasBlockMeanTransports_gauge_iff

/--
info: 'CoreLean.WilsonLoop.unitTransport_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransport_congr_config

/--
info: 'CoreLean.WilsonLoop.unitTransportLin_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransportLin_congr_config

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_congr_config

/--
info: 'CoreLean.RelativeAverage.quotG_eq_of_holG_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.quotG_eq_of_holG_eq

/--
info: 'CoreLean.RelativeAverage.trans_eq_of_holG_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.trans_eq_of_holG_eq

/-! ### `Core.UnitLattice` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitLattice_positivity' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitLattice_positivity

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitLattice_decay' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitLattice_decay

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitLattice_covariance' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitLattice_covariance

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef_starBonds' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef_starBonds

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_isRealUnitAverage_stepData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_isRealUnitAverage_stepData

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_le_unitForm_stepData_of_mem_regularFields' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_le_unitForm_stepData_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepData_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepData_gauge

/--
info: 'CoreLean.WilsonLoop.DomainSeq.siteGauge_stepData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.siteGauge_stepData

/-! ### `Core.UnitLatticeKernel` -/

/--
info: 'CoreLean.RetainedUnit.pairForm1_ofReal_im_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.pairForm1_ofReal_im_eq_zero

/--
info: 'CoreLean.RetainedUnit.UnitFormPreservesLie.im_unitForm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.UnitFormPreservesLie.im_unitForm_eq_zero

/--
info: 'CoreLean.RetainedUnit.exists_le_re_unitForm_of_isStepAt' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_le_re_unitForm_of_isStepAt

/--
info: 'CoreLean.RetainedUnit.exists_unitFormPreservesLie_of_isStepAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_unitFormPreservesLie_of_isStepAt

/--
info: 'CoreLean.RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt
