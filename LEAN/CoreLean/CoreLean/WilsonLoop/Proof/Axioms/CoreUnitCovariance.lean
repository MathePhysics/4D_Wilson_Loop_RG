import CoreLean.WilsonLoop.Core.UnitCovarianceBridge
import CoreLean.WilsonLoop.Core.UnitFormBridge
import CoreLean.WilsonLoop.Core.UnitFormCovariance
import CoreLean.WilsonLoop.Core.UnitMapsCovariance

/-!
# Axiom guards: our covariance of the unit lattice and upstream's matrices

The results identifying our coordinate-free covariance of the unit lattice (`unitRealForm`,
`unitGamma`, `unitCovariance`, `unitGaussian`, `Core/UnitCovariance.lean`) with upstream's
matrices `GamC`, `GamR`, `covU` and its Gaussian measure `gaussU` (`RetainedUnitCovariance.lean`)
in upstream's coordinates (`Core/UnitCovarianceBridge.lean`; Core, `def:unit-form`(iii)).  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
-/

/-! ### `Core.UnitCovarianceBridge` -/

/--
info: 'CoreLean.RetainedUnit.CoordSetting.restrictStar_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.restrictStar_eq_self

/--
info: 'CoreLean.RetainedUnit.unitQ_cast_apply_eq_Qt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitQ_cast_apply_eq_Qt

/--
info: 'CoreLean.RetainedUnit.cast_Cmap_eq_unitProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.cast_Cmap_eq_unitProj

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.cast_Cmap_eq_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.cast_Cmap_eq_proj

/--
info: 'CoreLean.RetainedUnit.isOrthonormalCoords_unitCoords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.isOrthonormalCoords_unitCoords

/--
info: 'CoreLean.RetainedUnit.unitCoords_symm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitCoords_symm_single

/--
info: 'CoreLean.RetainedUnit.lieForm_unitCoords_symm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.lieForm_unitCoords_symm_single

/--
info: 'CoreLean.RetainedUnit.lieForm_unitCoords_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.lieForm_unitCoords_symm

/--
info: 'CoreLean.RetainedUnit.fld_apply_of_notMem_bStar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.fld_apply_of_notMem_bStar

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.cast_Cmap_fld' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.cast_Cmap_fld

/--
info: 'CoreLean.RetainedUnit.GamC_eq_unitForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.GamC_eq_unitForm

/--
info: 'CoreLean.RetainedUnit.GamR_eq_toMatrix'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.GamR_eq_toMatrix'

/--
info: 'CoreLean.RetainedUnit.GamR_eq_toMatrix'_unitGamma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.GamR_eq_toMatrix'_unitGamma

/--
info: 'CoreLean.RetainedUnit.posDef_GamR_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.posDef_GamR_iff

/--
info: 'CoreLean.RetainedUnit.toMatrix'_unitCovariance_eq_inv_GamR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.toMatrix'_unitCovariance_eq_inv_GamR

/--
info: 'CoreLean.RetainedUnit.covU_eq_map_toMatrix'_unitCovariance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.covU_eq_map_toMatrix'_unitCovariance

/--
info: 'CoreLean.RetainedUnit.map_unitGaussian_eq_gaussU' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.map_unitGaussian_eq_gaussU

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamC_eq_unitForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamC_eq_unitForm

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamR_eq_toMatrix'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamR_eq_toMatrix'

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.covU_eq_map_toMatrix'_unitCovariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.covU_eq_map_toMatrix'_unitCovariance

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.map_unitGaussian_eq_gaussU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.map_unitGaussian_eq_gaussU

/--
info: 'CoreLean.RetainedUnit.mem_bStarLUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.mem_bStarLUnit

/--
info: 'CoreLean.RetainedUnit.coe_bStarLEquiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.coe_bStarLEquiv_apply

/--
info: 'CoreLean.RetainedUnit.unitCoords_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitCoords_apply

/--
info: 'CoreLean.RetainedUnit.mem_bO_of_mem_bStarL_of_bset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.mem_bO_of_mem_bStarL_of_bset

/--
info: 'CoreLean.RetainedUnit.mem_bO_of_mem_bStarL_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.mem_bO_of_mem_bStarL_of_subset

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.Cmap_fld_apply_of_notMem_bO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.Cmap_fld_apply_of_notMem_bO

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamR_eq_toMatrix'_unitGamma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.GamR_eq_toMatrix'_unitGamma

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.posDef_GamR_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.posDef_GamR_iff

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.toMatrix'_unitCovariance_eq_inv_GamR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.toMatrix'_unitCovariance_eq_inv_GamR

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.unitQ_config_apply_eq_Qt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.unitQ_config_apply_eq_Qt

/-! ### `Core.UnitFormBridge` -/

/--
info: 'CoreLean.RelativeAverage.Qpl_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.Qpl_cast

/-! ### `Core.UnitFormCovariance` -/

/--
info: 'CoreLean.MultiscaleAverages.Mpow_inBall_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_inBall_gauge

/--
info: 'CoreLean.PairConcrete.Data.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.gauge

/--
info: 'CoreLean.PairConcrete.Data.H1_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.H1_gauge

/--
info: 'CoreLean.PairConcrete.Data.blockOperator_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.blockOperator_gauge

/--
info: 'CoreLean.SequenceIndex.pairLB_Ad' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceIndex.pairLB_Ad

/--
info: 'CoreLean.WilsonLoop.UnitFormData.gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.gauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.siteGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.siteGauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.siteGauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.siteGauge_apply

/--
info: 'CoreLean.WilsonLoop.UnitFormData.siteGauge_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.siteGauge_mem

/--
info: 'CoreLean.WilsonLoop.UnitFormData.pair_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.pair_gauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.embed_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.embed_gauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.config_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.config_gauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.embed_siteGauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.embed_siteGauge

/--
info: 'CoreLean.WilsonLoop.unitFormBlock_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormBlock_gauge

/--
info: 'CoreLean.WilsonLoop.unitFormCurrent_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormCurrent_gauge

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_config_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_config_gauge

/--
info: 'CoreLean.WilsonLoop.unitForm_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_gauge

/--
info: 'CoreLean.WilsonLoop.UnitFormData.proj_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.proj_gauge

/--
info: 'CoreLean.WilsonLoop.unitRealForm_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRealForm_gauge

/--
info: 'CoreLean.WilsonLoop.unitGamma_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGamma_gauge

/--
info: 'CoreLean.WilsonLoop.unitCovariance_gauge' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCovariance_gauge

/--
info: 'CoreLean.MultiscaleAverages.Mpow_gauge_of_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_gauge_of_conj

/-! ### `Core.UnitMapsCovariance` -/

/--
info: 'CoreLean.WilsonLoop.unitC_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_gauge

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_gauge

/--
info: 'CoreLean.WilsonLoop.ringInverse_unitQc_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.ringInverse_unitQc_gauge

/--
info: 'CoreLean.WilsonLoop.unitH_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_gauge

/--
info: 'CoreLean.WilsonLoop.unitProj_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_gauge

/--
info: 'CoreLean.WilsonLoop.unitTransportLin_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransportLin_gauge

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_gauge
