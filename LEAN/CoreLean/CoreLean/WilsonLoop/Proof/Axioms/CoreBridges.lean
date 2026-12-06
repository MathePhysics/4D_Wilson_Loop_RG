import CoreLean.WilsonLoop.Core.BondsIn
import CoreLean.WilsonLoop.Core.DeterminingSetBridge
import CoreLean.WilsonLoop.Core.LayerBondBridge
import CoreLean.WilsonLoop.Core.MinimalSequenceBridge
import CoreLean.WilsonLoop.Core.MultiscaleBridge
import CoreLean.WilsonLoop.Core.RegularDataBridge
import CoreLean.WilsonLoop.Core.SeqDomBridge
import CoreLean.WilsonLoop.Core.SequenceTorusBridge
import CoreLean.WilsonLoop.Core.SupportBridge
import CoreLean.WilsonLoop.Core.SupportedGaugeBridge
import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# Axiom guards: bridges to upstream's multiscale lattices (`Core/`)

`#guard_msgs` checks of `#print axioms` for the bridges of `CoreLean/WilsonLoop/Core/` to upstream's
sequences of domains on the torus (`Core/SeqDomBridge.lean`; the torus sequence as upstream's
sequence with one layer, `Core/SequenceTorusBridge.lean`), layer bonds
(`Core/LayerBondBridge.lean`), multiscale averages (`Core/MultiscaleBridge.lean`) and supports
(`Core/SupportBridge.lean`: reblocking, the wide collar, regular data on a support), the gauge
action (`Core/SupportedGaugeBridge.lean`), the determining set (`Core/DeterminingSetBridge.lean`),
and upstream's theorems on a support in the form used here (`Core/SupportedTheorems.lean`).  The
guards are grouped by the module which declares the result; each fails the build if the list of
axioms of the declaration changes.
-/

/-! ### `Core.BondsIn` -/

/--
info: 'CoreLean.Form1.mem_bondsIn_iff_mem_bondsOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_bondsIn_iff_mem_bondsOf

/--
info: 'CoreLean.Form1.bondsIn_eq_setOf_bondsOf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.bondsIn_eq_setOf_bondsOf

/--
info: 'CoreLean.WilsonLoop.coe_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coe_bondsIn

/-! ### `Core.DeterminingSetBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ups_crd_emb_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ups_crd_emb_centre

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_detSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_detSet_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff_mem_detGauges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.fixesDetermining_iff_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gaugeOfFine_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gaugeOfFine_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.DomainSeq.coe_gaugeOfFine_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.coe_gaugeOfFine_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff_toSupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_orbit_detGauges_iff_toSupported

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gaugeOfFine_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gaugeOfFine_apply

/-! ### `Core.LayerBondBridge` -/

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
info: 'CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toLBond_mem_retainedLayerBonds_iff

/--
info: 'CoreLean.WilsonLoop.Data.toLayer_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.toLayer_mem

/--
info: 'CoreLean.WilsonLoop.DomainSeq.emb_centre_bptSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.emb_centre_bptSite

/--
info: 'CoreLean.WilsonLoop.DomainSeq.crd_eq_cast_bptSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.crd_eq_cast_bptSite

/--
info: 'CoreLean.WilsonLoop.DomainSeq.centre_bptSite_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.centre_bptSite_mem

/-! ### `Core.MinimalSequenceBridge` -/

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_deep

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_deep_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_deep_add_one

/--
info: 'CoreLean.WilsonLoop.DomainSeq.gridSide_toSeqDom_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.gridSide_toSeqDom_pow

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isCubeUnion_toTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isCubeUnion_toTorus_iff

/--
info: 'CoreLean.WilsonLoop.toTorus_minimalDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toTorus_minimalDomain

/--
info: 'CoreLean.WilsonLoop.toSeqDom_minimalSeq_Ω' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSeqDom_minimalSeq_Ω

/--
info: 'CoreLean.WilsonLoop.toSeqDom_minimalSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSeqDom_minimalSeq

/--
info: 'CoreLean.WilsonLoop.toSeqDom_minimalSeq_detSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSeqDom_minimalSeq_detSet

/--
info: 'CoreLean.WilsonLoop.retainedSupportWideCollar_minimalSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.retainedSupportWideCollar_minimalSeq

/-! ### `Core.MultiscaleBridge` -/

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
info: 'CoreLean.MultiscaleAverages.two_le_nn' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.two_le_nn

/--
info: 'CoreLean.RelativeAverage.avgM_eq_avgG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.avgM_eq_avgG

/--
info: 'CoreLean.Config.blockAverage_eq_avgM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_eq_avgM

/--
info: 'CoreLean.MultiscaleAverages.Mcfg_LogM_eq_avgM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mcfg_LogM_eq_avgM

/--
info: 'CoreLean.MultiscaleAverages.Mpow_LogM_succ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MultiscaleAverages.Mpow_LogM_succ_apply

/--
info: 'CoreLean.WilsonLoop.Scales.up_cast_eq_cast_scaleSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.up_cast_eq_cast_scaleSite

/--
info: 'CoreLean.WilsonLoop.Scales.isGaugeField_Mpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isGaugeField_Mpow

/--
info: 'CoreLean.WilsonLoop.Scales.two_mul_blockRadius_add_one_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.two_mul_blockRadius_add_one_cast

/--
info: 'CoreLean.WilsonLoop.scaleSite_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.scaleSite_cast

/--
info: 'CoreLean.WilsonLoop.up_eq_cast_scaleSite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.up_eq_cast_scaleSite

/-! ### `Core.RegularDataBridge` -/

/--
info: 'CoreLean.WilsonLoop.Data.IsInteriorRegular.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.IsInteriorRegular.mono

/--
info: 'CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Ω_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Ω_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Γ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.levelPoint_cast_mem_Γ_iff

/-! ### `Core.SeqDomBridge` -/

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
info: 'CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le

/--
info: 'CoreLean.WilsonLoop.Scales.compl_toTorus_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.compl_toTorus_nonempty_iff

/--
info: 'CoreLean.WilsonLoop.Scales.exists_toTorus_eq_biUnion_cell' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.exists_toTorus_eq_biUnion_cell

/--
info: 'CoreLean.WilsonLoop.Scales.mem_lat_iff_exists_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_lat_iff_exists_centre

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_unionSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_unionSites

/--
info: 'CoreLean.WilsonLoop.Scales.toTorus_unionSites_of_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.toTorus_unionSites_of_mem_iff

/--
info: 'CoreLean.WilsonLoop.Scales.exists_mem_Δ_dist_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.exists_mem_Δ_dist_le

/--
info: 'CoreLean.WilsonLoop.Scales.le_setDist_compl_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.le_setDist_compl_toTorus

/--
info: 'CoreLean.WilsonLoop.Scales.setDist_compl_toTorus_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.setDist_compl_toTorus_le

/--
info: 'CoreLean.WilsonLoop.Scales.exists_setDist_compl_toTorus_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.exists_setDist_compl_toTorus_eq

/--
info: 'CoreLean.WilsonLoop.Scales.le_setDist_compl_toTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.le_setDist_compl_toTorus_iff

/--
info: 'CoreLean.WilsonLoop.Scales.lt_setDist_compl_toTorus_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.lt_setDist_compl_toTorus_iff

/-! ### `Core.SequenceTorusBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toSeqDom_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toSeqDom_torus

/-! ### `Core.SupportBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.toSeqDom_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.toSeqDom_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerBonds_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerBonds_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layerPlaquettes_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layerPlaquettes_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.layer_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.layer_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isRegularData_reblock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isRegularData_reblock_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.regularFields_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.regularFields_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.fieldsWithData_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.fieldsWithData_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.constraintSet_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.constraintSet_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isMinimal_reblock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isMinimal_reblock_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isCritical_reblock_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isCritical_reblock_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.detGauges_reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.detGauges_reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ef_preimage_toTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ef_preimage_toTorus

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.retainedSupportWideCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.retainedSupportWideCollar

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.isRegularData_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.isRegularData_iff

/--
info: 'CoreLean.WilsonLoop.UpstreamSupportAt.two_mul_L_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UpstreamSupportAt.two_mul_L_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.upstreamSupportAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.upstreamSupportAt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.ten_mul_lt_toSeqDom_reblock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.ten_mul_lt_toSeqDom_reblock

/--
info: 'CoreLean.WilsonLoop.UpstreamSupportAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UpstreamSupportAt.mono

/--
info: 'CoreLean.WilsonLoop.HoldsOnCollaredAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnCollaredAt.mono

/--
info: 'CoreLean.WilsonLoop.HoldsOnCollaredAt.and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnCollaredAt.and

/-! ### `Core.SupportedGaugeBridge` -/

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_gauge

/-! ### `Core.SupportedTheorems` -/

/--
info: 'CoreLean.Lattices.SeqDom.torus_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.torus_L

/--
info: 'CoreLean.WilsonLoop.UpstreamSupportAt.supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UpstreamSupportAt.supportCollar

/--
info: 'CoreLean.WilsonLoop.exists_supportedCriticalRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedCriticalRegular

/--
info: 'CoreLean.WilsonLoop.exists_supportedMinimiser' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedMinimiser

/--
info: 'CoreLean.WilsonLoop.exists_supportedOrbitComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedOrbitComparison

/--
info: 'CoreLean.RetainedVariational.mem_supportedDataFibre_layerData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.mem_supportedDataFibre_layerData

/--
info: 'CoreLean.WilsonLoop.exists_supportedCriticalField_gaugeSupportedConfig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedCriticalField_gaugeSupportedConfig
