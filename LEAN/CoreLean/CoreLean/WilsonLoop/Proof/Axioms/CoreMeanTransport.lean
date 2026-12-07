import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.MeanDomain
import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# Axiom guards: the mean transport rule of the Core (`Core/MeanTransport.lean`)

Guards for the domain of the mean (`def:group-mean`(i), `Core/MeanDomain.lean`), the radius of
the domain of the mean (`lem:group-mean`), the mean transports (`def:group-mean`(ii)) and the mean
transport rule `m` (`def:transports`), declared in `Core/MeanTransport.lean`, and the sharp
criteria for upstream's `GoodAt` (`Core/BlockMeanTransports.lean`; the other results of that file
are guarded in `Proof/Axioms/CoreUnitForm.lean`).  All are proved from the three standard axioms.
Each guard fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.BlockMeanTransports` -/

/--
info: 'CoreLean.RelativeAverage.norm_expsG_apply_le_neg_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_expsG_apply_le_neg_log

/--
info: 'CoreLean.RelativeAverage.norm_expsG_apply_le_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_expsG_apply_le_div

/--
info: 'CoreLean.RelativeAverage.norm_expsG_apply_le_div_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_expsG_apply_le_div_of_le

/--
info: 'CoreLean.RelativeAverage.goodAt_of_norm_quotG_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_of_norm_quotG_sub_one_le

/--
info: 'CoreLean.RelativeAverage.one_div_1025_le_one_sub_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.one_div_1025_le_one_sub_exp

/--
info: 'CoreLean.RelativeAverage.quotG_eq_exp_expsG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.quotG_eq_exp_expsG

/--
info: 'CoreLean.RelativeAverage.norm_quotG_sub_one_le_exp_norm_expsG_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.norm_quotG_sub_one_le_exp_norm_expsG_sub_one

/-! ### `Core.MeanDomain` -/

/--
info: 'CoreLean.RelativeAverage.MeanDomainAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.MeanDomainAt

/--
info: 'CoreLean.RelativeAverage.MeanDomainAt.norm_quotG_sub_one_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.MeanDomainAt.norm_quotG_sub_one_lt

/--
info: 'CoreLean.RelativeAverage.MeanDomainAt.norm_expsG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.MeanDomainAt.norm_expsG_le

/--
info: 'CoreLean.RelativeAverage.MeanDomainAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.MeanDomainAt.mono

/--
info: 'CoreLean.RelativeAverage.MeanDomainAt.norm_quotG_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.MeanDomainAt.norm_quotG_sub_one_le

/--
info: 'CoreLean.RelativeAverage.meanDomainAt_iff_exists_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanDomainAt_iff_exists_exp

/--
info: 'CoreLean.RelativeAverage.meanDomainAt_of_norm_quotG_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanDomainAt_of_norm_quotG_sub_one_le

/--
info: 'CoreLean.RelativeAverage.meanDomainAt_iff_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanDomainAt_iff_of_lt

/--
info: 'CoreLean.RelativeAverage.meanDomainAt_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanDomainAt_congr

/--
info: 'CoreLean.RelativeAverage.goodAt_of_forall_meanDomainAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.goodAt_of_forall_meanDomainAt

/--
info: 'CoreLean.RelativeAverage.meanDomainAt_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanDomainAt_gauge_iff

/--
info: 'CoreLean.RelativeAverage.meanTransportChartAt_iff_forall_meanDomainAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanTransportChartAt_iff_forall_meanDomainAt

/--
info: 'CoreLean.MeanTransports.lipschitzOnWith_meanV' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.MeanTransports.lipschitzOnWith_meanV

/--
info: 'CoreLean.RelativeAverage.trans_gauge_of_meanDomainAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.trans_gauge_of_meanDomainAt

/--
info: 'CoreLean.RelativeAverage.continuous_quotG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuous_quotG

/--
info: 'CoreLean.RelativeAverage.continuousOn_expsG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuousOn_expsG_apply

/--
info: 'CoreLean.RelativeAverage.isClosed_setOf_meanDomainAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.isClosed_setOf_meanDomainAt

/--
info: 'CoreLean.RelativeAverage.continuousOn_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuousOn_trans

/-! ### `Core.MeanTransport` -/

/--
info: 'CoreLean.GaugeGroup.IsMeanRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsMeanRadius

/--
info: 'CoreLean.GaugeGroup.IsMeanRadius.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsMeanRadius.mono

/--
info: 'CoreLean.GaugeGroup.exists_isMeanRadius_of_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.exists_isMeanRadius_of_isClosed

/--
info: 'CoreLean.GaugeGroup.exists_isMeanRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.exists_isMeanRadius

/--
info: 'CoreLean.WilsonLoop.Scales.blockPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockPt

/--
info: 'CoreLean.WilsonLoop.Scales.offP_blockPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.offP_blockPt

/--
info: 'CoreLean.WilsonLoop.Scales.ofs_offP_blockPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.ofs_offP_blockPt

/--
info: 'CoreLean.WilsonLoop.Scales.blockPt_of_blockCentre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockPt_of_blockCentre_eq

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans

/--
info: 'CoreLean.WilsonLoop.Scales.MeanDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.MeanDomain

/--
info: 'CoreLean.WilsonLoop.Scales.MeanDomain.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.MeanDomain.mono

/--
info: 'CoreLean.WilsonLoop.Scales.meanDomain_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanDomain_gauge_iff

/--
info: 'CoreLean.WilsonLoop.Scales.isClosed_setOf_meanDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.isClosed_setOf_meanDomain

/--
info: 'CoreLean.WilsonLoop.Scales.meanDomain_of_blockCentre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanDomain_of_blockCentre_eq

/--
info: 'CoreLean.WilsonLoop.Scales.meanDomain_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanDomain_congr

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans_congr

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans_gauge

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans_of_blockCentre_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans_of_blockCentre_eq

/--
info: 'CoreLean.WilsonLoop.Scales.continuousOn_meanTrans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.continuousOn_meanTrans

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans_mem

/--
info: 'CoreLean.WilsonLoop.TransportRule.meanOfRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.meanOfRadius

/--
info: 'CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_of_meanDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_of_meanDomain

/--
info: 'CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_of_not_meanDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_of_not_meanDomain

/--
info: 'CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.meanOfRadius_transport_eq

/--
info: 'CoreLean.WilsonLoop.TransportRule.mean' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.mean

/--
info: 'CoreLean.WilsonLoop.TransportRule.mean_transport_of_meanDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.mean_transport_of_meanDomain

/--
info: 'CoreLean.WilsonLoop.TransportRule.mean_transport_of_not_meanDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.mean_transport_of_not_meanDomain

/--
info: 'CoreLean.GaugeGroup.IsMeanRadius.le_inv_1024' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsMeanRadius.le_inv_1024

/--
info: 'CoreLean.WilsonLoop.Scales.holG_blockCentre_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.holG_blockCentre_congr

/--
info: 'CoreLean.WilsonLoop.Scales.meanTrans_eq_blockTransport' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTrans_eq_blockTransport

/--
info: 'CoreLean.WilsonLoop.Scales.meanDomain_of_plaqBoundHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanDomain_of_plaqBoundHS

/--
info: 'CoreLean.WilsonLoop.Scales.blockPt_ofs_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockPt_ofs_blockCentre

/--
info: 'CoreLean.WilsonLoop.Scales.MeanDomainOnBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.MeanDomainOnBlock

/--
info: 'CoreLean.WilsonLoop.Scales.goodAt_of_meanDomainOnBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.goodAt_of_meanDomainOnBlock

/--
info: 'CoreLean.WilsonLoop.Scales.meanTransportChartAt_of_meanDomainOnBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanTransportChartAt_of_meanDomainOnBlock

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.trans_mem_of_norm_expsG_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.trans_mem_of_norm_expsG_le

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.trans_mem_of_norm_quotG_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.trans_mem_of_norm_quotG_sub_one_le

/--
info: 'CoreLean.GaugeGroup.IsLogRadius.isMeanRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.IsLogRadius.isMeanRadius

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le

/--
info: 'CoreLean.WilsonLoop.Scales.meanDomainAt_of_meanDomainOnBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.meanDomainAt_of_meanDomainOnBlock
