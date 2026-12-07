import CoreLean.WilsonLoop.Core.BlockMeanTransports
import CoreLean.WilsonLoop.Core.MeanTransport

/-!
# Axiom guards: the mean transport rule of the Core (`Core/MeanTransport.lean`)

Guards for the radius of the domain of the mean (`def:group-mean`(i), `lem:group-mean`), the mean
transports and their domain (`def:group-mean`(ii)) and the mean transport rule `m`
(`def:transports`), declared in `Core/MeanTransport.lean`, and the sharp criteria for upstream's
`GoodAt` (`Core/BlockMeanTransports.lean`; the other results of that file are guarded in
`Proof/Axioms/CoreUnitForm.lean`).  All are proved from the three standard
axioms.  Each guard fails the build if the list of axioms of the declaration changes.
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
info: 'CoreLean.GaugeGroup.meanRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadius

/--
info: 'CoreLean.GaugeGroup.isMeanRadius_meanRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.isMeanRadius_meanRadius

/--
info: 'CoreLean.GaugeGroup.meanRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadius_pos

/--
info: 'CoreLean.RelativeAverage.trans_gauge_of_norm_quotG_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.trans_gauge_of_norm_quotG_sub_one_le

/--
info: 'CoreLean.RelativeAverage.continuous_quotG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuous_quotG

/--
info: 'CoreLean.RelativeAverage.isClosed_setOf_norm_quotG_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.isClosed_setOf_norm_quotG_sub_one_le

/--
info: 'CoreLean.RelativeAverage.continuousOn_trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuousOn_trans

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
info: 'CoreLean.WilsonLoop.Scales.norm_expsG_le_of_meanDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.norm_expsG_le_of_meanDomain

/--
info: 'CoreLean.RelativeAverage.meanTransportChartAt_of_norm_quotG_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.meanTransportChartAt_of_norm_quotG_sub_one_le

/--
info: 'CoreLean.WilsonLoop.Scales.MeanDomainOnBlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.MeanDomainOnBlock

/--
info: 'CoreLean.WilsonLoop.Scales.norm_quotG_sub_one_le_of_meanDomainOnBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.norm_quotG_sub_one_le_of_meanDomainOnBlock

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
info: 'CoreLean.GaugeGroup.meanRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadius_eq

/--
info: 'CoreLean.GaugeGroup.meanRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadius_le

/--
info: 'CoreLean.RelativeAverage.continuousOn_trans_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.continuousOn_trans_of_le

/--
info: 'CoreLean.GaugeGroup.meanRadius_eq_meanRadiusOf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.meanRadius_eq_meanRadiusOf

/--
info: 'CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.plaqBoundHS_regB_blockCentre_of_plaqDev_le
