import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.ContinuousMonoidHom
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Multiset
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Order
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Real
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Determinant
import CoreLean.WilsonLoop.ForMathlib.Topology.FiberArgmin
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.Contracting
import CoreLean.WilsonLoop.ForMathlib.Topology.Polish
import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable

/-!
# Axiom guards: general lemmas, topology

`#guard_msgs` checks of `#print axioms` for the results of the folder `Topology/` of
`CoreLean/WilsonLoop/ForMathlib/`, lemmas within Mathlib's scope which Mathlib does not state.
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Topology.Algebra.ContinuousMonoidHom` -/

/--
info: 'ContinuousAddEquiv.coe_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.coe_prodCongr

/--
info: 'ContinuousAddEquiv.prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.prodCongr

/--
info: 'ContinuousAddEquiv.prodCongr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousAddEquiv.prodCongr_symm

/--
info: 'ContinuousMulEquiv.coe_prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.coe_prodCongr

/--
info: 'ContinuousMulEquiv.prodCongr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.prodCongr

/--
info: 'ContinuousMulEquiv.prodCongr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousMulEquiv.prodCongr_symm

/-! ### `ForMathlib.Topology.Algebra.InfiniteSum.Multiset` -/

/--
info: 'Multiset.tsum_eq_tsum_sum_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.tsum_eq_tsum_sum_sym

/--
info: 'Multiset.summable_of_summable_sum_sym' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.summable_of_summable_sum_sym

/--
info: 'Multiset.summable_of_sum_sym_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.summable_of_sum_sym_succ_le

/--
info: 'Multiset.tsum_le_of_sum_sym_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.tsum_le_of_sum_sym_succ_le

/--
info: 'Multiset.summable_of_tsum_map_val_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.summable_of_tsum_map_val_le

/--
info: 'Multiset.tsum_le_of_tsum_map_val_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Multiset.tsum_le_of_tsum_map_val_le

/-! ### `ForMathlib.Topology.Algebra.InfiniteSum.Order` -/

/--
info: 'Summable.sum_le_tsum_subtype' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Summable.sum_le_tsum_subtype

/-! ### `ForMathlib.Topology.Algebra.InfiniteSum.Real` -/

/--
info: 'Summable.of_finite_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Summable.of_finite_cover

/-! ### `ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible` -/

/--
info: 'ContinuousLinearMap.isInvertible_iff_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.isInvertible_iff_isUnit

/--
info: 'ContinuousLinearMap.IsInvertible.isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.IsInvertible.isUnit

/--
info: 'IsUnit.isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms IsUnit.isInvertible

/--
info: 'ContinuousLinearEquiv.val_toUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.val_toUnit

/--
info: 'ContinuousLinearEquiv.val_inv_toUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearEquiv.val_inv_toUnit

/-! ### `ForMathlib.Topology.Algebra.Module.Determinant` -/

/--
info: 'LinearMap.continuous_det_one_sub_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.continuous_det_one_sub_smul

/--
info: 'LinearMap.det_one_sub_pos_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_one_sub_pos_of_injective

/--
info: 'LinearMap.det_one_sub_pos_of_norm_comp_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_one_sub_pos_of_norm_comp_le

/--
info: 'LinearMap.det_one_sub_pos_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_one_sub_pos_of_norm_le

/-! ### `ForMathlib.Topology.FiberArgmin` -/

/--
info: 'SetRel.isClosed_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_preimage

/--
info: 'SetRel.isClosed_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isClosed_dom

/--
info: 'SetRel.fiberArgmin_nonempty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgmin_nonempty_iff

/--
info: 'SetRel.isCompact_fiberArgmin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.isCompact_fiberArgmin

/--
info: 'SetRel.lowerSemicontinuous_fiberInf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.lowerSemicontinuous_fiberInf

/--
info: 'SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberSublevelSup_eq_fiberArgminSupOrTop

/--
info: 'SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.iInf_fiberNearMinSup_eq_fiberArgminSup

/--
info: 'SetRel.fiberArgminSupOrTop_eq_of_equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.fiberArgminSupOrTop_eq_of_equiv

/--
info: 'SetRel.mem_fiberArgmin' does not depend on any axioms
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin

/--
info: 'SetRel.mem_fiberArgmin_iff_isMinOn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms SetRel.mem_fiberArgmin_iff_isMinOn

/-! ### `ForMathlib.Topology.MetricSpace.Contracting` -/

/--
info: 'LipschitzOnWith.dist_le_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LipschitzOnWith.dist_le_of_isFixedPt

/--
info: 'continuousAt_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_of_isFixedPt_of_lipschitzOnWith

/--
info: 'LipschitzOnWith.mem_of_isFixedPt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LipschitzOnWith.mem_of_isFixedPt

/--
info: 'tendsto_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_of_isFixedPt_of_lipschitzOnWith

/--
info: 'continuousWithinAt_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuousWithinAt_of_isFixedPt_of_lipschitzOnWith

/--
info: 'continuousOn_of_isFixedPt_of_lipschitzOnWith' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_of_isFixedPt_of_lipschitzOnWith

/-! ### `ForMathlib.Topology.Polish` -/

/--
info: 'PolishSpace.of_compactSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms PolishSpace.of_compactSpace

/--
info: 'Units.instMetrizableSpace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.instMetrizableSpace

/-! ### `ForMathlib.Topology.SecondCountable` -/

/--
info: 'Units.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Units.instSecondCountableTopology

/--
info: 'MulOpposite.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MulOpposite.instSecondCountableTopology

/--
info: 'Matrix.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.instSecondCountableTopology

/--
info: 'Subtype.instSecondCountableTopology' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Subtype.instSecondCountableTopology
