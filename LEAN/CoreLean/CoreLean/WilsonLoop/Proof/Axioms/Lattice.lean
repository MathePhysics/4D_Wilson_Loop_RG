import CoreLean.WilsonLoop.Lattice
import CoreLean.WilsonLoop.Lattice.AxialGauge
import CoreLean.WilsonLoop.Lattice.ConfigCast
import CoreLean.WilsonLoop.Lattice.ConfigCastSupport
import CoreLean.WilsonLoop.Lattice.ConfigHol
import CoreLean.WilsonLoop.Lattice.CurrentLie
import CoreLean.WilsonLoop.Lattice.GField
import CoreLean.WilsonLoop.Lattice.GFieldCast
import CoreLean.WilsonLoop.Lattice.GFieldConfig
import CoreLean.WilsonLoop.Lattice.GaugeTransform
import CoreLean.WilsonLoop.Lattice.Glue
import CoreLean.WilsonLoop.Lattice.PlaqIn
import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# Axiom guards: lattice gauge fields (`Lattice/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/Lattice.lean`
and `CoreLean/WilsonLoop/Lattice/`: gauge fields, gauge transformations, the axial gauge in a
box, the transport of configurations and fields along an equality of sizes, the parallel
transport of configurations near the identity, the plaquettes with corners in a set, and the
action term, curvature and current of trivial plaquettes.  The guards are grouped by the module
which declares the result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Lattice` -/

/--
info: 'CoreLean.WilsonLoop.GField.isGaugeField_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.isGaugeField_toConfig

/-! ### `Lattice.AxialGauge` -/

/--
info: 'CoreLean.WilsonLoop.LatticeBox.offset_ofs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.offset_ofs

/--
info: 'CoreLean.WilsonLoop.LatticeBox.mem_sites_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.mem_sites_iff

/--
info: 'CoreLean.WilsonLoop.LatticeBox.one_le_side_of_inCube' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.one_le_side_of_inCube

/--
info: 'CoreLean.WilsonLoop.LatticeBox.nonneg_of_plaqBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.nonneg_of_plaqBound

/--
info: 'CoreLean.WilsonLoop.LatticeBox.one_le_side_of_isBond' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.one_le_side_of_isBond

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_val_pos_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_val_pos_sub_one_le

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_val_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_val_sub_one_le

/--
info: 'CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_hol_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.norm_axialGauge_smul_hol_sub_one_le

/--
info: 'CoreLean.WilsonLoop.LatticeBox.axialGauge_smul_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.LatticeBox.axialGauge_smul_hol

/--
info: 'CoreLean.LatticePaths.Chain.isPathFromTo_endpt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.Chain.isPathFromTo_endpt

/-! ### `Lattice.ConfigCast` -/

/--
info: 'CoreLean.Config.cast_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_apply

/--
info: 'CoreLean.Site.cast_eq_natCast_val' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_eq_natCast_val

/--
info: 'CoreLean.Site.cast_add' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_add

/--
info: 'CoreLean.Site.cast_unit' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_unit

/--
info: 'CoreLean.Site.cast_cast' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_cast

/--
info: 'CoreLean.Site.cast_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_injective

/--
info: 'CoreLean.Config.cast_apply_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_apply_cast

/--
info: 'CoreLean.Site.val_cast_apply' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.val_cast_apply

/--
info: 'CoreLean.Site.sum_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.sum_cast

/--
info: 'CoreLean.Site.forall_cast' does not depend on any axioms
-/
#guard_msgs in
#print axioms CoreLean.Site.forall_cast

/--
info: 'CoreLean.Site.image_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.image_cast

/--
info: 'CoreLean.Config.cast_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_gauge

/--
info: 'CoreLean.plaq_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.plaq_cast

/--
info: 'CoreLean.actionTerm_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.actionTerm_cast

/--
info: 'CoreLean.Site.range_cast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.range_cast

/--
info: 'CoreLean.Site.image_cast_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.image_cast_univ

/--
info: 'CoreLean.action_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.action_cast

/--
info: 'CoreLean.Site.cast_natCast' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_natCast

/--
info: 'CoreLean.Form1.cast_rfl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_rfl

/--
info: 'CoreLean.Form1.cast_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_cast

/--
info: 'CoreLean.Form1.cast_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_apply

/--
info: 'CoreLean.Form1.cast_apply_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_apply_cast

/--
info: 'CoreLean.Form1.castₗ_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.castₗ_apply

/--
info: 'CoreLean.Form1.cast_adF1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_adF1

/--
info: 'CoreLean.Config.cast_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_one

/--
info: 'CoreLean.Site.castEquiv_apply' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.castEquiv_apply

/--
info: 'CoreLean.Site.castEquiv_trans' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.castEquiv_trans

/--
info: 'CoreLean.Site.bondCastEquiv_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.bondCastEquiv_apply

/--
info: 'CoreLean.Site.bondCastEquiv_trans' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.bondCastEquiv_trans

/--
info: 'CoreLean.Form1.sum_cast_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.sum_cast_apply

/-! ### `Lattice.ConfigCastSupport` -/

/--
info: 'CoreLean.LatticePaths.plaqIn_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.plaqIn_image_cast

/--
info: 'CoreLean.SupportCont.six_plaqIn_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SupportCont.six_plaqIn_image_cast

/--
info: 'CoreLean.SequenceOperators.cast_mem_bondsOf_image_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.cast_mem_bondsOf_image_cast

/--
info: 'CoreLean.BlockHolonomies.plaqBoundHS_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockHolonomies.plaqBoundHS_cast_iff

/--
info: 'CoreLean.current_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.current_cast

/--
info: 'CoreLean.Site.cast_ofs' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Site.cast_ofs

/--
info: 'CoreLean.RelativeAverage.trans_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.trans_cast

/--
info: 'CoreLean.Form1.cast_current' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.cast_current

/-! ### `Lattice.ConfigHol` -/

/--
info: 'CoreLean.Config.coe_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.coe_hol

/--
info: 'CoreLean.Config.val_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.val_one

/--
info: 'CoreLean.Config.hol_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.hol_one

/--
info: 'CoreLean.Config.continuousAt_hol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.continuousAt_hol

/--
info: 'CoreLean.Config.norm_val_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.norm_val_sub_one_le

/--
info: 'CoreLean.Config.norm_hol_sub_one_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.norm_hol_sub_one_le_pow

/--
info: 'CoreLean.Config.norm_hol_sub_one_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.norm_hol_sub_one_le_exp

/-! ### `Lattice.CurrentLie` -/

/--
info: 'CoreLean.WilsonLoop.curv_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curv_mem_lie_of_isGField

/--
info: 'CoreLean.WilsonLoop.current_mem_lie_of_isGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.current_mem_lie_of_isGField

/-! ### `Lattice.GField` -/

/--
info: 'CoreLean.WilsonLoop.GField.ext' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.ext

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_injective

/--
info: 'CoreLean.WilsonLoop.GField.hol_cons' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hol_cons

/--
info: 'CoreLean.WilsonLoop.GField.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.GField.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_eq_smul

/--
info: 'CoreLean.WilsonLoop.GField.gauge_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_one

/--
info: 'CoreLean.WilsonLoop.GField.gauge_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.gauge_gauge

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_smul

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_smul_eq_gauge

/--
info: 'CoreLean.WilsonLoop.GField.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.val_smul

/--
info: 'CoreLean.WilsonLoop.GField.hol_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.hol_smul

/--
info: 'CoreLean.WilsonLoop.Loop.hol_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Loop.hol_smul

/--
info: 'CoreLean.WilsonLoop.Ensemble.observable_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Ensemble.observable_smul

/--
info: 'CoreLean.WilsonLoop.GField.val_eq_of_forall_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.val_eq_of_forall_pos

/--
info: 'CoreLean.Config.val_eq_of_forall_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.val_eq_of_forall_pos

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_one

/-! ### `Lattice.GFieldCast` -/

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_cast

/--
info: 'CoreLean.WilsonLoop.GField.cast_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.cast_one

/-! ### `Lattice.GFieldConfig` -/

/--
info: 'CoreLean.LatticeKappa.isGField_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticeKappa.isGField_cast

/--
info: 'CoreLean.WilsonLoop.GField.isGField_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.isGField_toConfig

/--
info: 'CoreLean.WilsonLoop.GField.range_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.range_toConfig

/--
info: 'CoreLean.WilsonLoop.GField.equivIsGField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.equivIsGField

/--
info: 'CoreLean.WilsonLoop.GField.ofConfig_toConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.ofConfig_toConfig

/-! ### `Lattice.GaugeTransform` -/

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.ext' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.ext

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.comp_smul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.comp_smul

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.smul_apply_eq_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.smul_apply_eq_iff

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.continuous_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.continuous_apply

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_apply

/--
info: 'CoreLean.Config.smul_eq_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.smul_eq_gauge

/--
info: 'CoreLean.Config.gauge_eq_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.gauge_eq_smul

/--
info: 'CoreLean.Config.val_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.val_smul

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.smul_def' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.smul_def

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.map_id' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.map_id

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.map_comp' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.map_comp

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_coe

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.measurable_ofFun' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.measurable_ofFun

/--
info: 'CoreLean.WilsonLoop.GaugeTransform.equivFun_apply' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GaugeTransform.equivFun_apply

/-! ### `Lattice.Glue` -/

/--
info: 'CoreLean.WilsonLoop.GField.measurePreserving_splitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.measurePreserving_splitEquiv

/--
info: 'CoreLean.WilsonLoop.GField.measurable_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.measurable_glue

/--
info: 'CoreLean.WilsonLoop.GField.restrict_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.restrict_glue

/--
info: 'CoreLean.WilsonLoop.GField.glue_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.glue_restrict

/--
info: 'CoreLean.WilsonLoop.GField.continuous_glue' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.continuous_glue

/--
info: 'CoreLean.WilsonLoop.GField.continuous_glue_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.continuous_glue_left

/--
info: 'CoreLean.WilsonLoop.GField.continuous_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.continuous_restrict

/-! ### `Lattice.PlaqIn` -/

/--
info: 'CoreLean.LatticePaths.PlaqIn.mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.PlaqIn.mono

/--
info: 'CoreLean.LatticePaths.PlaqIn.swap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.PlaqIn.swap

/--
info: 'CoreLean.LatticePaths.plaqIn_comm' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.LatticePaths.plaqIn_comm

/-! ### `Lattice.TrivialPlaquettes` -/

/--
info: 'CoreLean.WilsonLoop.re_actionTerm_eq_half_mul_hs_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.re_actionTerm_eq_half_mul_hs_sq

/--
info: 'CoreLean.WilsonLoop.re_actionTerm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.re_actionTerm_nonneg

/--
info: 'CoreLean.WilsonLoop.re_actionTerm_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.re_actionTerm_eq_zero_iff

/--
info: 'CoreLean.WilsonLoop.curv_apply_eq_zero_of_plaq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curv_apply_eq_zero_of_plaq_eq_one

/--
info: 'CoreLean.WilsonLoop.current_apply_eq_zero_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.current_apply_eq_zero_of_six

/--
info: 'CoreLean.WilsonLoop.plaq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaq_one

/--
info: 'CoreLean.WilsonLoop.actionTerm_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.actionTerm_one

/--
info: 'CoreLean.WilsonLoop.curv_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.curv_one

/--
info: 'CoreLean.WilsonLoop.current_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.current_one

/--
info: 'CoreLean.WilsonLoop.actionTerm_eq_half_mul_hs_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.actionTerm_eq_half_mul_hs_sq

/-! ### `Lattice.WeightedAction` -/

/--
info: 'CoreLean.WilsonLoop.weightedAction_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.weightedAction_one

/--
info: 'CoreLean.WilsonLoop.weightedAction_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.weightedAction_add

/--
info: 'CoreLean.WilsonLoop.weightedAction_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.weightedAction_smul

/--
info: 'CoreLean.WilsonLoop.weightedAction_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.weightedAction_sub

/--
info: 'CoreLean.WilsonLoop.actionTerm_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.actionTerm_gauge

/--
info: 'CoreLean.WilsonLoop.weightedAction_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.weightedAction_gauge

/--
info: 'CoreLean.WilsonLoop.im_actionTerm_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.im_actionTerm_eq_zero

/--
info: 'CoreLean.WilsonLoop.im_weightedAction_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.im_weightedAction_eq_zero

/--
info: 'CoreLean.WilsonLoop.invCouplingSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.invCouplingSq_eq

/--
info: 'CoreLean.WilsonLoop.invCouplingSq_of_forall_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.invCouplingSq_of_forall_eq_one

/--
info: 'CoreLean.WilsonLoop.continuous_weightedAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuous_weightedAction

/--
info: 'CoreLean.continuous_action' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.continuous_action

/--
info: 'CoreLean.continuous_actionTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.continuous_actionTerm
