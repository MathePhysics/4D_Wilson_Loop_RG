import CoreLean.WilsonLoop.Lattice
import CoreLean.WilsonLoop.Lattice.AxialGauge
import CoreLean.WilsonLoop.Lattice.ConfigCast
import CoreLean.WilsonLoop.Lattice.ConfigCastSupport
import CoreLean.WilsonLoop.Lattice.ConfigHol
import CoreLean.WilsonLoop.Lattice.Form1Single
import CoreLean.WilsonLoop.Lattice.Form1SupNorm
import CoreLean.WilsonLoop.Lattice.GField
import CoreLean.WilsonLoop.Lattice.GFieldCast
import CoreLean.WilsonLoop.Lattice.GFieldConfig
import CoreLean.WilsonLoop.Lattice.GaugeTransform
import CoreLean.WilsonLoop.Lattice.Glue
import CoreLean.WilsonLoop.Lattice.WeightedAction

/-!
# Axiom guards: lattice gauge fields (`Lattice/`)

`#guard_msgs` checks of `#print axioms` for the results of `CoreLean/WilsonLoop/Lattice.lean`
and `CoreLean/WilsonLoop/Lattice/`: gauge fields, gauge transformations, the axial gauge in a
box, the transport of configurations and fields along an equality of sizes, and the parallel
transport of configurations near the identity.  The guards are grouped by the module which
declares the result; each fails the build if the list of axioms of the declaration changes.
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

/-! ### `Lattice.Form1Single` -/

/--
info: 'CoreLean.Form1.single_apply_eq_piSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_eq_piSingle

/--
info: 'CoreLean.Form1.single_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply

/--
info: 'CoreLean.Form1.single_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_self

/--
info: 'CoreLean.Form1.single_apply_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.single_apply_of_ne

/--
info: 'CoreLean.Form1.eval_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_apply

/--
info: 'CoreLean.Form1.eval_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_single

/--
info: 'CoreLean.Form1.eval_single_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.eval_single_of_ne

/-! ### `Lattice.Form1SupNorm` -/

/--
info: 'CoreLean.Form1.mem_bondsIn' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_bondsIn

/--
info: 'CoreLean.Form1.bondsIn_mono' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.bondsIn_mono

/--
info: 'CoreLean.Form1.restrictOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply

/--
info: 'CoreLean.Form1.restrictOn_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply_of_mem

/--
info: 'CoreLean.Form1.restrictOn_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_apply_of_notMem

/--
info: 'CoreLean.Form1.restrictOn_eq_restrictOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_eq_restrictOn_iff

/--
info: 'CoreLean.Form1.restrictOn_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_restrictOn

/--
info: 'CoreLean.Form1.restrictOn_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_eq_self

/--
info: 'CoreLean.Form1.restrictOn_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_single_of_mem

/--
info: 'CoreLean.Form1.norm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_single

/--
info: 'CoreLean.Form1.supNormOn_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_apply

/--
info: 'CoreLean.Form1.norm_apply_le_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_apply_le_supNormOn

/--
info: 'CoreLean.Form1.supNormOn_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_iff

/--
info: 'CoreLean.Form1.supNormOn_eq_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_eq_iSup

/--
info: 'CoreLean.Form1.supNormOn_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_congr

/--
info: 'CoreLean.Form1.supNormOn_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_restrictOn

/--
info: 'CoreLean.Form1.supNormOn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_mono

/--
info: 'CoreLean.Form1.supNormOn_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_norm

/--
info: 'CoreLean.Form1.continuous_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.continuous_supNormOn

/--
info: 'CoreLean.Form1.supNormOn_single_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_single_le

/--
info: 'CoreLean.Form1.supNormOn_single_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_single_of_mem

/--
info: 'CoreLean.Form1.isIdempotentElem_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.isIdempotentElem_restrictOn

/--
info: 'CoreLean.Form1.restrictOn_restrictOn_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_restrictOn_of_le

/--
info: 'CoreLean.Form1.restrictOn_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_of_forall

/--
info: 'CoreLean.Form1.restrictOn_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_top

/--
info: 'CoreLean.Form1.mem_supportedOn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_supportedOn_iff

/--
info: 'CoreLean.Form1.mem_supportedOn_iff_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.mem_supportedOn_iff_forall

/--
info: 'CoreLean.Form1.restrictOn_mem_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.restrictOn_mem_supportedOn

/--
info: 'CoreLean.Form1.isClosed_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.isClosed_supportedOn

/--
info: 'CoreLean.Form1.supNormOn_of_mem_supportedOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_of_mem_supportedOn

/--
info: 'CoreLean.Form1.supNormOn_of_forall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_of_forall

/--
info: 'CoreLean.Form1.supNormOn_top' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_top

/--
info: 'CoreLean.Form1.norm_single_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.norm_single_le_one

/--
info: 'CoreLean.Form1.ValuedIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn

/--
info: 'CoreLean.Form1.valuedIn_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_iff

/--
info: 'CoreLean.Form1.ValuedIn.mono_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.mono_right

/--
info: 'CoreLean.Form1.ValuedIn.mono_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.mono_left

/--
info: 'CoreLean.Form1.ValuedIn.congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.congr

/--
info: 'CoreLean.Form1.valuedIn_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_zero

/--
info: 'CoreLean.Form1.ValuedIn.add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.add

/--
info: 'CoreLean.Form1.ValuedIn.neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.neg

/--
info: 'CoreLean.Form1.ValuedIn.sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.sub

/--
info: 'CoreLean.Form1.ValuedIn.smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.smul

/--
info: 'CoreLean.Form1.valuedIn_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.valuedIn_single

/--
info: 'CoreLean.Form1.ValuedIn.ofReal_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.ofReal_smul

/--
info: 'CoreLean.Form1.supNormOn_le_of_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_le_of_norm_le

/--
info: 'CoreLean.Form1.supNormOn_realPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_realPart_le

/--
info: 'CoreLean.Form1.supNormOn_imaginaryPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.supNormOn_imaginaryPart_le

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

/-! ### `Lattice.GFieldCast` -/

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_cast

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
