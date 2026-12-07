import CoreLean.WilsonLoop.Core.RegularDataBridge
import CoreLean.WilsonLoop.Core.RetainedSupportUniv
import CoreLean.WilsonLoop.Core.SupportedConfigBridge
import CoreLean.WilsonLoop.Core.SupportedFibreBridge
import CoreLean.WilsonLoop.Core.TorusProblemBridge

/-!
# Axiom guards: bridges to upstream's variational problems (`Core/`)

`#guard_msgs` checks of `#print axioms` for the bridges of `CoreLean/WilsonLoop/Core/` to
upstream's supported problem and its data fibre, its torus problem, its retained problem on the
support `univ`, and its regular data.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.RegularDataBridge` -/

/--
info: 'CoreLean.WilsonLoop.isRegularData_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_univ_iff

/--
info: 'CoreLean.WilsonLoop.IsRegularData.isInteriorRegular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRegularData.isInteriorRegular

/--
info: 'CoreLean.WilsonLoop.Data.isInteriorRegular_of_regularData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.isInteriorRegular_of_regularData

/--
info: 'CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_cast_eq_dataPlaqField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_cast_eq_dataPlaqField

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_succ_cast_eq_blockAverage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_succ_cast_eq_blockAverage

/--
info: 'CoreLean.WilsonLoop.Data.dataAtLevel_cast_of_mem_layerBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.dataAtLevel_cast_of_mem_layerBonds

/--
info: 'CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.plaq_dataAtLevel_cast_of_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isDataPlaquette_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isDataPlaquette_cast_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.levelPoint_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.levelPoint_cast

/--
info: 'CoreLean.WilsonLoop.isRegularData_univ_iff_of_le_avgDomainConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_univ_iff_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.IsRegularData.plaqDev_le_of_isDataPlaquette' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRegularData.plaqDev_le_of_isDataPlaquette

/--
info: 'CoreLean.WilsonLoop.DomainSeq.levelPoint_dataCorner_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.levelPoint_dataCorner_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.forall_levelPoint_dataCorner_mem_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.forall_levelPoint_dataCorner_mem_iff

/--
info: 'CoreLean.WilsonLoop.Data.isInteriorRegular_of_supportedRegularData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.isInteriorRegular_of_supportedRegularData

/--
info: 'CoreLean.WilsonLoop.Data.supportedRegularData_cast_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.supportedRegularData_cast_univ_iff

/--
info: 'CoreLean.WilsonLoop.isRegularData_iff_supportedRegularData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_iff_supportedRegularData

/--
info: 'CoreLean.WilsonLoop.isRegularData_iff_supportedRegularData_of_le_avgDomainConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRegularData_iff_supportedRegularData_of_le_avgDomainConst

/--
info: 'CoreLean.WilsonLoop.DomainSeq.centre_mem_sites_of_levelPoint_mem_Δy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.centre_mem_sites_of_levelPoint_mem_Δy

/--
info: 'CoreLean.WilsonLoop.DomainSeq.sc_centre_of_levelPoint_mem_Δy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.sc_centre_of_levelPoint_mem_Δy

/-! ### `Core.RetainedSupportUniv` -/

/--
info: 'CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_univ

/--
info: 'CoreLean.RetainedVariational.restrictSupport_supportedConfigValue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_supportedConfigValue

/--
info: 'CoreLean.RetainedVariational.restrictSupport_univ_mem_supportedDataFibre_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.restrictSupport_univ_mem_supportedDataFibre_iff

/--
info: 'CoreLean.RetainedVariational.supportAction_restrictSupport_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportAction_restrictSupport_univ

/--
info: 'CoreLean.RetainedVariational.supportedRegularField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularField_restrictSupport_univ_iff

/--
info: 'CoreLean.RetainedVariational.supportedMinimalField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedMinimalField_restrictSupport_univ_iff

/--
info: 'CoreLean.RetainedVariational.supportedCriticalField_restrictSupport_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedCriticalField_restrictSupport_univ_iff

/--
info: 'CoreLean.RetainedVariational.retainedLayerBonds_range_ef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.retainedLayerBonds_range_ef

/--
info: 'CoreLean.RetainedVariational.retainedLayerBonds_ef_image_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.retainedLayerBonds_ef_image_univ

/--
info: 'CoreLean.RetainedVariational.supportedRegularData_iff_regularDataOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularData_iff_regularDataOn

/--
info: 'CoreLean.RetainedVariational.supportedRegularData_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.supportedRegularData_univ_iff

/-! ### `Core.SupportedConfigBridge` -/

/--
info: 'CoreLean.WilsonLoop.plaqIn_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqIn_coe_iff

/--
info: 'CoreLean.WilsonLoop.six_plaqIn_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.six_plaqIn_coe_iff

/--
info: 'CoreLean.WilsonLoop.mem_bondsOf_coe_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_bondsOf_coe_iff

/--
info: 'CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff

/--
info: 'CoreLean.WilsonLoop.cast_mem_supportBondSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.cast_mem_supportBondSet

/--
info: 'CoreLean.WilsonLoop.mem_supportBondSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_supportBondSet_iff

/--
info: 'CoreLean.WilsonLoop.bondsInEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bondsInEquiv

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_injective

/--
info: 'CoreLean.WilsonLoop.SupportField.range_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.range_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.equivSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.equivSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.continuous_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.continuous_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_restrict

/--
info: 'CoreLean.WilsonLoop.SupportField.supportedConfigValue_toSupported' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.supportedConfigValue_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.action_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.action_eq_sum

/--
info: 'CoreLean.WilsonLoop.SupportField.supportAction_toSupported' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.supportAction_toSupported

/--
info: 'CoreLean.WilsonLoop.SupportField.toSupported_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toSupported_smul

/--
info: 'CoreLean.WilsonLoop.plaqBoundHS_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqBoundHS_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.currentBound_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.currentBound_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.supportedRegularField_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.supportedRegularField_toSupported_iff

/--
info: 'CoreLean.WilsonLoop.mem_regularFields_of_supportedRegularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_regularFields_of_supportedRegularField

/--
info: 'CoreLean.WilsonLoop.image_toSupported_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_toSupported_regularFields

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.cast

/--
info: 'CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff_forall_plaqCorners_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqBoundHS_toConfig_iff_forall_plaqCorners_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_iff_plaqBoundHS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_iff_plaqBoundHS

/-! ### `Core.SupportedFibreBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Support.supportCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Support.supportCollar

/--
info: 'CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_supportCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.containsLayerBlocks_of_supportCollar

/--
info: 'CoreLean.WilsonLoop.layerData_supportedConfigValue_toLBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.layerData_supportedConfigValue_toLBond

/--
info: 'CoreLean.WilsonLoop.toSupported_mem_supportedDataFibre_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSupported_mem_supportedDataFibre_iff

/--
info: 'CoreLean.WilsonLoop.toSupported_mem_supported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.toSupported_mem_supported_iff

/--
info: 'CoreLean.WilsonLoop.image_toSupported_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_toSupported_constraintSet

/--
info: 'CoreLean.WilsonLoop.supportedMinimalField_toSupported_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.supportedMinimalField_toSupported_iff

/--
info: 'CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedVariational.SupportedRegularField.supportedChartPlaquettes

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_of_distGE

/--
info: 'CoreLean.WilsonLoop.IsSupportedCritical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsSupportedCritical

/--
info: 'CoreLean.WilsonLoop.isSupportedCritical_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isSupportedCritical_iff

/-! ### `Core.TorusProblemBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.supportCollar_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.supportCollar_univ

/--
info: 'CoreLean.WilsonLoop.restrict_univ_mem_constraintSet_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrict_univ_mem_constraintSet_iff

/--
info: 'CoreLean.WilsonLoop.isMinimal_restrict_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_restrict_univ_iff

/--
info: 'CoreLean.WilsonLoop.isCritical_restrict_univ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_restrict_univ_iff

/--
info: 'CoreLean.WilsonLoop.bijOn_restrict_constraintSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.bijOn_restrict_constraintSet

/--
info: 'CoreLean.WilsonLoop.action_sub_action_restrict_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.action_sub_action_restrict_eq

/--
info: 'CoreLean.WilsonLoop.restrict_mem_constraintSet_of_restrict_univ_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrict_mem_constraintSet_of_restrict_univ_mem

/--
info: 'CoreLean.WilsonLoop.isCritical_restrict_univ_iff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_restrict_univ_iff_restrict

/--
info: 'CoreLean.WilsonLoop.isMinimal_restrict_univ_iff_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isMinimal_restrict_univ_iff_restrict

/--
info: 'CoreLean.WilsonLoop.exists_isMinimal_restrict_univ_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimal_restrict_univ_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.restrict_univ_mem_regularFields_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.restrict_univ_mem_regularFields_iff

/--
info: 'CoreLean.WilsonLoop.IsCritical.criticalField_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.criticalField_cast
