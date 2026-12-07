import CoreLean.WilsonLoop.Core.DeterminingSetBridge
import CoreLean.WilsonLoop.Core.RegularDataBridge
import CoreLean.WilsonLoop.Core.SupportBridge
import CoreLean.WilsonLoop.Core.SupportedGaugeBridge
import CoreLean.WilsonLoop.Core.SupportedTheorems

/-!
# Axiom guards: bridges to upstream's supports (`Core/`)

`#guard_msgs` checks of `#print axioms` for the bridges of `CoreLean/WilsonLoop/Core/` to upstream's
supports (`Core/SupportBridge.lean`: reblocking, the wide collar, regular data on a support),
regular data (`Core/RegularDataBridge.lean`), the gauge action (`Core/SupportedGaugeBridge.lean`),
the determining set (`Core/DeterminingSetBridge.lean`), and upstream's theorems on a support in the
form used here (`Core/SupportedTheorems.lean`).  The bridges to upstream's multiscale lattices are
guarded in `Proof/Axioms/CoreBridges.lean`.  The guards are grouped by the module which declares
the result; each fails the build if the list of axioms of the declaration changes.
-/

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
