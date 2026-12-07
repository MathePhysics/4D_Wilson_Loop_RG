import CoreLean.WilsonLoop.Core.RegularFields

/-!
# Axiom guards: CoreRegularFields

The guards of the fields on a support and the regular fields of the Core (`def:support`,
`def:regular-fields`, `Core/RegularFields.lean`): the bonds and the inner bonds of a set, the
agreement of configurations on the bonds of a set, the extension of a field on a support, the
regular fields `𝔘_W(α)`, and the plaquette bound of `𝔘(α)` at one order
(`DomainSeq.HasSmallPlaquettes`).

The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.RegularFields` -/

/--
info: 'CoreLean.WilsonLoop.innerBondsIn_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.innerBondsIn_mono

/--
info: 'CoreLean.WilsonLoop.plaq_congr_of_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaq_congr_of_bondsIn

/--
info: 'CoreLean.WilsonLoop.plaqDev_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_congr

/--
info: 'CoreLean.WilsonLoop.plaqDev_eq_of_eqOnBondsIn_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_eq_of_eqOnBondsIn_gauge

/--
info: 'CoreLean.WilsonLoop.SupportField.eqOnBondsIn_extend' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.eqOnBondsIn_extend

/--
info: 'CoreLean.WilsonLoop.SupportField.extend_congr_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.extend_congr_background

/--
info: 'CoreLean.WilsonLoop.DomainSeq.centre_mem_plaqCornerSites_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.centre_mem_plaqCornerSites_of_mem

/--
info: 'CoreLean.WilsonLoop.Scales.bondsWithin_eq_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.bondsWithin_eq_bondsIn

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.refl

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.symm

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.trans

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.mono

/--
info: 'CoreLean.WilsonLoop.EqOnBondsIn.comp_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.EqOnBondsIn.comp_left

/--
info: 'CoreLean.WilsonLoop.eqOnBondsIn_toConfig_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eqOnBondsIn_toConfig_iff

/--
info: 'CoreLean.WilsonLoop.SupportField.toConfig_extend_one_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.toConfig_extend_one_one

/--
info: 'CoreLean.WilsonLoop.one_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.one_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.plaqDev_extend_le_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.plaqDev_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.plaqDev_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.mono

/--
info: 'CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_Ω_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_Ω_subset

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_iff_forall_mem_plaquettesIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_iff_forall_mem_plaquettesIn

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_one

/--
info: 'CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_mem_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ

/--
info: 'CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_of_Ω_eq_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.hasSmallPlaquettes_of_Ω_eq_empty
