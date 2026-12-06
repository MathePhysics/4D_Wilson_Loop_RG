import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Core.StepSetting
import CoreLean.WilsonLoop.Core.UnitAverage

/-!
# Axiom guards: CoreStep

The guards of the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): the central bonds and the bonds `𝖻^*(𝒪)` (`Core/StepSetting.lean`), the
average on the unit lattice `Q̃`, `C̃`, `q_c`, `h`, `C` with their algebraic identities
(`Core/UnitAverage.lean`), and the field `V^{(n)}` about which a step expands
(`Core/StepBackground.lean`).  The estimates of the average on the unit lattice at one bond are
guarded in `CoreUnitAverage.lean`.  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.StepBackground` -/

/--
info: 'CoreLean.WilsonLoop.isGaugeField_evaluationConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isGaugeField_evaluationConfig

/--
info: 'CoreLean.WilsonLoop.measurable_evaluationField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_evaluationField

/-! ### `Core.StepSetting` -/

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_eq

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_apply

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_injective

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_snd

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_centralBondAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.mem_stepStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_subset

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_succ

/--
info: 'CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ

/--
info: 'CoreLean.WilsonLoop.Scales.unitBond_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitBond_apply

/--
info: 'CoreLean.WilsonLoop.Scales.unitBond_centralBondAt' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitBond_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.mem_unitStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_unitStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.mem_unitStarBondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_unitStarBondsIn

/--
info: 'CoreLean.WilsonLoop.Scales.unitStarBondsIn_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitStarBondsIn_subset

/--
info: 'CoreLean.WilsonLoop.Scales.unitGauge_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.unitGauge_apply

/-! ### `Core.UnitAverage` -/

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_eq_add

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_zero

/--
info: 'CoreLean.WilsonLoop.unitC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_zero

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitC_apply

/--
info: 'CoreLean.WilsonLoop.unitC2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_smul

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_congr

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_eq_zero

/--
info: 'CoreLean.WilsonLoop.not_blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.not_blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne

/--
info: 'CoreLean.WilsonLoop.unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply

/--
info: 'CoreLean.WilsonLoop.unitH_apply_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitH_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_unitH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitH

/--
info: 'CoreLean.WilsonLoop.unitQ_unitProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitProj

/--
info: 'CoreLean.WilsonLoop.unitProj_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitC_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitQ_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitC_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.unitC2_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_apply

/--
info: 'Nat.four_mul_div_two_add_two_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Nat.four_mul_div_two_add_two_of_odd

/--
info: 'CoreLean.WilsonLoop.four_mul_div_two_add_two_le_mul_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.four_mul_div_two_add_two_le_mul_iff
