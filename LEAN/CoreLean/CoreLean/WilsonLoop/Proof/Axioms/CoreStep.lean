import CoreLean.WilsonLoop.Core.StepSetting

/-!
# Axiom guards: CoreStep

The guards of the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): the central bonds and the bonds `𝖻^*(𝒪)` (`Core/StepSetting.lean`), and
the average on the unit lattice `Q̃`, `C̃`, `q_c`, `h`, `C` with their algebraic identities
(`Core/UnitAverage.lean`), the fixed point `D̃` and the parts of `lem:unit-average-bond`, stated
with a `sorry`, whose guards record `sorryAx` (directly or through the results they are proved
from) (`Core/UnitAverageEstimates.lean`), and the field `V^{(n)}` about which a step expands
(`Core/StepBackground.lean`).  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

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
