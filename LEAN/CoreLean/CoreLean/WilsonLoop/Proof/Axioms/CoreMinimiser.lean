import CoreLean.WilsonLoop.Core.CriticalCovariance
import CoreLean.WilsonLoop.Core.CriticalExistence
import CoreLean.WilsonLoop.Core.CriticalMinimality
import CoreLean.WilsonLoop.Core.CriticalRegular
import CoreLean.WilsonLoop.Core.FittingSequences
import CoreLean.WilsonLoop.Core.Minimiser

/-!
# Axiom guards: the minimal orbit of the Core (`Core/Minimiser.lean`)

Guards for `thm:minimiser` and `thm:support` of the Core, the nodes of their proof
(`Core/FittingSequences.lean`, `Core/CriticalCovariance.lean`, `Core/CriticalRegular.lean`,
`Core/CriticalExistence.lean`, `Core/CriticalMinimality.lean`) and their consequences.  The two
roots `CoreLean.WilsonLoop.exists_isCriticalOrbit` and `CoreLean.WilsonLoop.exists_isMinimalOrbit`
are proved from the nodes; they record `sorryAx` through the five open leaves
`CoreLean.WilsonLoop.exists_hasCriticalFields`, `CoreLean.WilsonLoop.exists_criticalRegularBound`,
`CoreLean.WilsonLoop.exists_criticalIsStrictMin`,
`CoreLean.WilsonLoop.SupportField.supportedCriticalField_gauge` and
`CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges` (and so do the results proved from
these).  The other results are proved from the three standard axioms.  Each guard fails the build
if the list of axioms of the declaration changes.
-/

/-! ### `Core.CriticalCovariance` -/

/--
info: 'CoreLean.WilsonLoop.SupportField.supportedCriticalField_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.SupportField.supportedCriticalField_gauge

/--
info: 'CoreLean.WilsonLoop.isCritical_gauge_iff' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_gauge_iff

/--
info: 'CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.IsCritical.of_mem_orbit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.of_mem_orbit

/--
info: 'CoreLean.WilsonLoop.criticalFieldsOrbitClosed' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalFieldsOrbitClosed

/--
info: 'CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock

/-! ### `Core.CriticalExistence` -/

/--
info: 'CoreLean.WilsonLoop.HasCriticalFields.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasCriticalFields.mono

/--
info: 'CoreLean.WilsonLoop.exists_hasCriticalFields' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_hasCriticalFields

/-! ### `Core.CriticalMinimality` -/

/--
info: 'CoreLean.WilsonLoop.CriticalIsStrictMin.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalIsStrictMin.mono

/--
info: 'CoreLean.WilsonLoop.CriticalIsStrictMin.isMinimal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalIsStrictMin.isMinimal

/--
info: 'CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isCritical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalIsStrictMin.mem_orbit_of_isCritical

/--
info: 'CoreLean.WilsonLoop.exists_criticalIsStrictMin' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_criticalIsStrictMin

/-! ### `Core.CriticalRegular` -/

/--
info: 'CoreLean.WilsonLoop.CriticalRegularBound.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalRegularBound.mono

/--
info: 'CoreLean.WilsonLoop.CriticalRegularBound.mem_regularFields' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CriticalRegularBound.mem_regularFields

/--
info: 'CoreLean.WilsonLoop.exists_criticalRegularBound' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_criticalRegularBound

/-! ### `Core.FittingSequences` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.mono

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.eM₁_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.eM₁_le_add

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.R₂_mul_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.R₂_mul_pow_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.four_mul_L_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.four_mul_L_le

/--
info: 'CoreLean.WilsonLoop.HoldsOnSupportsAt.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnSupportsAt.mono

/--
info: 'CoreLean.WilsonLoop.HoldsOnSupportsAt.and' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnSupportsAt.and

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.odd_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.odd_L

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.reblock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.reblock

/--
info: 'CoreLean.WilsonLoop.DomainSeq.FitsBlock.le_reblock_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.FitsBlock.le_reblock_R

/--
info: 'CoreLean.WilsonLoop.HoldsOnSupportsAt.of_not_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnSupportsAt.of_not_odd

/-! ### `Core.Minimiser` -/

/--
info: 'CoreLean.WilsonLoop.exists_isCriticalOrbit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isCriticalOrbit

/--
info: 'CoreLean.WilsonLoop.exists_isMinimalOrbit' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isMinimalOrbit

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.M₁_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.M₁_def

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.ten_le_M₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.ten_le_M₁

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.one_lt_L' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.one_lt_L

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.M₁_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.M₁_pos

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.R₂_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.R₂_pos

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.two_le_R₂_mul_M₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.two_le_R₂_mul_M₁

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.eM₁_le_of_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.eM₁_le_of_mul_le

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.ten_mul_lt_of_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.ten_mul_lt_of_mul_le

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.two_mul_L_le_of_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.two_mul_L_le_of_mul_le

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.Fits.of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.Fits.of_le

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.Fits.two_le_R₂_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.Fits.two_le_R₂_mul

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.Fits.four_mul_L_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.Fits.four_mul_L_le

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.Fits.a₀v_le_regAvgSmallConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.Fits.a₀v_le_regAvgSmallConst

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.HoldsOnSupports.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.HoldsOnSupports.mono

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.isCriticalOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.isCriticalOrbit

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mono

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.mono

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.B₃_mul_lt_a₀v' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.B₃_mul_lt_a₀v

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.B₃_mul_le_criticalMarginConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.B₃_mul_le_criticalMarginConst

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.isCritical_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.isCritical_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.isCritical_iff_mem_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.isCritical_iff_mem_orbit

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mem_orbit_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.mem_orbit_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.criticalOrbit_univ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.criticalOrbit_univ

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.fits_cubeSeq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.fits_cubeSeq

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit_cubeSeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimalOrbit_cubeSeq

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.cubeTest_eq_of_isMinimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.cubeTest_eq_of_isMinimal

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_cubeTest_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_cubeTest_eq

/--
info: 'CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.supported_iff_mem_orbit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.IsCriticalOrbit.supported_iff_mem_orbit

/--
info: 'CoreLean.WilsonLoop.minimalOrbit_of_criticalIsStrictMin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.minimalOrbit_of_criticalIsStrictMin
