import CoreLean.WilsonLoop.Core.ConstraintLocality
import CoreLean.WilsonLoop.Core.CriticalCovariance
import CoreLean.WilsonLoop.Core.CriticalExistence
import CoreLean.WilsonLoop.Core.CriticalMinimality
import CoreLean.WilsonLoop.Core.CriticalRegular
import CoreLean.WilsonLoop.Core.FittingSequences
import CoreLean.WilsonLoop.Core.Minimiser

/-!
# Axiom guards: the minimal orbit of the Core (`Core/Minimiser.lean`)

Guards for `thm:minimiser` and `thm:support` of the Core, the nodes of their proof
(`Core/FittingSequences.lean`, `Core/ConstraintLocality.lean`, `Core/CriticalCovariance.lean`,
`Core/CriticalRegular.lean`, `Core/CriticalExistence.lean`, `Core/CriticalMinimality.lean`) and
their consequences.  The two roots `CoreLean.WilsonLoop.exists_isCriticalOrbit` and
`CoreLean.WilsonLoop.exists_isMinimalOrbit` are proved from the nodes and from the three standard
axioms only.  The one open statement of the branch,
`CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant` (the covariance of criticality of
`lem:problem-covariance` in the Core's form: `2L ≤ RM`, below a threshold standing for the
unformalised `L⁻² c'₄`), is off the path of the roots, which use the covariance for `4L ≤ RM`
below upstream's threshold
(`CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant_of_four_mul_le`).  It and its two
consequences in the Core's form, `CoreLean.WilsonLoop.exists_isCritical_gauge_iff` and
`CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed`, record `sorryAx`; the other results are
proved from the three standard axioms.  Each guard fails the build if the list of axioms of the
declaration changes.
-/

/-! ### `Core.ConstraintLocality` -/

/--
info: 'CoreLean.WilsonLoop.Data.EqOnLayers.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnLayers.refl

/--
info: 'CoreLean.WilsonLoop.Data.EqOnLayers.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnLayers.symm

/--
info: 'CoreLean.WilsonLoop.Data.EqOnLayers.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnLayers.trans

/--
info: 'CoreLean.WilsonLoop.Data.EqOnProblem.refl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnProblem.refl

/--
info: 'CoreLean.WilsonLoop.Data.EqOnProblem.symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnProblem.symm

/--
info: 'CoreLean.WilsonLoop.Data.EqOnProblem.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.EqOnProblem.trans

/--
info: 'CoreLean.WilsonLoop.fieldsWithData_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldsWithData_congr

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldAverage_extend_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldAverage_extend_eq

/--
info: 'CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldsWithData_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.fieldsWithData_congr

/--
info: 'CoreLean.WilsonLoop.Data.gauge_apply_of_mem_detGauges_of_mem_layerBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.gauge_apply_of_mem_detGauges_of_mem_layerBonds

/--
info: 'CoreLean.WilsonLoop.Data.eqOnLayers_gauge_of_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Data.eqOnLayers_gauge_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fieldsWithData_gauge_of_mem_detGauges

/-! ### `Core.CriticalCovariance` -/

/--
info: 'CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant

/--
info: 'CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant_of_four_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_supportedCriticalGaugeInvariant_of_four_mul_le

/--
info: 'CoreLean.WilsonLoop.isCritical_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isCritical_gauge_iff

/--
info: 'CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.gauge_of_mem_detGauges

/--
info: 'CoreLean.WilsonLoop.IsCritical.of_mem_orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCritical.of_mem_orbit

/--
info: 'CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalFieldsOrbitClosed_iff_isInvariantBlock

/--
info: 'CoreLean.WilsonLoop.criticalFieldsOrbitClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalFieldsOrbitClosed

/--
info: 'CoreLean.WilsonLoop.HoldsOnCollaredAt.isCritical_gauge_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnCollaredAt.isCritical_gauge_iff

/--
info: 'CoreLean.WilsonLoop.HoldsOnCollaredAt.criticalFieldsOrbitClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HoldsOnCollaredAt.criticalFieldsOrbitClosed

/--
info: 'CoreLean.WilsonLoop.exists_isCritical_gauge_iff' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isCritical_gauge_iff

/--
info: 'CoreLean.WilsonLoop.exists_isCritical_gauge_iff_of_four_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isCritical_gauge_iff_of_four_mul_le

/--
info: 'CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed

/--
info: 'CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed_of_four_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_criticalFieldsOrbitClosed_of_four_mul_le

/-! ### `Core.CriticalExistence` -/

/--
info: 'CoreLean.WilsonLoop.HasCriticalFields.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.HasCriticalFields.mono

/--
info: 'CoreLean.WilsonLoop.exists_hasCriticalFields' depends on axioms: [propext, Classical.choice, Quot.sound]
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
info: 'CoreLean.WilsonLoop.exists_criticalIsStrictMin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_criticalIsStrictMin

/--
info: 'CoreLean.WilsonLoop.criticalIsStrictMin_of_supportedOrbitComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.criticalIsStrictMin_of_supportedOrbitComparison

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
info: 'CoreLean.WilsonLoop.exists_criticalRegularBound' depends on axioms: [propext, Classical.choice, Quot.sound]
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
info: 'CoreLean.WilsonLoop.exists_isCriticalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_isCriticalOrbit

/--
info: 'CoreLean.WilsonLoop.exists_isMinimalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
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
