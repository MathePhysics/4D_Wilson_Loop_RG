import CoreLean.WilsonLoop.Core.Minimiser

/-!
# Axiom guards: the minimal orbit of the Core (`Core/Minimiser.lean`)

Guards for `thm:minimiser` and `thm:support` of the Core and their consequences.  The two roots
`CoreLean.WilsonLoop.exists_isCriticalOrbit` and `CoreLean.WilsonLoop.exists_isMinimalOrbit` are
stated with a `sorry`, and their guards record `sorryAx`; the other results are proved from the
three standard axioms (they take the conclusion of the roots as a hypothesis).  Each guard fails
the build if the list of axioms of the declaration changes.
-/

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
info: 'CoreLean.WilsonLoop.MinimiserConstants.Fits.eM₁_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.MinimiserConstants.Fits.eM₁_le_add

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
