import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BilinTrace

/-!
# Axiom guards: general lemmas, analysis on normed spaces

`#guard_msgs` checks of `#print axioms` for the results of the folders
`Analysis/InnerProductSpace`, `Analysis/Normed`, `Analysis/SpecialFunctions` and
`Analysis/SpecificLimits` of `CoreLean/WilsonLoop/ForMathlib/` (operators on inner product spaces,
normed algebras, Gaussian integrals and limits in normed spaces), lemmas within Mathlib's scope
which Mathlib does not state.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Analysis.InnerProductSpace.BilinTrace` -/

/--
info: 'ContinuousLinearMap.bilinTrace_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_eq_sum

/--
info: 'ContinuousLinearMap.bilinTrace_eq_sum_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_eq_sum_single

/--
info: 'ContinuousLinearMap.bilinTrace_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_flip

/--
info: 'ContinuousLinearMap.bilinTrace_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_add

/--
info: 'ContinuousLinearMap.bilinTrace_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ContinuousLinearMap.bilinTrace_smul

/--
info: 'OrthonormalBasis.map_eq_sum_inner_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.map_eq_sum_inner_smul

/--
info: 'OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul

/--
info: 'InnerProductSpace.laplacian_apply_eq_bilinTrace' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms InnerProductSpace.laplacian_apply_eq_bilinTrace

/--
info: 'Matrix.toEuclideanBilin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.toEuclideanBilin_apply

/--
info: 'Matrix.toEuclideanBilin_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.toEuclideanBilin_single

/--
info: 'Matrix.bilinTrace_toEuclideanBilin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.bilinTrace_toEuclideanBilin
