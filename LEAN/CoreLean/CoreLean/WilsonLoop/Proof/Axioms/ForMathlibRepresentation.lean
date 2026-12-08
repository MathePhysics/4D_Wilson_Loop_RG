import CoreLean.WilsonLoop.ForMathlib.Algebra.DirectSum.LinearMap
import CoreLean.WilsonLoop.ForMathlib.RingTheory.Idempotents

/-!
# Axiom guards: characters, isotypic components and Bloch cosets

`#guard_msgs` checks of `#print axioms` for the representation theory of finite abelian groups
used by the Bloch decomposition of the fields on a torus (Supplement `S-sec:symbols`, "Cosets"):
the determinant of a map which respects a direct sum and complete orthogonal idempotents
(`ForMathlib/Algebra/DirectSum/LinearMap.lean`, `ForMathlib/RingTheory/Idempotents.lean`).
None of them rests on `sorryAx`.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.Algebra.DirectSum.LinearMap` -/

/--
info: 'Matrix.det_blockDiagonal'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Matrix.det_blockDiagonal'

/--
info: 'LinearMap.det_eq_prod_det_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_eq_prod_det_restrict

/-! ### `ForMathlib.RingTheory.Idempotents` -/

/--
info: 'OrthogonalIdempotents.sum_fiberwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthogonalIdempotents.sum_fiberwise

/--
info: 'CompleteOrthogonalIdempotents.sum_fiberwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.sum_fiberwise

/--
info: 'OrthogonalIdempotents.range_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms OrthogonalIdempotents.range_sum

/--
info: 'Commute.mapsTo_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Commute.mapsTo_range

/--
info: 'CompleteOrthogonalIdempotents.isInternal_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.isInternal_range

/--
info: 'CompleteOrthogonalIdempotents.det_eq_prod_det_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CompleteOrthogonalIdempotents.det_eq_prod_det_restrict

/--
info: 'LinearMap.det_restrict_eq_one_of_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LinearMap.det_restrict_eq_one_of_eq_zero
