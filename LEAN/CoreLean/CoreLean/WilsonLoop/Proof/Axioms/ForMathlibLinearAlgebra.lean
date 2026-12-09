import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.ComplexForm
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement

/-!
# Axiom guards: linear algebra for Mathlib

The results of `ForMathlib/LinearAlgebra/` from the files started after
`Proof/Axioms/ForMathlibAlgebra.lean` reached its size limit: the Schur complement of a quadratic
form along a linear map and completing the square (`QuadraticForm/SchurComplement.lean`,
Core `lem:gaussian-splitting`).  The guards are grouped by the module which
declares the result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `ForMathlib.LinearAlgebra.Matrix.ComplexForm` -/

/--
info: 'Module.Basis.complexFormOfMatrixL_apply_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormOfMatrixL_apply_apply

/--
info: 'Module.Basis.complexFormOfMatrixL_apply_basis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormOfMatrixL_apply_basis

/--
info: 'Module.Basis.complexFormMatrixL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormMatrixL

/--
info: 'Module.Basis.complexFormMatrixL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormMatrixL_apply

/--
info: 'Module.Basis.complexCoordsL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexCoordsL

/--
info: 'Module.Basis.complexCoordsL_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexCoordsL_apply

/--
info: 'Module.Basis.complexFormMatrix_eq_toMatrix₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormMatrix_eq_toMatrix₂

/--
info: 'Module.Basis.complexCoords_eq_constr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexCoords_eq_constr_symm

/--
info: 'Module.Basis.complexFormOfMatrixL_apply_apply_eq_toLinearMap₂' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Module.Basis.complexFormOfMatrixL_apply_apply_eq_toLinearMap₂

/-! ### `ForMathlib.LinearAlgebra.QuadraticForm.SchurComplement` -/

/--
info: 'QuadraticForm.schurShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurShift

/--
info: 'QuadraticForm.schurComplement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurComplement

/--
info: 'QuadraticForm.schurComplement_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurComplement_apply

/--
info: 'QuadraticForm.associated_comp_schurShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.associated_comp_schurShift

/--
info: 'QuadraticForm.schurShift_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurShift_eq_iff

/--
info: 'QuadraticForm.schurShift_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurShift_apply_self

/--
info: 'QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement

/--
info: 'QuadraticForm.schurComplement_add_left' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurComplement_add_left

/--
info: 'QuadraticForm.schurShift_of_not_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurShift_of_not_nondegenerate

/--
info: 'QuadraticForm.schurComplement_apply_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurComplement_apply_self

/--
info: 'QuadraticForm.schurComplement_apply_eq_apply_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.schurComplement_apply_eq_apply_sub

/--
info: 'QuadraticForm.associated_schurComplement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.associated_schurComplement

/--
info: 'QuadraticForm.PosDef.comp_schurComplement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms QuadraticForm.PosDef.comp_schurComplement
