module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The matrix of a positive definite quadratic form in a basis

* `QuadraticMap.PosDef.posDef_toMatrix_associated`: the matrix of the polar form of a positive
  definite real quadratic form is positive definite, in every basis.  Mathlib has the case of the
  standard basis of `n → ℝ` (`QuadraticForm.posDef_toMatrix'`).

A Mathlib candidate, for `Mathlib/LinearAlgebra/Matrix/PosDef.lean`.
-/

@[expose] public section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]

/-- **The matrix of the polar form of a positive definite form is positive definite**, in every
basis. -/
theorem QuadraticMap.PosDef.posDef_toMatrix_associated {Q : QuadraticForm ℝ V} (hQ : Q.PosDef)
    (b : Module.Basis ι ℝ V) :
    (LinearMap.BilinForm.toMatrix b (QuadraticMap.associated Q)).PosDef := by
  rw [← QuadraticForm.toMatrix'_comp_equivFun_symm]
  exact QuadraticForm.posDef_toMatrix' (hQ.comp_of_injective b.equivFun.symm.injective)
