module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Jet bounds of families of matrices

A family of complex matrices, with the `L²` operator norm (`Matrix.Norms.L2Operator`), has the jet
bounds of its entries (`IsBigOJet.matrix_of_apply`): a matrix is the sum of its entries times the
matrix units, and the entries enter through continuous real-linear maps.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

variable {α P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {l : Filter α}
  {x : α → P} {u κ : α → ℝ}

/-- **Jet bounds of a family of matrices from those of its entries**: a matrix is the sum of its
entries times the matrix units. -/
theorem IsBigOJet.matrix_of_apply {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι']
    {f : α → P → Matrix ι ι' ℂ} (h : ∀ i j, IsBigOJet ℝ n l (fun a y ↦ f a y i j) x u κ) :
    IsBigOJet ℝ n l f x u κ := by
  classical
  refine (IsBigOJet.sum (s := Finset.univ) fun i _ ↦ IsBigOJet.sum (s := Finset.univ) fun j _ ↦
    (h i j).clm_comp ((ContinuousLinearMap.lsmul ℝ ℂ).flip (Matrix.single i j 1))).congr
    (Eventually.of_forall fun a ↦ Eventually.of_forall fun y ↦ ?_)
  conv_rhs => rw [Matrix.matrix_eq_sum_single (f a y)]
  simp [Matrix.smul_single]
