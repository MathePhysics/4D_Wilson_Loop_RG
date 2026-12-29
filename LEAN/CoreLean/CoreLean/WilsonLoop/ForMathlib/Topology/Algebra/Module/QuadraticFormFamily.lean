module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Real.Lemmas
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Families of quadratic forms continuous in a parameter

A family `x ↦ Q_x` of quadratic forms on a finite-dimensional real Hausdorff topological vector
space whose values
`Q_x(y)` are continuous in the parameter at `x₀` for every vector `y` is jointly continuous at
`(x₀, y₀)`: in the coordinates of a basis, `Q_x(y) = c ⬝ᵥ M_x c` for `c` the coordinates of `y`
and `M_x` the matrix of the polar form, whose entries are `Q_x` at sums of basis vectors.

## Main statements

* `QuadraticMap.continuousAt_toMatrix_associated`: the entries of the matrices of the polar forms
  in a basis are continuous at `x₀` when the values `Q_x(y)` are, over any topological ring in
  which `2` is invertible.
* `QuadraticForm.continuousAt_uncurry_of_forall`: the joint continuity at a point.
* `QuadraticForm.continuousOn_uncurry_of_forall`: its form on a set of parameters, all vectors.
-/

@[expose] public section

open Filter
open scoped Topology

namespace QuadraticMap

/-- **The matrix of the polar form of a family of quadratic forms is continuous in the parameter**
where its values are: if `x ↦ Q_x(y)` is continuous at `x₀` for every `y`, then so is every entry
`Q_x(b_i, b_j) = ⅟2 (Q_x(b_i + b_j) - Q_x(b_i) - Q_x(b_j))` of the matrix of the polar form of
`Q_x` in a basis `b`. -/
theorem continuousAt_toMatrix_associated {X R E ι : Type*} [TopologicalSpace X] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [Invertible (2 : R)] [AddCommGroup E] [Module R E]
    [Fintype ι] [DecidableEq ι] {Q : X → QuadraticMap R E R} {x₀ : X}
    (hQ : ∀ y, ContinuousAt (fun x ↦ Q x y) x₀) (b : Module.Basis ι R E) (i j : ι) :
    ContinuousAt (fun x ↦ LinearMap.BilinForm.toMatrix b (associated (Q x)) i j) x₀ := by
  simp only [LinearMap.BilinForm.toMatrix_apply, associated_apply]
  exact continuousAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))

end QuadraticMap

namespace QuadraticForm

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
  {Q : X → QuadraticForm ℝ E}

/-- **A family of quadratic forms continuous in the parameter at every vector is jointly
continuous**: if `x ↦ Q_x(y)` is continuous at `x₀` for every `y`, then `(x, y) ↦ Q_x(y)` is
continuous at `(x₀, y₀)` (`QuadraticForm.apply_eq_dotProduct_toMatrix`: in a basis,
`Q_x(y) = c ⬝ᵥ M_x c`, the entries of `M_x` being `Q_x(b_i, b_j)`). -/
theorem continuousAt_uncurry_of_forall {x₀ : X} (hQ : ∀ y, ContinuousAt (fun x ↦ Q x y) x₀)
    (y₀ : E) : ContinuousAt (fun p : X × E ↦ Q p.1 p.2) (x₀, y₀) := by
  have b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  have hM := QuadraticMap.continuousAt_toMatrix_associated hQ b
  have hc : Continuous (b.equivFun : E → Fin (Module.finrank ℝ E) → ℝ) :=
    LinearMap.continuous_of_finiteDimensional _
  simp_rw [QuadraticForm.apply_eq_dotProduct_toMatrix (Q _) b, dotProduct, Matrix.mulVec,
    dotProduct]
  have hM' := fun i j ↦ (hM i j).comp (x := (x₀, y₀)) continuousAt_fst
  simp only [Function.comp_def] at hM'
  have hc' : ∀ i, Continuous fun p : X × E ↦ b.equivFun p.2 i :=
    fun i ↦ (continuous_apply i).comp (hc.comp continuous_snd)
  exact tendsto_finsetSum _ fun i _ ↦ (hc' i).continuousAt.mul
    (tendsto_finsetSum _ fun j _ ↦ (hM' i j).mul (hc' j).continuousAt)

/-- **A family of quadratic forms continuous in the parameter on a set at every vector is jointly
continuous on the set times the space**, `continuousAt_uncurry_of_forall` at each point, the
continuity in the parameter being continuity at the points of the set. -/
theorem continuousOn_uncurry_of_forall {s : Set X}
    (hQ : ∀ x ∈ s, ∀ y, ContinuousAt (fun x ↦ Q x y) x) :
    ContinuousOn (fun p : X × E ↦ Q p.1 p.2) (s ×ˢ Set.univ) :=
  fun p hp ↦ (continuousAt_uncurry_of_forall (hQ p.1 hp.1) p.2).continuousWithinAt

end QuadraticForm
