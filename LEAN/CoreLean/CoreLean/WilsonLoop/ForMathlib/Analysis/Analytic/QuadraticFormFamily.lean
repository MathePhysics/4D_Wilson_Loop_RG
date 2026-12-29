module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Families of quadratic forms analytic in a parameter

The analytic counterpart of `ForMathlib/Topology/Algebra/Module/QuadraticFormFamily.lean`: a family
`t ↦ Q_t` of quadratic forms on a finite-dimensional real space whose values `Q_t(y)` are analytic
in the parameter at `t₀` for every vector `y` is jointly analytic at `(t₀, y₀)`: in the
coordinates `c` of `y` in a basis, `Q_t(y) = Σ_{i,j} c_i c_j M_t(i, j)`, `M_t` the matrix of the
polar form, whose entries are combinations of values of `Q_t`.

## Main statements

* `QuadraticMap.analyticAt_toMatrix_associated`: the entries of the matrices of the polar forms in
  a basis are analytic at `t₀` when the values `Q_t(y)` are.
* `QuadraticForm.analyticAt_uncurry_of_forall`: the joint analyticity at a point.
-/

@[expose] public section

namespace QuadraticMap

/-- **The matrix of the polar form of a family of quadratic forms is analytic in the parameter**
where its values are: if `t ↦ Q_t(y)` is analytic at `t₀` for every `y`, then so is every entry
`Q_t(b_i, b_j) = ⅟2 (Q_t(b_i + b_j) - Q_t(b_i) - Q_t(b_j))` of the matrix of the polar form of
`Q_t` in a basis `b`. -/
theorem analyticAt_toMatrix_associated {𝕜 E V ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Invertible (2 : 𝕜)] [AddCommGroup V] [Module 𝕜 V]
    [Fintype ι] [DecidableEq ι] {Q : E → QuadraticMap 𝕜 V 𝕜} {t₀ : E}
    (hQ : ∀ y, AnalyticAt 𝕜 (fun t ↦ Q t y) t₀) (b : Module.Basis ι 𝕜 V) (i j : ι) :
    AnalyticAt 𝕜 (fun t ↦ LinearMap.BilinForm.toMatrix b (associated (Q t)) i j) t₀ := by
  simp only [LinearMap.BilinForm.toMatrix_apply, associated_apply]
  exact analyticAt_const.mul (((hQ _).sub (hQ _)).sub (hQ _))

end QuadraticMap

namespace QuadraticForm

/-- **A family of quadratic forms analytic in the parameter at every vector is jointly analytic**:
if `t ↦ Q_t(y)` is analytic at `t₀` for every `y`, then `(t, y) ↦ Q_t(y)` is analytic at
`(t₀, y₀)` for every `y₀`. -/
theorem analyticAt_uncurry_of_forall {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Q : E → QuadraticForm ℝ V}
    {t₀ : E} (hQ : ∀ y, AnalyticAt ℝ (fun t ↦ Q t y) t₀) (y₀ : V) :
    AnalyticAt ℝ (fun p : E × V ↦ Q p.1 p.2) (t₀, y₀) := by
  set b := Module.finBasis ℝ V
  have hc (i) : AnalyticAt ℝ (fun p : E × V ↦ b.repr p.2 i) (t₀, y₀) :=
    ((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp analyticAt_snd
  have h : AnalyticAt ℝ (fun p : E × V ↦ ∑ i, ∑ j, b.repr p.2 i *
      LinearMap.BilinForm.toMatrix b (QuadraticMap.associated (Q p.1)) i j * b.repr p.2 j)
      (t₀, y₀) :=
    Finset.analyticAt_fun_sum _ fun i _ ↦ Finset.analyticAt_fun_sum _ fun j _ ↦
      ((hc i).mul (AnalyticAt.comp
        (g := fun t ↦ LinearMap.BilinForm.toMatrix b (QuadraticMap.associated (Q t)) i j)
        (QuadraticMap.analyticAt_toMatrix_associated hQ b i j) analyticAt_fst)).mul (hc j)
  refine h.congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [← Matrix.toBilin_apply, Matrix.toBilin_toMatrix, QuadraticMap.associated_eq_self_apply]

end QuadraticForm
