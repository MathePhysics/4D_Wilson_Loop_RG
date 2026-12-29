module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Analyticity of determinants

The determinant is a polynomial in the entries of a matrix, so the determinant of an analytic
family of matrices, or of linear maps of a finite-dimensional space, is analytic.

## Main statements

* `AnalyticAt.matrix_det`: the determinant of a matrix whose entries are analytic functions is
  analytic, the entries taking values in any normed commutative algebra.
* `AnalyticAt.linearMap_det`: the determinant of a family `f t` of linear maps of a
  finite-dimensional space is analytic where `t ↦ f t v` is, for every vector `v` (the matrix of
  `f t` in any basis has analytic entries).
* `ContinuousLinearMap.analyticOnNhd_det`, `ContinuousLinearMap.contDiff_det`: the determinant of
  the operators of a finite-dimensional space is analytic, hence smooth.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/Analytic/Constructions.lean` (which does not import the
determinant).  Upstream proves the complex matrix case as `CoreLean.RetainedUnit.det_analyticAt`
(`CoreLean/UnitLatticeIIIFinal.lean`); `AnalyticAt.matrix_det` generalises it (any field, entries
in any normed commutative algebra), and upstream's lemma should become a wrapper of it.

## References

* [WL] `lem:zero-coupling-family`: the factors `|det(L q_c)|⁻¹` and the determinant
  `det(Γ)^{-1/2}` of `log Z^{(k)}(U_{k+1}(e^{iB}))` are analytic in `B`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {t₀ : E}

/-- **The determinant of a matrix with analytic entries is analytic**, the entries taking their
values in any normed commutative `𝕜`-algebra (the Leibniz formula).  This generalises upstream's
`CoreLean.RetainedUnit.det_analyticAt` (complex entries). -/
theorem AnalyticAt.matrix_det {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}
    [NormedCommRing A] [NormedAlgebra 𝕜 A] {M : E → Matrix n n A}
    (hM : ∀ i j, AnalyticAt 𝕜 (fun t ↦ M t i j) t₀) :
    AnalyticAt 𝕜 (fun t ↦ (M t).det) t₀ := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun _ _ ↦
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun _ _ ↦ hM _ _)

/-- **The determinant of an analytic family of linear maps is analytic**: for linear maps
`f t` of a finite-dimensional space such that `t ↦ f t v` is analytic at `t₀` for every vector
`v`, `t ↦ det (f t)` is analytic at `t₀`. -/
theorem AnalyticAt.linearMap_det [CompleteSpace 𝕜] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] {f : E → V →ₗ[𝕜] V}
    (hf : ∀ v, AnalyticAt 𝕜 (fun t ↦ f t v) t₀) :
    AnalyticAt 𝕜 (fun t ↦ LinearMap.det (f t)) t₀ := by
  set b := Module.finBasis 𝕜 V
  simp_rw [← LinearMap.det_toMatrix b]
  refine AnalyticAt.matrix_det fun i j ↦ ?_
  simp_rw [LinearMap.toMatrix_apply]
  exact (LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _ |>.comp (hf (b j))


namespace ContinuousLinearMap

variable [CompleteSpace 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- **The determinant is analytic** on the operators of a finite-dimensional space. -/
theorem analyticOnNhd_det : AnalyticOnNhd 𝕜 (fun f : V →L[𝕜] V ↦ f.det) Set.univ := fun f _ ↦
  AnalyticAt.linearMap_det (f := fun g : V →L[𝕜] V ↦ (g : V →ₗ[𝕜] V)) fun v ↦
    (apply 𝕜 V v).analyticAt f

/-- **The determinant is smooth** on the operators of a finite-dimensional space. -/
theorem contDiff_det {n : WithTop ℕ∞} : ContDiff 𝕜 n fun f : V →L[𝕜] V ↦ f.det :=
  analyticOnNhd_det.contDiff

end ContinuousLinearMap
