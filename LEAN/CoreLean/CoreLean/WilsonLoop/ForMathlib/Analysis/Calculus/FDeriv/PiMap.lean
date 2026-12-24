module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant.PiMap
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

/-!
# The derivative of a coordinatewise map and its determinant

For a finite family of maps `f i : E i → F i`, the coordinatewise map
`Pi.map f : (∀ i, E i) → ∀ i, F i`, `x ↦ (i ↦ f i (x i))`, has at `x` the block diagonal
derivative `ContinuousLinearMap.piMap (fun i ↦ fderiv 𝕜 (f i) (x i))`, and it is differentiable
at `x` exactly when every `f i` is differentiable at `x i`.  For maps of one finite dimensional
space `E` to itself, the determinant of the derivative is the product of the determinants of the
derivatives of the coordinates, with no differentiability hypothesis (both sides vanish when a
coordinate is not differentiable).

Mathlib has the derivative of a map into a product (`hasFDerivAt_pi`), the determinant of a block
diagonal map (`ContinuousLinearMap.det_pi`, in the form of `piMap` `ContinuousLinearMap.det_piMap`,
`ForMathlib/LinearAlgebra/Determinant/PiMap.lean`) and their combination for polar coordinates
(`det_fderivPiPolarCoordSymm`), but not these statements for `Pi.map`.  A Mathlib candidate.

## Main statements

* `HasFDerivAt.piMap`, `HasStrictFDerivAt.piMap`: the derivative of `Pi.map f` is the block
  diagonal map `ContinuousLinearMap.piMap f'`.
* `differentiableAt_piMap_iff`, `fderiv_piMap`.
* `det_fderiv_piMap`: `det D(Pi.map f)(x) = ∏ i, det D(f i)(x i)`.
* `abs_det_fderiv_piMap_eq_exp_sum_log`, `det_fderiv_piMap_eq_exp_sum_log`: over `ℝ`, the
  Jacobian is the exponential of the sum of the logarithms of the absolute values of the Jacobians
  of the coordinates (convenience forms, not Mathlib material).
-/

open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section Dependent

variable {ι : Type*} [Finite ι]

variable {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)] {f : ∀ i, E i → F i}
  {f' : ∀ i, E i →L[𝕜] F i} {x : ∀ i, E i}

/-- **The derivative of a coordinatewise map** is block diagonal. -/
theorem HasFDerivAt.piMap (hf : ∀ i, HasFDerivAt (f i) (f' i) (x i)) :
    HasFDerivAt (Pi.map f) (ContinuousLinearMap.piMap f') x := by
  have := Fintype.ofFinite ι
  exact hasFDerivAt_pi'.2 fun i ↦ (hf i).comp x (hasFDerivAt_apply i x)

/-- **The strict derivative of a coordinatewise map** is block diagonal. -/
theorem HasStrictFDerivAt.piMap (hf : ∀ i, HasStrictFDerivAt (f i) (f' i) (x i)) :
    HasStrictFDerivAt (Pi.map f) (ContinuousLinearMap.piMap f') x := by
  have := Fintype.ofFinite ι
  exact hasStrictFDerivAt_pi'.2 fun i ↦ (hf i).comp x (hasStrictFDerivAt_apply i x)

theorem DifferentiableAt.piMap (hf : ∀ i, DifferentiableAt 𝕜 (f i) (x i)) :
    DifferentiableAt 𝕜 (Pi.map f) x :=
  (HasFDerivAt.piMap fun i ↦ (hf i).hasFDerivAt).differentiableAt

/-- **A coordinatewise map is differentiable exactly where its coordinates are.**  A coordinate
`f i` is `Pi.map f` composed with the affine map `y ↦ Function.update x i y`. -/
theorem differentiableAt_piMap_iff :
    DifferentiableAt 𝕜 (Pi.map f) x ↔ ∀ i, DifferentiableAt 𝕜 (f i) (x i) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h i ↦ ?_, DifferentiableAt.piMap⟩
  have h' : DifferentiableAt 𝕜 (Pi.map f) (Function.update x i (x i)) := by
    rwa [Function.update_eq_self]
  have hc := (differentiableAt_apply i _).comp (x i)
    (h'.comp (x i) (hasFDerivAt_update x (x i)).differentiableAt)
  exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)

/-- **The derivative of a coordinatewise map** is the block diagonal map of the derivatives of
its coordinates, where they are differentiable. -/
theorem fderiv_piMap (hf : ∀ i, DifferentiableAt 𝕜 (f i) (x i)) :
    fderiv 𝕜 (Pi.map f) x = ContinuousLinearMap.piMap fun i ↦ fderiv 𝕜 (f i) (x i) :=
  (HasFDerivAt.piMap fun i ↦ (hf i).hasFDerivAt).fderiv

end Dependent

section Determinant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **The Jacobian of a coordinatewise map** is the product of the Jacobians of its coordinates:
`det D(Pi.map f)(x) = ∏ i, det D(f i)(x i)`.  There is no differentiability hypothesis: if a
coordinate is not differentiable, then `E` is not trivial and both sides vanish. -/
theorem det_fderiv_piMap {ι : Type*} [Fintype ι] (f : ι → E → E) (x : ι → E) :
    (fderiv 𝕜 (Pi.map f) x).det = ∏ i, (fderiv 𝕜 (f i) (x i)).det := by
  classical
  by_cases hf : ∀ i, DifferentiableAt 𝕜 (f i) (x i)
  · rw [fderiv_piMap hf, ContinuousLinearMap.det_piMap]
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  have hE : Module.finrank 𝕜 E ≠ 0 := fun h ↦ by
    have := Module.finrank_zero_iff.1 h
    exact hi ((differentiableAt_const (f i 0)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ congrArg (f i) (Subsingleton.elim y 0)))
  have hP : ¬DifferentiableAt 𝕜 (Pi.map f) x := fun h ↦ hi (differentiableAt_piMap_iff.1 h i)
  rw [fderiv_zero_of_not_differentiableAt hP, Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [fderiv_zero_of_not_differentiableAt hi, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero, zero_pow hE])]
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero, zero_pow]
  rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul]
  exact mul_ne_zero (Finset.card_ne_zero.2 ⟨i, Finset.mem_univ i⟩) hE

/-- **The Jacobian of a coordinatewise map as an exponential**: if the derivatives of the
coordinates are invertible, `|det D(Pi.map f)(x)| = exp Σ_i log |det D(f i)(x i)|`. -/
theorem abs_det_fderiv_piMap_eq_exp_sum_log {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ι → E → E) (x : ι → E)
    (h : ∀ i, (fderiv ℝ (f i) (x i)).det ≠ 0) :
    |(fderiv ℝ (Pi.map f) x).det| = Real.exp (∑ i, Real.log |(fderiv ℝ (f i) (x i)).det|) := by
  rw [det_fderiv_piMap, Finset.abs_prod, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (abs_pos.2 (h i))).symm

/-- **The Jacobian of a coordinatewise map as an exponential**: if the Jacobians of the
coordinates are positive, `det D(Pi.map f)(x) = exp Σ_i log |det D(f i)(x i)|`. -/
theorem det_fderiv_piMap_eq_exp_sum_log {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ι → E → E) (x : ι → E)
    (h : ∀ i, 0 < (fderiv ℝ (f i) (x i)).det) :
    (fderiv ℝ (Pi.map f) x).det = Real.exp (∑ i, Real.log |(fderiv ℝ (f i) (x i)).det|) := by
  rw [← abs_det_fderiv_piMap_eq_exp_sum_log f x fun i ↦ (h i).ne', abs_of_pos]
  rw [det_fderiv_piMap]
  exact Finset.prod_pos fun i _ ↦ h i

end Determinant
