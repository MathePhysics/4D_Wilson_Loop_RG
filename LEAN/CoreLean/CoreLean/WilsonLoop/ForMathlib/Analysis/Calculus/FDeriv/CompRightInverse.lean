module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompLeftInverse

/-!
# Derivatives of a composite with a continuous linear map with a continuous right inverse

For a continuous linear map `L` with a continuous right inverse `P` (`Function.RightInverse P L`),
the function `f ∘ L` is differentiable at `x` exactly when `f` is differentiable at `L x`, so that
`D(f ∘ L)(x) = Df(L x) ∘ L` and `D²(f ∘ L)(x)(u, v) = D²f(L x)(L u, L v)` hold at every point, with
no hypothesis of differentiability: where `f` is not differentiable both sides vanish.  These are
the analogues of `ContinuousLinearEquiv.comp_right_fderiv` and its relatives for a map which is only
right invertible, and the counterparts of `ContinuousLinearMap.comp_fderiv_of_leftInverse` for the
composition on the other side.  The example is a restriction of functions to fewer points, with an
extension as the right inverse.

## Main statements

* `ContinuousLinearMap.comp_right_differentiableAt_iff_of_rightInverse`: `f ∘ L` is differentiable
  at `x` exactly when `f` is at `L x`.
* `ContinuousLinearMap.comp_right_fderiv_of_rightInverse`: `D(f ∘ L)(x) = Df(L x) ∘ L`.
* `ContinuousLinearMap.fderiv_fderiv_comp_apply_of_rightInverse`:
  `D²(f ∘ L)(x)(u, v) = D²f(L x)(L u, L v)`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {L : E →L[𝕜] F} {P : F →L[𝕜] E}

/-- **`f ∘ L` is differentiable at `x` exactly when `f` is at `L x`**, for a continuous linear map
`L` with a continuous right inverse `P`. -/
theorem comp_right_differentiableAt_iff_of_rightInverse (h : Function.RightInverse P L)
    {f : F → G} {x : E} : DifferentiableAt 𝕜 (f ∘ L) x ↔ DifferentiableAt 𝕜 f (L x) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp x L.differentiableAt⟩
  -- the affine section `y ↦ x + P (y - L x)` of `L` sends `L x` to `x`
  have hs : DifferentiableAt 𝕜 (fun y ↦ x + P (y - L x)) (L x) := by fun_prop
  have hc := (show DifferentiableAt 𝕜 (f ∘ L) (x + P (L x - L x)) by simpa using hf).comp (L x) hs
  simpa [Function.comp_def, h _] using hc

/-- **`D(f ∘ L)(x) = Df(L x) ∘ L`** for a continuous linear map `L` with a continuous right
inverse, at every point: where `f` is not differentiable, both derivatives vanish. -/
theorem comp_right_fderiv_of_rightInverse (h : Function.RightInverse P L) (f : F → G) (x : E) :
    fderiv 𝕜 (f ∘ L) x = (fderiv 𝕜 f (L x)).comp L := by
  by_cases hf : DifferentiableAt 𝕜 f (L x)
  · exact (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  · rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt
      ((comp_right_differentiableAt_iff_of_rightInverse h).not.2 hf), zero_comp]

/-- **`D²(f ∘ L)(x)(u, v) = D²f(L x)(L u, L v)`** for a continuous linear map `L` with a continuous
right inverse, at every point.  Unlike `ContinuousLinearMap.fderiv_fderiv_comp_right_apply`, no
smoothness of `f` is assumed. -/
theorem fderiv_fderiv_comp_apply_of_rightInverse (h : Function.RightInverse P L) (f : F → G)
    (x u v : E) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ L)) x u v = fderiv 𝕜 (fderiv 𝕜 f) (L x) (L u) (L v) := by
  -- `A ↦ A ∘L L` has the left inverse `A ↦ A ∘L P`
  have hl : Function.LeftInverse ((compL 𝕜 F E G).flip P) ((compL 𝕜 E F G).flip L) := by
    intro A
    ext y
    exact congrArg A (h y)
  have hd : fderiv 𝕜 (f ∘ L) = (compL 𝕜 E F G).flip L ∘ (fderiv 𝕜 f ∘ L) :=
    funext (comp_right_fderiv_of_rightInverse h f)
  rw [hd, comp_fderiv_of_leftInverse hl, comp_right_fderiv_of_rightInverse h]
  rfl

end ContinuousLinearMap
