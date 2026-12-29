module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integrals of operators: compositions and eigenvectors

Two facts on the Bochner integral of a function `φ` with values in continuous linear maps.

## Main statements

* `ContinuousLinearMap.integrable_comp_comp`, `ContinuousLinearMap.integral_comp_comp`:
  `x ↦ L ∘ φ(x) ∘ M` is integrable and `∫ L ∘ φ(x) ∘ M = L ∘ (∫ φ) ∘ M`.
* `ContinuousLinearMap.integral_apply_eq_smul_of_ae`: if `φ(x) v = f(x) • w` for almost every `x`,
  then `(∫ φ) v = (∫ f) • w`; in particular an eigenvector of every `φ(x)` is one of `∫ φ`, for
  the integral of the eigenvalues.

## Implementation notes

Mathlib candidates, for `Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean`, next to
`ContinuousLinearMap.integral_apply` and `ContinuousLinearMap.integral_comp_comm`.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:square-root-walks`,
  `lem:logarithm-walks`: the integrals of the resolvents, evaluated on the eigenvectors.
-/

@[expose] public section

open MeasureTheory

namespace ContinuousLinearMap

variable {X 𝕜 E E' F G : Type*} [MeasurableSpace X] {μ : Measure X} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The compositions on both sides of an integrable function are integrable**:
`x ↦ L ∘ φ(x) ∘ M`. -/
theorem integrable_comp_comp (L : F →L[𝕜] G) {φ : X → E →L[𝕜] F} (hφ : Integrable φ μ)
    (M : E' →L[𝕜] E) : Integrable (fun x ↦ L ∘L φ x ∘L M) μ :=
  (((compL 𝕜 E' E G).flip M).comp (compL 𝕜 E F G L)).integrable_comp hφ

variable [NormedSpace ℝ F] [CompleteSpace F] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The integral commutes with the compositions on both sides**:
`∫ L ∘ φ(x) ∘ M = L ∘ (∫ φ) ∘ M` for an integrable `φ`. -/
theorem integral_comp_comp (L : F →L[𝕜] G) {φ : X → E →L[𝕜] F} (hφ : Integrable φ μ)
    (M : E' →L[𝕜] E) : ∫ x, L ∘L φ x ∘L M ∂μ = L ∘L (∫ x, φ x ∂μ) ∘L M :=
  (((compL 𝕜 E' E G).flip M).comp (compL 𝕜 E F G L)).integral_comp_comm hφ

/-- **The integral on a vector which every `φ(x)` maps to a multiple of `w`**: if
`φ(x) v = f(x) • w` for almost every `x` and `φ` is integrable, then `(∫ φ) v = (∫ f) • w`. -/
theorem integral_apply_eq_smul_of_ae {φ : X → E →L[𝕜] F} (hφ : Integrable φ μ) {v : E} {w : F}
    {f : X → 𝕜} (h : ∀ᵐ x ∂μ, φ x v = f x • w) : (∫ x, φ x ∂μ) v = (∫ x, f x ∂μ) • w := by
  rw [integral_apply hφ, integral_congr_ae h, integral_smul_const]

end ContinuousLinearMap
