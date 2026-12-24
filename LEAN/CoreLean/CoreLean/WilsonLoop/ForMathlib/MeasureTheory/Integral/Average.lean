module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Averages commute with linear maps and with translations

The mean `⨍ x, f x ∂μ = ∫ x, f x ∂((μ univ)⁻¹ • μ)` of Mathlib (`MeasureTheory.average`) is an
integral against a finite measure, so that it commutes with linear maps as the integral does:
`⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ)`.  This file states it for the maps for which Mathlib states
`integral_comp_comm`, and for linear maps on a finite-dimensional space, which are continuous.
The mean over a left-invariant measure is invariant under left translations, as the integral is.

## Main statements

* `ContinuousLinearMap.average_comp_comm`, `ContinuousLinearMap.average_apply`: a continuous linear
  map commutes with the mean of an integrable function, and the mean of operators is evaluated
  pointwise.
* `LinearIsometry.average_comp_comm`, `ContinuousLinearEquiv.average_comp_comm`: the same with no
  integrability.
* `LinearMap.integral_comp_comm`, `LinearMap.average_comp_comm`: a linear map on a
  finite-dimensional space commutes with the integral and with the mean of an integrable function.
* `MeasureTheory.average_of_not_isFiniteMeasure`: the mean over an infinite measure is `0`.
* `MeasureTheory.average_mul_left_eq_self`: `⨍ x, f (g * x) ∂μ = ⨍ x, f x ∂μ` for a
  left-invariant `μ`.

## Implementation notes

The hypotheses are those of Mathlib's `integral_comp_comm` and of its other lemmas on means
(`MeasureTheory.average_add`): integrability against `μ`, which gives that against
`(μ univ)⁻¹ • μ` (`MeasureTheory.Integrable.to_average`).  Mathlib candidates, next to
`ContinuousLinearMap.integral_comp_comm` and `ContinuousLinearMap.circleAverage_comp_comm`.
-/

open MeasureTheory

variable {α E F 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

namespace MeasureTheory

/-- **The mean over an infinite measure is `0`**: `⨍ x, f x ∂μ` integrates against
`(μ univ)⁻¹ • μ = 0`. -/
theorem average_of_not_isFiniteMeasure (hμ : ¬IsFiniteMeasure μ) (f : α → E) :
    ⨍ x, f x ∂μ = 0 := by
  rw [average_eq', not_isFiniteMeasure_iff.1 hμ, ENNReal.inv_top, zero_smul,
    integral_zero_measure]

/-- **Translating a function by left multiplication does not change its mean** with respect to
a left-invariant measure. -/
@[to_additive /-- **Translating a function by left addition does not change its mean** with
respect to a left-invariant measure. -/]
theorem average_mul_left_eq_self {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    {μ : Measure G} [μ.IsMulLeftInvariant] (f : G → E) (g : G) :
    ⨍ x, f (g * x) ∂μ = ⨍ x, f x ∂μ :=
  integral_mul_left_eq_self f g

end MeasureTheory

namespace ContinuousLinearMap

/-- **A continuous linear map commutes with the mean** of an integrable function:
`⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ)`, the mean form of `ContinuousLinearMap.integral_comp_comm`. -/
theorem average_comp_comm [CompleteSpace E] [CompleteSpace F] (L : E →L[𝕜] F) {f : α → E}
    (hf : Integrable f μ) : ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm hf.to_average

/-- **The mean of operators is evaluated pointwise**: `(⨍ x, φ x ∂μ) v = ⨍ x, φ x v ∂μ` for an
integrable family of operators, the mean form of `ContinuousLinearMap.integral_apply`. -/
theorem average_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {φ : α → H →L[𝕜] E}
    (hφ : Integrable φ μ) (v : H) : (⨍ x, φ x ∂μ) v = ⨍ x, φ x v ∂μ :=
  integral_apply hφ.to_average v

end ContinuousLinearMap

/-- **A linear isometry commutes with the mean** of every function:
`⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ)`. -/
theorem LinearIsometry.average_comp_comm [CompleteSpace E] [CompleteSpace F] (L : E →ₗᵢ[𝕜] F)
    (f : α → E) : ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm f

/-- **A continuous linear equivalence commutes with the mean** of every function:
`⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ)`. -/
theorem ContinuousLinearEquiv.average_comp_comm (L : E ≃L[𝕜] F) (f : α → E) :
    ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm f

namespace LinearMap

variable [FiniteDimensional 𝕜 E] [CompleteSpace F]

/-- **A linear map on a finite-dimensional space commutes with the integral** of an integrable
function: `∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ)`. -/
theorem integral_comp_comm (L : E →ₗ[𝕜] F) {f : α → E} (hf : Integrable f μ) :
    ∫ x, L (f x) ∂μ = L (∫ x, f x ∂μ) :=
  have := FiniteDimensional.completeSpace 𝕜 E
  (toContinuousLinearMap L).integral_comp_comm hf

/-- **A linear map on a finite-dimensional space commutes with the mean** of an integrable
function: `⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ)`. -/
theorem average_comp_comm (L : E →ₗ[𝕜] F) {f : α → E} (hf : Integrable f μ) :
    ⨍ x, L (f x) ∂μ = L (⨍ x, f x ∂μ) :=
  L.integral_comp_comm hf.to_average

end LinearMap
