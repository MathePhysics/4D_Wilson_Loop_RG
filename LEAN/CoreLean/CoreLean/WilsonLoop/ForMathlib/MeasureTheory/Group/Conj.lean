module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Two-sided translations and conjugation preserve a left and right invariant measure

A measure on a group which is invariant under the left and the right multiplications is invariant
under the two-sided translations `x ↦ a * x * b`, in particular under the conjugations
`x ↦ g * x * g⁻¹`, and the product of copies of it is invariant under the two-sided translations
of each factor.  This is the case of the Haar measure of a compact group, and of the product of
such measures on a power of the group, which is the Haar measure of the group of gauge
transformations of a set of points; a gauge transformation acts on the field of a bond
`b = (x, y)` by `U(b) ↦ u(x) U(b) u(y)⁻¹`.

## Main statements

* `MeasureTheory.measurePreserving_mul_mul`: `x ↦ a * x * b` preserves `μ`.
* `MeasureTheory.measurePreserving_pi_mul_mul`: `x ↦ (a i * x i * b i)_i` preserves the product of
  copies of `μ`.
* `MeasureTheory.measurePreserving_mul_mul_inv`: `x ↦ g * x * g⁻¹` preserves `μ`.
* `MeasureTheory.integral_mul_mul_inv_eq_self`: `∫ f (g * x * g⁻¹) dμ = ∫ f dμ`.

Both have additive versions (`x ↦ g + x + -g`), as Mathlib's `integral_mul_left_eq_self` has.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Group/Integral.lean` (next to
`MeasureTheory.integral_mul_left_eq_self`).  It is the fact behind "conjugation by `ũ_j` preserves
the lifted group at `i` and its Haar measure" in the proof of `lem:r-decomposition` of the Balaban
Core; the present proof (`Core/StageAverageGauge.lean`) multiplies on the two sides by different
elements and does not use it.  The names avoid `conj`, which in Mathlib's
`MeasureTheory.integral_conj` is the complex conjugation.
-/

@[expose] public section

namespace MeasureTheory

variable {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

/-- **Two-sided translations preserve a left and right invariant measure.** -/
@[to_additive /-- A left and right invariant measure is preserved by `x ↦ a + x + b`. -/]
theorem measurePreserving_mul_mul (a b : G) : MeasurePreserving (fun x ↦ a * x * b) μ μ :=
  (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)

/-- **Two-sided translations of each factor preserve a product of left and right invariant
measures.** -/
@[to_additive /-- Translations `x ↦ (a i + x i + b i)_i` of each factor preserve a product of left
and right invariant measures. -/]
theorem measurePreserving_pi_mul_mul {ι : Type*} [Fintype ι] [SigmaFinite μ] (a b : ι → G) :
    MeasurePreserving (fun x i ↦ a i * x i * b i) (Measure.pi fun _ : ι ↦ μ)
      (Measure.pi fun _ : ι ↦ μ) :=
  measurePreserving_pi _ _ fun i ↦ measurePreserving_mul_mul μ (a i) (b i)

/-- **Conjugation preserves a left and right invariant measure.** -/
@[to_additive /-- A left and right invariant measure is preserved by `x ↦ g + x + -g`. -/]
theorem measurePreserving_mul_mul_inv (g : G) : MeasurePreserving (fun x ↦ g * x * g⁻¹) μ μ :=
  measurePreserving_mul_mul μ g g⁻¹

/-- **The integral against a left and right invariant measure is invariant under conjugation.** -/
@[to_additive /-- The integral against a left and right invariant measure is invariant under
`x ↦ g + x + -g`. -/]
theorem integral_mul_mul_inv_eq_self (f : G → E) (g : G) :
    ∫ x, f (g * x * g⁻¹) ∂μ = ∫ x, f x ∂μ := by
  simp_rw [mul_assoc]
  rw [integral_mul_right_eq_self (fun x ↦ f (g * x)) g⁻¹, integral_mul_left_eq_self]

end MeasureTheory
