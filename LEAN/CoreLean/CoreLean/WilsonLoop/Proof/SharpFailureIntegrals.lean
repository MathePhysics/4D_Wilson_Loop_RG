module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPartErase
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integrating the sharp excess on one side of a pair

## Main result

`lintegral_sharp_change_le_sum_marks` bounds the sharp part of one excess in
[WL] `eq:three-piece` by the sum of the integral bounds for individual marks.
At a mark `i` on side A the change is `(P_B i - P_A i)⁺`. All other untreated
components keep their factors `1 - P_A j`.

## Application to the mixed tests

In `mixed_shell_side_of_products` take the sharp factors `f` and `g` to be the
products of `1 - P_A` and `1 - P_B`. Here `c` includes the common factors and the
original soft product of A, and `r` is the rest of A. For the second excess swap
the two families and use the soft product and rest of B on the same measure.

The mark estimate must include the weight of the other components when passing
from Supplement `eq:excess-tests` to the common variables. Its budget can keep
the gauge density error linear and take the quarter power only on the geometric
error. The sum over marks introduces no further power loss.

## References

* [WL] `eq:three-piece`, `thm:lf-comparison`.
* Supplement `eq:excess-tests`, `prop:two-run-density-operation`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- Bound the lower integral of one sharp excess in [WL] `thm:lf-comparison`.
Only marks with a strict increase in the pass probability and positive remaining
weight need a comparison. Only the envelopes `w i` need to be a.e. measurable.

The sign and upper bounds are assumed here (expected from [WL] `eq:three-piece`
and Supplement `lem:matched-terms`). The measurable envelopes and domination on
the common space are assumed here (expected from Supplement `eq:excess-tests`
and `prop:two-run-density-operation`), as are their integral bounds (expected
from the marked estimate in [WL] `thm:lf-comparison`). -/
theorem lintegral_sharp_change_le_sum_marks
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [DecidableEq ι]
    (s : Finset ι) (c r : Ω → ℝ) (p q : Ω → ι → ℝ)
    (h : ∀ᵐ x ∂μ, 0 ≤ c x * r x ∧ ∀ i ∈ s, p x i ≤ 1 ∧ q x i ≤ 1)
    (w : ι → Ω → ℝ≥0∞) (hm : ∀ i ∈ s, AEMeasurable (w i) μ)
    (hmark : ∀ᵐ x ∂μ, ∀ i ∈ s, p x i < q x i →
      0 < c x * r x * ∏ j ∈ s.erase i, (1 - p x j) →
      ENNReal.ofReal (c x * (q x i - p x i)⁺ * r x * ∏ j ∈ s.erase i, (1 - p x j)) ≤
        w i x)
    (b : ι → ℝ≥0∞) (hb : ∀ i ∈ s, ∫⁻ x, w i x ∂μ ≤ b i) :
    (∫⁻ x, ENNReal.ofReal
      (c x * ((∏ i ∈ s, (1 - p x i)) - ∏ i ∈ s, (1 - q x i))⁺ * r x) ∂μ) ≤
        ∑ i ∈ s, b i := by
  refine le_trans ?_ (sum_le_sum hb)
  rw [← lintegral_finsetSum' s hm]
  refine lintegral_mono_ae ?_
  filter_upwards [h, hmark] with x hx hmx
  obtain ⟨hcr, hpq⟩ := hx
  have hp : ∀ i ∈ s, 0 ≤ 1 - p x i := fun i hi ↦ sub_nonneg.mpr (hpq i hi).1
  have hq : ∀ i ∈ s, 0 ≤ 1 - q x i := fun i hi ↦ sub_nonneg.mpr (hpq i hi).2
  have hrest (i : ι) : 0 ≤ ∏ j ∈ s.erase i, (1 - p x j) :=
    prod_nonneg fun j hj ↦ hp j (mem_of_mem_erase hj)
  have hprod := s.posPart_prod_sub_prod_le_sum_erase hp hq
  simp only [sub_sub_sub_cancel_left] at hprod
  rw [mul_right_comm (c x)]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hprod hcr)).trans ?_
  rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
    mul_nonneg hcr (mul_nonneg (posPart_nonneg _) (hrest i))]
  refine sum_le_sum fun i hi ↦ ?_
  -- Separate the two ways a mark can have zero weight before using its envelope.
  rw [← mul_assoc, mul_right_comm (c x * r x)]
  obtain hz | hpos := (mul_nonneg hcr (hrest i)).eq_or_lt
  · simp [← hz]
  by_cases hlt : p x i < q x i
  · rw [mul_right_comm (c x * r x), mul_right_comm (c x)]
    exact hmx i hi hlt hpos
  · simp [posPart_eq_zero.mpr (sub_nonpos.mpr (not_lt.mp hlt))]

end CoreLean.WilsonLoop
