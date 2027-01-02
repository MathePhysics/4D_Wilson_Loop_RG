module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.PosPart
public import CoreLean.WilsonLoop.Proof.PairMixedShells

/-!
# Soft products and sharp errors on one tested support

In [WL] `eq:three-piece`, write the tests of each term as a common factor `c`, a product
of changing soft factors, and a sharp factor. Only the changing soft factors need to
lie in `[0, 1]`. A failed cascade contributes the complement of a whole product as one
factor, as in `cascade_failure_shell`.

## Main results

* `sharpSoftWeight` replaces each changing soft factor by the indicator of its positivity.
* `mixed_shell_side_of_products` bounds the soft change on one side and proves
  integrability of the sharpened density and of the actual sharp error.
* `mixed_shell_cost_le` combines the four integral bounds of a pair in
  [WL] `thm:lf-comparison`.

## Implementation notes

For `StoppingTerms.PairPresentation.integral_excess_le_of_mixed_tests`, apply the
directional estimate twice with the same upper bound `d` on the summed soft errors.
Exchange `a` with `b` and `f` with `g`, and use the rest of the corresponding run.
After factoring the tests, the original mass is integrable by `integrable_massA` or
`integrable_massB`. Measurability of the two new integrands still needs to be checked
for the individual factors.

For a passed test, `abs_softChi_div_sub_le` converts the displacement of the tested
quantity into an error in the factor. For a failed cascade, count each constituent
with its inverse width in the error for the whole complement. The bound on the sum
requires these multiplicities and the orders of the actual tests.

The sharp term keeps the original soft factors. If `f = 1 - P_A` and `g = 1 - P_B`,
then `(f - g)⁺ = (P_B - P_A)⁺` as in Supplement `eq:excess-tests`. It can be
nonzero even when there are no soft factors and `d = 0`.

In the scalar bound take `V = 1 + P` and `t = exp (-c H) + w`. The application
requires a common `C` uniform in the cutoff, with room for `2 * C` in the final
comparison constant. The scalar inequality alone makes no uniformity assertion.

## References

[WL] `lem:soft-shells`, `eq:soft-shell-bound`, `cor:tested-quantities`, `thm:lf-comparison`.
Supplement `eq:excess-tests`, `prop:two-run-density-operation`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

/-- The common weight times the sharp indicators of the changed soft factors in
[WL] `eq:soft-shell-bound`. The separate sharp tests of the component are kept outside. -/
def sharpSoftWeight {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ℝ) : ℝ :=
  c * ∏ i ∈ s, if 0 < a i then 1 else 0

/-- The weight of [WL] `lem:soft-shells` equals the common factor where every changed
soft factor is positive, and vanishes elsewhere. This includes the empty family. -/
theorem sharpSoftWeight_eq_ite {ι : Type*} (s : Finset ι) (a : ι → ℝ) (c : ℝ) :
    sharpSoftWeight s a c = if ∀ i ∈ s, 0 < a i then c else 0 := by
  rw [sharpSoftWeight, prod_boole, mul_ite, mul_one, mul_zero]

/-- Sharpening the soft tests in [WL] `eq:soft-shell-bound` preserves nonnegativity. -/
theorem sharpSoftWeight_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ sharpSoftWeight s a c := by
  rw [sharpSoftWeight_eq_ite]
  exact ite_nonneg hc le_rfl

/-- The soft estimate of [WL] `eq:soft-shell-bound` on the support of the first
tested density, with integrable majorants for both parts of its mixed excess.
The signs, ranges, integrability of the original density and measurability of both
integrands are assumed here (expected from the physical presentation in Supplement
`lem:matched-terms` and [WL] `eq:three-piece`).

The local comparisons are assumed here (expected from [WL] `cor:tested-quantities`
and `lem:soft-shells`) only at positive tested mass. The total soft error bound is
assumed here (expected from the counts in [WL] `thm:lf-comparison`), as is finiteness
of the sharpened mass (expected from the marked form of [WL] `eq:term-majorant`).
The sharp error is integrable by domination by the original tested density. -/
theorem mixed_shell_side_of_products
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    (a b : Ω → ι → ℝ) (c f g r : Ω → ℝ) (δ : ι → ℝ) {d : ℝ}
    (hδ : (∑ i ∈ s, δ i) ≤ d) (hd : 0 ≤ d)
    (h : ∀ᵐ x ∂μ, 0 ≤ c x ∧ 0 ≤ f x ∧ 0 ≤ g x ∧ 0 ≤ r x ∧
      ∀ i ∈ s, a x i ∈ Set.Icc 0 1 ∧ b x i ∈ Set.Icc 0 1)
    (hlocal : ∀ᵐ x ∂μ, 0 < (c x * ∏ i ∈ s, a x i) * f x * r x →
      ∀ i ∈ s, |a x i - b x i| ≤ δ i)
    (hi : Integrable (fun x ↦ (c x * ∏ i ∈ s, a x i) * f x * r x) μ)
    (hm : AEStronglyMeasurable (fun x ↦ sharpSoftWeight s (a x) (c x) * f x * r x) μ)
    (he : AEStronglyMeasurable
      (fun x ↦ (c x * ∏ i ∈ s, a x i) * (f x - g x)⁺ * r x) μ)
    (hfin : (∫⁻ x, ENNReal.ofReal (sharpSoftWeight s (a x) (c x) * f x * r x) ∂μ) ≠ ∞) :
    (∀ᵐ x ∂μ, ((c x * ∏ i ∈ s, a x i) - (c x * ∏ i ∈ s, b x i))⁺ * f x * r x ≤
      d * (sharpSoftWeight s (a x) (c x) * f x * r x)) ∧
    Integrable (fun x ↦ sharpSoftWeight s (a x) (c x) * f x * r x) μ ∧
    Integrable (fun x ↦ (c x * ∏ i ∈ s, a x i) * (f x - g x)⁺ * r x) μ := by
  have ha : ∀ᵐ x ∂μ, 0 ≤ c x * ∏ i ∈ s, a x i := by
    filter_upwards [h] with x hx
    obtain ⟨hc, -, -, -, hab⟩ := hx
    exact mul_nonneg hc (prod_nonneg fun i hi ↦ (hab i hi).1.1)
  have hs : 0 ≤ᵐ[μ] fun x ↦ sharpSoftWeight s (a x) (c x) * f x * r x := by
    filter_upwards [h] with x hx
    obtain ⟨hc, hf, -, hr, -⟩ := hx
    exact mul_nonneg (mul_nonneg (sharpSoftWeight_nonneg s _ hc) hf) hr
  have hpart {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : (u - v)⁺ ≤ u :=
    sup_le (sub_le_self _ hv) hu
  refine ⟨?_, (lintegral_ofReal_ne_top_iff_integrable hm hs).mp hfin, hi.mono he ?_⟩
  · filter_upwards [h, ha, hs, hlocal] with x hx hax hsx hcompare
    obtain ⟨hc, hf, -, hr, hab⟩ := hx
    have weight {u v : ℝ} (huv : u ≤ v) : u * f x * r x ≤ v * f x * r x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huv hf) hr
    by_cases hpos : 0 < (c x * ∏ i ∈ s, a x i) * f x * r x
    · have hprod := s.posPart_mul_prod_sub_mul_prod_le hc
        (fun i hi ↦ (hab i hi).1) (fun i hi ↦ (hab i hi).2) (hcompare hpos)
      rw [← mul_assoc d, ← mul_assoc d]
      exact weight (hprod.trans (mul_le_mul_of_nonneg_right hδ (sharpSoftWeight_nonneg s _ hc)))
    · -- Off the tested support, the soft excess is at most the vanishing tested mass.
      have hbx := mul_nonneg hc (prod_nonneg fun i hi ↦ (hab i hi).2.1)
      exact (weight (hpart hax hbx)).trans ((not_lt.mp hpos).trans (mul_nonneg hd hsx))
  · -- The sharp error is paid by the original mass, independently of the soft rate.
    filter_upwards [h, ha] with x hx hax
    obtain ⟨-, hf, hg, hr, -⟩ := hx
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hax (posPart_nonneg _)) hr),
      Real.norm_of_nonneg (mul_nonneg (mul_nonneg hax hf) hr)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpart hf hg) hax) hr

/-- Combine the soft and sharp costs of [WL] `thm:lf-comparison` for one pair.
Here `V` represents one plus the history volume and `t` the sum of the geometric and
coupling rates. The soft rate bound and nonnegative charges are assumed here
(expected from [WL] `thm:lf-comparison`), as are the two sharpened mass bounds
(expected from the marked `eq:term-majorant`) and the integrated sharp errors
(expected from Supplement `eq:excess-tests` and `prop:two-run-density-operation`).
Each side uses its own charge, once for each kind of error. -/
theorem mixed_shell_cost_le {d V C t u v a b p q : ℝ}
    (hd : 0 ≤ d) (hsoft : d ≤ C * t * V)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a ≤ u) (hb : b ≤ v)
    (hp : p ≤ C * t * V * u) (hq : q ≤ C * t * V * v) :
    d * (a + b) + (p + q) ≤ 2 * C * t * V * (u + v) := by
  have hmass : d * (a + b) ≤ C * t * V * (u + v) :=
    (mul_le_mul_of_nonneg_left (add_le_add ha hb) hd).trans
      (mul_le_mul_of_nonneg_right hsoft (add_nonneg hu hv))
  have hsharp : p + q ≤ C * t * V * (u + v) := by
    rw [mul_add]
    exact add_le_add hp hq
  rw [mul_assoc 2, mul_assoc 2, mul_assoc 2, two_mul]
  exact add_le_add hmass hsharp

end CoreLean.WilsonLoop
