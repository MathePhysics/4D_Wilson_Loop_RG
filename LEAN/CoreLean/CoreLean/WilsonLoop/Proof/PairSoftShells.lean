module

public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.StoppingShells

/-!
# The two soft excesses of the all-small-field pair

In [WL] `eq:three-piece` each excess keeps the density of its own run. We work with a
`PairPresentation` in common variables (Supplement `def:matched-terms`(ii)).

## Main results

* `PairPresentation.integral_excess_le_of_majorants` integrates the two one-sided estimates.
* `PairPresentation.integral_excess_le_of_softProduct` bounds their sum for the products of
  [WL] `eq:test-function` by one quarter of `eq:stopping-shells` times the sum of the masses.

## Implementation notes

We estimate the pair before division. The factor four in [WL] `prop:stopping-shells` accounts
for changes to the numerator and normalisation of both runs. Here an enlarged sharp test need
only cover the support of its own soft test, as in `eq:soft-shell-bound`. The integral bound
and the integrability of the excess are separate fields of `PairPresentation.Estimate`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.StoppingTerms

open MeasureTheory
open scoped ENNReal NNReal

variable {W W' : ℂ} {L k k' : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L k'}
  {i : A.expansion.Index} {j : B.expansion.Index}

namespace PairPresentation

attribute [local instance] measurableSpace

variable (p : A.PairPresentation B i j)

/-- Integrate the two one-sided bounds in [WL] `eq:three-piece` with a common nonnegative
rate `r`. Once the bounds hold, integration itself needs no sign condition on `r`.
The inequality holds even when the integral of the excess defaults to zero.
Using it in `Estimate` requires a separate proof of `integrable_excess`. -/
theorem integral_excess_le_of_majorants {r : ℝ} (_hr : 0 ≤ r)
    (u v : p.Ω → ℝ) (hu : Integrable u p.μ) (hv : Integrable v p.μ)
    (ha : ∀ᵐ x ∂p.μ, (p.testA x - p.testB x)⁺ * p.restA x ≤ r * u x)
    (hb : ∀ᵐ x ∂p.μ, (p.testB x - p.testA x)⁺ * p.restB x ≤ r * v x) :
    ∫ x, p.excess x ∂p.μ ≤ r * ((∫ x, u x ∂p.μ) + ∫ x, v x ∂p.μ) := by
  rw [← integral_add hu hv, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hu.add hv).const_mul r) ?_
  · filter_upwards [p.restA_nonneg, p.restB_nonneg] with x hA hB
    exact add_nonneg (mul_nonneg (posPart_nonneg _) hA) (mul_nonneg (posPart_nonneg _) hB)
  · filter_upwards [ha, hb] with x hA hB
    exact (add_le_add hA hB).trans_eq (mul_add r (u x) (v x)).symm

/-- The two excesses of [WL] `eq:three-piece` for a pair of products of passed soft tests
(`lem:soft-shells`, `prop:stopping-shells`). The product presentations and cube count of
the trivial pair are assumed here (expected from `prop:stopping-shells`). The comparison
of tested quantities is assumed here (expected from `cor:tested-quantities`) only where
the smaller argument is below `(1 + κ)t`, since both cutoffs vanish elsewhere.

The integrable majorants on the respective supports and their mass bounds are assumed here
(expected from `eq:soft-shell-bound`, `eq:term-majorant` and `eq:trivial-term-lower`).
For each run the enlarged sharp density has the same scalar factor in its upper bound
as the original mass has in its lower bound, leaving the ratio `exp (2 * C)`. -/
theorem integral_excess_le_of_softProduct {ι : Type*} {s : Finset ι} {N : ℕ}
    {κ C : ℝ} {t : ℝ≥0∞} {δ : ℝ≥0} (hκ : 0 < κ) (ht₀ : t ≠ 0) (ht : t ≠ ∞)
    (hcard : s.card ≤ N ^ 4) (f g : p.Ω → ι → ℝ≥0∞)
    (ha : ∀ᵐ x ∂p.μ, p.testA x = softProduct κ t (f x) s)
    (hb : ∀ᵐ x ∂p.μ, p.testB x = softProduct κ t (g x) s)
    (h : ∀ᵐ x ∂p.μ, ∀ l ∈ s, min (f x l) (g x l) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f x l) (g x l) ≤ δ * t)
    (u v : p.Ω → ℝ) (hu : Integrable u p.μ) (hv : Integrable v p.μ)
    (hu' : ∀ᵐ x ∂p.μ, 0 ≤ u x ∧ (0 < p.testA x → p.restA x ≤ u x))
    (hv' : ∀ᵐ x ∂p.μ, 0 ≤ v x ∧ (0 < p.testB x → p.restB x ≤ v x))
    (hA : ∫ x, u x ∂p.μ ≤ Real.exp (2 * C) * A.mass i)
    (hB : ∫ x, v x ∂p.μ ≤ Real.exp (2 * C) * B.mass j) :
    ∫ x, p.excess x ∂p.μ ≤ stoppingShellRate κ C N δ / 4 * (A.mass i + B.mass j) := by
  let r := (N : ℝ) ^ 4 * (δ / κ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hdiff : ∀ᵐ x ∂p.μ, |p.testA x - p.testB x| ≤ r := by
    filter_upwards [ha, hb, h] with x hax hbx hx
    rw [hax, hbx]
    exact (abs_softProduct_sub_le hκ ht₀ ht hx).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (div_nonneg δ.coe_nonneg hκ.le))
  -- Only the run with the larger test can contribute a positive excess.
  have side {a b ρ w : ℝ} (hb : 0 ≤ b) (hab : |a - b| ≤ r)
      (hw : 0 ≤ w ∧ (0 < a → ρ ≤ w)) : (a - b)⁺ * ρ ≤ r * w := by
    by_cases ha : 0 < a
    · have hp : (a - b)⁺ ≤ r := sup_le ((le_abs_self _).trans hab) hr
      exact (mul_le_mul_of_nonneg_left (hw.2 ha) (posPart_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hp hw.1)
    · rw [posPart_eq_zero.mpr (sub_nonpos.mpr ((not_lt.mp ha).trans hb)), zero_mul]
      exact mul_nonneg hr hw.1
  calc
    ∫ x, p.excess x ∂p.μ ≤ r * ((∫ x, u x ∂p.μ) + ∫ x, v x ∂p.μ) := by
      apply p.integral_excess_le_of_majorants hr u v hu hv
      · filter_upwards [p.testB_nonneg, hdiff, hu'] with x hbx hx hux
        exact side hbx hx hux
      · filter_upwards [p.testA_nonneg, hdiff, hv'] with x hax hx hvx
        exact side hax ((abs_sub_comm _ _).trans_le hx) hvx
    _ ≤ r * (Real.exp (2 * C) * A.mass i + Real.exp (2 * C) * B.mass j) :=
      mul_le_mul_of_nonneg_left (add_le_add hA hB) hr
    _ = _ := by
      unfold stoppingShellRate r
      rw [div_eq_mul_inv]
      ring

end PairPresentation

end CoreLean.WilsonLoop.StoppingTerms

end
