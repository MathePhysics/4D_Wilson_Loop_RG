module

public import CoreLean.WilsonLoop.Proof.YoungRegionCharges
public import CoreLean.WilsonLoop.Proof.PairLayerBounds
import CoreLean.WilsonLoop.Proof.HistoryPairRates

/-!
# One charge for soft and sharp tests on a marked history

## Main statement

`StoppingTerms.ComponentHistory.hasYoungCharges_max_of_marked` constructs the charge
for one run in [WL] `thm:lf-comparison`. Apply it to each rescaled run to obtain the two
`HasYoungCharges` bounds in `StoppingTerms.Matching.HasLayerComparison`.

## Implementation notes

At a nontrivial young key, `u` can bound the sharpened mass for the soft tests and `v`
the directional sharp excess after its scalar rate has been removed. At zero rate,
take `v = 0` once the sharp integral has been shown to vanish.
The nonnegative maximum dominates both inputs to the mixed shell estimate. They must
use the same history payment at each key, so the larger reading still fits that payment.

The marked estimate allows a factor `1 + P` at exponent `Bh`. One unit of the exponent
pays for this factor before summing over regions. The charge retains exponent `Cw + 1`
for `StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le`.
Thus two of the three units in the gap of [WL] `thm:lf-comparison` suffice for these steps.

## References

* [WL] `prop:large-field-weight`, `eq:term-majorant`, `eq:history-payment`, `eq:pattern-sum`,
  `thm:lf-comparison`, `sec:cauchy-proof`.
* Supplement `eq:excess-tests`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

namespace StoppingTerms.ComponentHistory

variable {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} (H : A.ComponentHistory)

/-- A unit of the history exponent absorbs the factor `1 + P` for a marked position
in [WL] `thm:lf-comparison`, leaving exponent `b`. -/
private theorem historyWeight_le_div_one_add_totalVolume {b Bh : ℝ} (hb : b + 1 ≤ Bh)
    (i : A.expansion.Index) :
    H.historyWeight b i ≤ H.historyWeight Bh i / (1 + H.totalVolume i) := by
  have hP := H.totalVolume_nonneg i
  rw [le_div_iff₀' (add_pos_of_pos_of_nonneg zero_lt_one hP)]
  refine (H.one_add_totalVolume_mul_historyWeight_le b i).trans ?_
  rw [historyWeight_eq_exp, historyWeight_eq_exp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hb hP)

/-- Remove the factor `1 + P` from a marked estimate at one key ([WL] `thm:lf-comparison`).
The bound `q` may include an extended nonnegative payment. Only the finite positive factor
`1 + P` is cancelled. Negative readings contribute zero to the charge. -/
private theorem ofReal_historyWeight_mul_max_le_of_marked {b Bh : ℝ} (hb : b + 1 ≤ Bh)
    (i : A.expansion.Index) {z : ℝ} {q : ℝ≥0∞}
    (hz : ENNReal.ofReal (H.historyWeight Bh i * z) ≤ ENNReal.ofReal (1 + H.totalVolume i) * q) :
    ENNReal.ofReal (H.historyWeight b i * max 0 z) ≤ q := by
  rcases le_total z 0 with hz₀ | hz₀
  · rw [max_eq_left hz₀, mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  rw [max_eq_right hz₀]
  have hP : 0 < 1 + H.totalVolume i :=
    add_pos_of_pos_of_nonneg zero_lt_one (H.totalVolume_nonneg i)
  have hw := (le_div_iff₀' hP).1 (H.historyWeight_le_div_one_add_totalVolume hb i)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hP).ne' ENNReal.ofReal_ne_top).1
  rw [← ENNReal.ofReal_mul hP.le, ← mul_assoc]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw hz₀)).trans hz

end StoppingTerms.ComponentHistory

open Classical in
/-- The regional payment estimate in the form needed by [WL] `thm:lf-comparison`.
The payments, majorant and mass comparison are assumed here as in
`StoppingTerms.ComponentHistory.summable_and_tsum_charges_of_region_payments`. -/
theorem StoppingTerms.ComponentHistory.hasYoungCharges_of_region_payments
    {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} (H : A.ComponentHistory)
    (hn : n ≤ A.cubeSystem.k) (hn₁ : 1 ≤ n) (m : ℕ) (Cw : ℝ)
    (u : A.expansion.Index → ℝ) (hu : ∀ i, 0 ≤ u i)
    (a : Finset (A.cubeSystem.r n hn).Idx → ℝ) (ha : ∀ X, 0 ≤ a X)
    (p : A.expansion.Index → ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R)
    (hpay : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      (∑' i : {i // i ∈ H.youngSet m ∧ (A.label i).Z n =
        (A.cubeSystem.r n hn).unionSites U}, p i.1) ≤ 1)
    (hkey : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      ∀ i ∈ H.youngSet m, (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U →
      ENNReal.ofReal (H.historyWeight (Cw + 1) i * u i) ≤
        ENNReal.ofReal (R * ∏ X ∈ Cubes.touchComponents U, a X) * p i)
    (hbudget : R * (Real.exp (∑ X with Cubes.IsTouchConn X, a X) - 1) ≤ A.totalMass) :
    H.HasYoungCharges m Cw u :=
  H.summable_and_tsum_charges_of_region_payments hn hn₁ m Cw u hu a ha p hR hpay hkey hbudget

open Classical in
/-- **A shared charge for the two marked estimates** ([WL] `thm:lf-comparison`).
For any two real readings `u` and `v`, the nonnegative maximum has summable weighted
charges on the nontrivial young keys, with sum at most the mass of this run. We assume
nonnegative component activities `a`, a nonnegative rescaled prefactor `R` and the following
bounds in the same normalisation.

* `hpay` bounds the payments on each nonempty stopping region by one, assumed here
  after regrouping histories by key (expected from [WL] `eq:history-payment`).
* `hku` and `hkv` bound the readings `u` and `v` with the same payment, assumed here
  (expected from [WL] `eq:term-majorant` with one marked position in `thm:lf-comparison`
  and Supplement `eq:excess-tests` for sharp changes). For the regular parts,
  [WL] `prop:large-field-weight` and Core `cor:totals` apply Core `eq:theorem-two` with
  the stopping step's cutoff `φ_j`. This cutoff need not vanish outside the enlargement
  of the inner region, so both majorants remain inputs here.
* `hbudget` compares the regional sum bound with the total mass, assumed here after
  rescaling (expected from [WL] `eq:pattern-sum` and `eq:trivial-term-lower`).

Taking the larger reading before summing uses `hpay` only once. -/
theorem StoppingTerms.ComponentHistory.hasYoungCharges_max_of_marked
    {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} (H : A.ComponentHistory)
    (hn : n ≤ A.cubeSystem.k) (hn₁ : 1 ≤ n) (m : ℕ) (Cw : ℝ)
    (u v : A.expansion.Index → ℝ) {Bh : ℝ} (hb : Cw + 2 ≤ Bh)
    (a : Finset (A.cubeSystem.r n hn).Idx → ℝ) (ha : ∀ X, 0 ≤ a X)
    (p : A.expansion.Index → ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R)
    (hpay : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      (∑' i : {i // i ∈ H.youngSet m ∧ (A.label i).Z n =
        (A.cubeSystem.r n hn).unionSites U}, p i.1) ≤ 1)
    (hku : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      ∀ i ∈ H.youngSet m, (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U →
        ENNReal.ofReal (H.historyWeight Bh i * u i) ≤
          ENNReal.ofReal (1 + H.totalVolume i) *
            (ENNReal.ofReal (R * ∏ X ∈ Cubes.touchComponents U, a X) * p i))
    (hkv : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      ∀ i ∈ H.youngSet m, (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U →
        ENNReal.ofReal (H.historyWeight Bh i * v i) ≤
          ENNReal.ofReal (1 + H.totalVolume i) *
            (ENNReal.ofReal (R * ∏ X ∈ Cubes.touchComponents U, a X) * p i))
    (hbudget : R * (Real.exp (∑ X with Cubes.IsTouchConn X, a X) - 1) ≤ A.totalMass) :
    H.HasYoungCharges m Cw (fun i ↦ max 0 (max (u i) (v i))) := by
  refine H.hasYoungCharges_of_region_payments hn hn₁ m Cw
    (fun i ↦ max 0 (max (u i) (v i))) (fun _ ↦ le_max_left _ _) a ha p hR hpay ?_ hbudget
  intro U hU i hi hZ
  have hgap : Cw + 1 + 1 ≤ Bh := by rwa [add_assoc, one_add_one_eq_two]
  apply H.ofReal_historyWeight_mul_max_le_of_marked hgap i
  rcases max_choice (u i) (v i) with h | h <;> rw [h]
  exacts [hku U hU i hi hZ, hkv U hU i hi hZ]

end CoreLean.WilsonLoop
