module

public import CoreLean.WilsonLoop.Core.ComponentCredit
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator
public import CoreLean.WilsonLoop.Proof.HistoryExcess

/-!
# Marked charges of young terms by stopping region — [WL] `thm:lf-comparison`

The excess estimate uses a charge for each nontrivial young term of each run. Following
[WL] `prop:large-field-weight`, we sum the payments of the histories with a given region
before summing the products of the component weights over the regions. This allows the
marked integral to be large compared with the mass of the individual term.

## Main statement

`StoppingTerms.ComponentHistory.summable_and_tsum_charges_of_region_payments` bounds the
charges with weight `exp ((Cw + 1) P)` by the total mass of one run, given the marked
majorant, the regional payments and a bound on the connected sum. Applied separately to
the two rescaled runs it supplies the charge bounds for
`StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le`.

## Implementation notes

The index of a term may already group finer histories. The payment `p i` belongs to that
key, and only keys with the prescribed stopping region enter the sum of payments. We work
in `ℝ≥0∞` until the finite mass bound gives summability in `ℝ`.

In [WL] the component weight is the exponential of the negative component credit.
The common prefactor `R` must include the rescaling of the run. To apply the result
uniformly in the cutoff, any constant absorbed by dividing both `u` and `R` must be
chosen before the cutoff. The marked component estimate and the transfer of the
history payments to the physical representatives remain to be proved.

## References

* [WL] `prop:large-field-weight`, `eq:term-majorant`, `eq:history-payment`, `eq:pattern-sum`,
  `eq:young-old`, `thm:lf-comparison`.
* Supplement `eq:excess-tests`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

variable {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n}

/-- At positive order a nontrivial term has a nonempty union of stopping cubes as its
large-field region, as used in [WL] `prop:large-field-weight`. -/
private theorem StoppingTerms.exists_nonempty_region_of_ne_trivialTerm
    (hn : n ≤ A.cubeSystem.k) (hn₁ : 1 ≤ n) {i : A.expansion.Index} (hi : i ≠ A.trivialTerm) :
    ∃ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty ∧
      (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U := by
  have hZ := ((A.confined i).isUnion_r_Z le_rfl hn₁).unionSites_inner
  refine ⟨_, nonempty_iff_ne_empty.2 ?_, hZ.symm⟩
  intro h
  exact hi ((A.Z_eq_empty_iff i).1 (by rw [← hZ, h, CubeGrid.unionSites_empty]))

/-- The sum over any set of nontrivial terms is bounded by the sum of the regional
majorants if the payments add up to at most one in each region ([WL] `eq:history-payment`,
`eq:pattern-sum`). -/
private theorem StoppingTerms.tsum_indicator_le_sum_of_region_payments
    (hn : n ≤ A.cubeSystem.k) (hn₁ : 1 ≤ n)
    (s : Set A.expansion.Index) (hs : ∀ i ∈ s, i ≠ A.trivialTerm)
    (f p : A.expansion.Index → ℝ≥0∞) (B : Finset (A.cubeSystem.r n hn).Idx → ℝ≥0∞)
    (hpay : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      (∑' i : {i // i ∈ s ∧ (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U}, p i.1) ≤ 1)
    (hkey : ∀ U : Finset (A.cubeSystem.r n hn).Idx, U.Nonempty →
      ∀ i ∈ s, (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U → f i ≤ B U * p i) :
    ∑' i, s.indicator f i ≤ ∑ U ∈ univ.erase ∅, B U := by
  let fibre (U : Finset (A.cubeSystem.r n hn).Idx) :=
    {i | i ∈ s ∧ (A.label i).Z n = (A.cubeSystem.r n hn).unionSites U}
  -- Use the actual region of each term as a witness for the cover.
  calc ∑' i, s.indicator f i
      ≤ ∑ U ∈ univ.erase ∅, ∑' i, (fibre U).indicator (fun j ↦ B U * p j) i := by
        refine ENNReal.tsum_indicator_le_sum_tsum_indicator fun i hi ↦ ?_
        obtain ⟨U, hU, hZ⟩ := A.exists_nonempty_region_of_ne_trivialTerm hn hn₁ (hs i hi)
        exact ⟨U, mem_erase.2 ⟨hU.ne_empty, mem_univ _⟩, ⟨hi, hZ⟩, hkey U hU i hi hZ⟩
    _ ≤ ∑ U ∈ univ.erase ∅, B U := by
        refine sum_le_sum fun U hU ↦ ?_
        have h := hpay U (nonempty_iff_ne_empty.2 (ne_of_mem_erase hU))
        rw [← _root_.tsum_subtype, ENNReal.tsum_mul_left]
        exact (mul_le_mul_right h (B U)).trans_eq (mul_one _)

open Classical in
/-- Sum the regional majorants of [WL] `eq:pattern-sum` in `ℝ≥0∞`, retaining the common
prefactor `R`. The empty region is omitted. -/
private theorem Cubes.sum_ofReal_mul_prod_touchComponents_le
    {d : ℕ} [NeZero d] {a : Finset (Fin 4 → ZMod d) → ℝ} (ha : ∀ X, 0 ≤ a X)
    {R : ℝ} (hR : 0 ≤ R) :
    ∑ U ∈ univ.erase ∅, ENNReal.ofReal (R * ∏ X ∈ touchComponents U, a X) ≤
      ENNReal.ofReal (R * (Real.exp (∑ X with IsTouchConn X, a X) - 1)) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
    mul_nonneg hR (prod_nonneg fun X _ ↦ ha X), ← mul_sum]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_prod_touchComponents_le ha) hR)

open Classical in
/-- **Summing marked charges in one run** ([WL] `thm:lf-comparison`). For nonnegative charges
`u`, component weights `a` and prefactor `R`, the following inputs are assumed here.

* `hpay` bounds the total payment on the young keys of each nonempty region by one
  (expected from [WL] `eq:history-payment` after regrouping by key).
* `hkey` bounds each weighted charge by the product for its region times its own payment
  (expected from the marked version of [WL] `eq:term-majorant` in `thm:lf-comparison`,
  including Supplement `eq:excess-tests` for sharp tests). For the regular parts,
  [WL] `prop:large-field-weight` and Core `cor:totals` apply Core `eq:theorem-two` with
  the stopping step's cutoff `φ_j`. This cutoff need not vanish outside the enlargement
  of the inner region, so the majorant remains an input here.
* `hbudget` compares the resulting exponential bound with the mass of this run
  (expected from [WL] `prop:large-field-weight` and `eq:trivial-term-lower` after rescaling).

The extra unit in the exponent allows the pair comparison to absorb `1 + P`. -/
theorem StoppingTerms.ComponentHistory.summable_and_tsum_charges_of_region_payments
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
    (∀ i, 0 ≤ u i) ∧
    Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight (Cw + 1) i * u i) ∧
    ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight (Cw + 1) l * u l) i ≤
      A.totalMass := by
  let f := fun i ↦ H.historyWeight (Cw + 1) i * u i
  have hf : ∀ i, 0 ≤ (H.youngSet m).indicator f i :=
    Set.indicator_nonneg fun i _ ↦ mul_nonneg (H.historyWeight_pos _ i).le (hu i)
  have htotal : ∑' i, ENNReal.ofReal ((H.youngSet m).indicator f i) ≤
      ENNReal.ofReal A.totalMass := by
    calc ∑' i, ENNReal.ofReal ((H.youngSet m).indicator f i)
        = ∑' i, (H.youngSet m).indicator (ENNReal.ofReal ∘ f) i := by
          simp only [Set.indicator_comp_of_zero ENNReal.ofReal_zero, Function.comp_apply]
      _ ≤ ∑ U ∈ univ.erase ∅, ENNReal.ofReal (R * ∏ X ∈ Cubes.touchComponents U, a X) :=
          A.tsum_indicator_le_sum_of_region_payments hn hn₁ (H.youngSet m)
            (fun _ hi ↦ (H.mem_youngSet.1 hi).2) (ENNReal.ofReal ∘ f) p
            (fun U ↦ ENNReal.ofReal (R * ∏ X ∈ Cubes.touchComponents U, a X)) hpay hkey
      _ ≤ ENNReal.ofReal (R * (Real.exp (∑ X with Cubes.IsTouchConn X, a X) - 1)) :=
          Cubes.sum_ofReal_mul_prod_touchComponents_le ha hR
      _ ≤ ENNReal.ofReal A.totalMass := ENNReal.ofReal_le_ofReal hbudget
  exact ⟨hu, ENNReal.summable_of_tsum_ofReal_ne_top hf (htotal.trans_lt ENNReal.ofReal_lt_top).ne,
    ENNReal.tsum_le_of_tsum_ofReal_le hf A.totalMass_nonneg htotal⟩

end CoreLean.WilsonLoop
