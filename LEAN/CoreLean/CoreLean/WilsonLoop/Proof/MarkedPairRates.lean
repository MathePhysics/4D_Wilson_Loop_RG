module

import CoreLean.WilsonLoop.Proof.PairExponents
import CoreLean.WilsonLoop.Proof.HistoryExcess
public import CoreLean.WilsonLoop.Proof.StoppedPairEstimate

/-!
# Nontrivial young pairs from physical estimates and marked charges

## Main result

`StoppingTerms.Matching.PreservesHistory.youngPairEstimateWith_of_localBounds` gives the bound in
[WL] `sec:cauchy-proof` for the pairs in `ComponentHistory.youngSet` at depth `⌊H/2⌋`. It
combines the comparison of density exponents, bounds on the words and a bound on the two
excesses of [WL] `eq:three-piece`. The all-small-field pair is treated separately in
[WL] `prop:stopping-shells`.

## Implementation notes

The charges `u` and `v` allow each run to pay for its own marked tests. A sharp test can
require a different majorant from the mass of its term. The factor `1 + P` for the number of
positions is absorbed by raising the coefficient of the history volume `P` from `Cw` to
`Cw + 1` in the charge sums. The proof of [WL] `thm:lf-comparison` reserves `B_h ≥ Cw + 3`
for the marked estimate. A fixed positive factor in the bounds for the charge sums can be
absorbed into `C` by dividing both charges by that factor and enlarging `C` if necessary.

Only the numerical bounds are defined on all indices. A presentation in common variables
is needed only on each nontrivial young pair. In the notation of [WL], `N` stands for
`N_q⁴`, `b` is the prefactor in the individual word bound and `ρ ^ K` accounts for the
geometric rate of `λ_K`.

## References

* Supplement `def:matched-terms`, `prop:two-run-stopping`, `eq:stopped-density`,
  `prop:dressed-loops-two-runs`, `eq:loop-numbers`.
* [WL] `eq:young-old`, `eq:three-piece`, `thm:lf-comparison`, `eq:lf-comparison`,
  `sec:cauchy-proof`, `eq:cauchy-sequence`.
-/

public section

open MeasureTheory

namespace CoreLean.WilsonLoop.StoppingTerms.Matching

variable {W W' : ℂ} {L k : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L (k + 1)}

variable
    {M : A.Matching B} {H : A.ComponentHistory} {J : B.ComponentHistory}
    (hM : M.PreservesHistory H J) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (S : ComparisonScales) (K : ℕ) {c ρ C N b Cw : ℝ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ C) (hN : 0 ≤ N) (hb : 0 ≤ b) (hw : 0 ≤ Cw)
    (u : A.expansion.Index → ℝ) (v : B.expansion.Index → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hu' : Summable ((H.youngSet (S.youngDepth K)).indicator
      fun i ↦ H.historyWeight (Cw + 1) i * u i))
    (hv' : Summable ((J.youngSet (S.youngDepth K)).indicator
      fun j ↦ J.historyWeight (Cw + 1) j * v j))
    (ha : ∑' i, (H.youngSet (S.youngDepth K)).indicator
      (fun l ↦ H.historyWeight (Cw + 1) l * u l) i ≤ A.totalMass)
    (hb' : ∑' j, (J.youngSet (S.youngDepth K)).indicator
      (fun l ↦ J.historyWeight (Cw + 1) l * v l) j ≤ B.totalMass)

include hM hC hρ hc hN hb hw hu hv hu' hv' ha hb'

/-- For a matching preserving the histories on shifted grids (Supplement `def:matched-terms`),
the nontrivial young pairs satisfy the estimate of [WL] `sec:cauchy-proof` with coefficient
`Cw + 1` and rate `(1 + b) C (1 + N)` times [WL] `eq:cauchy-sequence`.

The following physical inputs are assumed here.

* A common presentation of each such pair, including the integral identities for both runs
  (expected from Supplement `lem:matched-terms` and [WL] `sec:cauchy-proof`).
* Exponential rests and the exponent difference bound where both tests are positive
  (expected from Supplement `prop:two-run-stopping`, `eq:stopped-density`).
* Each word bound on its own density support (expected from [WL] `lem:term-bound`) and
  the bound on their difference on the common density support (expected from Supplement
  `prop:dressed-loops-two-runs`, `eq:loop-numbers` and [WL] `eq:leading-word-difference`).
* A.e. strong measurability of the excess of [WL] `eq:three-piece`.
* Separately, the bound on its integral by the two nonnegative charges (expected from
  [WL] `thm:lf-comparison` and Supplement `eq:excess-tests`).
* Summability of each run's weighted charges on its own young set, with sum at most its
  total mass (expected from [WL] `prop:large-field-weight` with one marked position).

`HasLocalBounds` is used with `z = 0` to compare the normalised words directly. All support
restrictions hold almost everywhere with respect to each pair's measure. -/
theorem PreservesHistory.youngPairEstimateWith_of_localBounds
    (hp : ∀ i ∈ H.youngSet (S.youngDepth K), ∃ p : A.PairPresentation B i (M i),
      ∃ f g : p.Ω → ℝ,
        p.HasLocalBounds f g
          (fun Δ ↦ |Δ| ≤ C * (N + H.totalVolume i) * S.stoppedDensityRate c K) 0
          (b * H.historyWeight Cw i)
          (C * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + ρ ^ K)) ∧
        (∫ x, p.excess x ∂p.μ) ≤ C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
          (1 + H.totalVolume i) * (u i + v (M i))) :
    M.YoungPairEstimateWith H (Cw + 1) (S.youngDepth K)
      ((1 + b) * C * (1 + N) * S.cauchyRate c ρ K) := by
  let D (i : A.expansion.Index) := C * (N + H.totalVolume i) * S.stoppedDensityRate c K
  let β (i : A.expansion.Index) := b * H.historyWeight Cw i
  let d (i : A.expansion.Index) := C * (1 + H.totalVolume i) * H.historyWeight Cw i *
    (S.loopNumber K + ρ ^ K)
  let r := C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K)
  let σ (i : A.expansion.Index) := r * (1 + H.totalVolume i) * (u i + v (M i))
  have hwK := S.comparisonRate_nonneg K
  have hr : 0 ≤ r := mul_nonneg hc (add_nonneg (Real.exp_pos _).le hwK)
  have hσ (i : A.expansion.Index) : 0 ≤ σ i :=
    mul_nonneg (mul_nonneg hr (add_nonneg zero_le_one (H.totalVolume_nonneg i)))
      (add_nonneg (hu i) (hv _))
  -- Compare the densities on the intersection of the positive tests of each young pair.
  have hpair : ∀ i ∈ H.youngSet (S.youngDepth K),
      ∃ p : A.PairPresentation B i (M i), p.Estimate (D i) (β i) (d i) (σ i) := by
    intro i hi
    obtain ⟨p, f, g, h, hs⟩ := hp i hi
    have hP := H.totalVolume_nonneg i
    have hW := H.historyWeight_pos Cw i
    have hD : 0 ≤ D i :=
      mul_nonneg (mul_nonneg hc (add_nonneg hN hP)) (S.stoppedDensityRate_nonneg c K)
    have hβ : 0 ≤ β i := mul_nonneg hb hW.le
    have hd : 0 ≤ d i := by
      have := S.loopNumber_nonneg K
      unfold d
      positivity
    refine ⟨p, p.estimate_of_exponents hD hβ hd f g h.exponents h.wordA_le h.wordB_le
      ?_ h.measurable hs⟩
    simpa only [neg_zero, Complex.exp_zero, one_mul] using h.diff_le
  -- Sum the marked excess bounds using the history of each charge in its own run.
  obtain ⟨hsum, htotal⟩ := hM.summable_and_tsum_weight_mul_excess_le hC (S.youngDepth K)
    (b := Cw) hr u v σ hu hv (fun i _ ↦ ⟨hσ i, le_rfl⟩) hu' hv' ha hb'
  exact M.youngPairEstimateWith_of_rates H S K hρ hc hN hb hw D β d σ hpair
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hsum htotal

/-- The marked estimate of [WL] `sec:cauchy-proof` with separate assumptions on the
exponents (Supplement `eq:stopped-density`), the words ([WL] `lem:term-bound` and Supplement
`prop:dressed-loops-two-runs`) and the excess ([WL] `thm:lf-comparison`).
The presentation and charge assumptions are those of `youngPairEstimateWith_of_localBounds`. -/
theorem PreservesHistory.youngPairEstimateWith_of_marked
    (hp : ∀ i ∈ H.youngSet (S.youngDepth K), ∃ p : A.PairPresentation B i (M i),
      ∃ f g : p.Ω → ℝ,
        (∀ᵐ x ∂p.μ, 0 < p.testA x → 0 < p.testB x →
          p.restA x = Real.exp (f x) ∧ p.restB x = Real.exp (g x) ∧
          |g x - f x| ≤ C * (N + H.totalVolume i) *
            (Real.exp (-(c * S.intervalLength K)) + (S.intervalLength K : ℝ) ^ (2 - S.aStar) +
              (1 + S.intervalLength K) * S.comparisonRate K)) ∧
        (∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → ‖p.wordA x‖ ≤ b * H.historyWeight Cw i) ∧
        (∀ᵐ x ∂p.μ, p.testB x * p.restB x ≠ 0 → ‖p.wordB x‖ ≤ b * H.historyWeight Cw i) ∧
        (∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → p.testB x * p.restB x ≠ 0 →
          ‖p.wordB x - p.wordA x‖ ≤ C * (1 + H.totalVolume i) * H.historyWeight Cw i *
            (S.loopNumber K + ρ ^ K)) ∧
        AEStronglyMeasurable p.excess p.μ ∧
        (∫ x, p.excess x ∂p.μ) ≤ C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
          (1 + H.totalVolume i) * (u i + v (M i))) :
    M.YoungPairEstimateWith H (Cw + 1) (S.youngDepth K)
      ((1 + b) * C * (1 + N) * S.cauchyRate c ρ K) := by
  apply hM.youngPairEstimateWith_of_localBounds hC S K (c := c) hρ hc hN hb hw u v
    hu hv hu' hv' ha hb'
  intro i hi
  obtain ⟨p, f, g, he, hA, hB, hdiff, hm, hs⟩ := hp i hi
  refine ⟨p, f, g, .mk he hA hB ?_ hm, hs⟩
  simpa only [neg_zero, Complex.exp_zero, one_mul] using hdiff

end CoreLean.WilsonLoop.StoppingTerms.Matching
