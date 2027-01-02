module

public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.PhysicalQuotient

/-!
# The rates of the young pairs of two runs — [WL] `sec:cauchy-proof`

The sources bound a young pair of terms of two runs by three separate estimates: the comparison of
the densities ([WL] `eq:lf-comparison`, from Supplement `prop:two-run-stopping`), the comparison of
the conditional words (Supplement `prop:dressed-loops-two-runs`) and the sum of the excesses of the
tests (the last statement of [WL] `thm:lf-comparison`).  Each has its own rate in the cutoff `K` and
its own polynomial in the history volume `P = ∑_X P(X)`.  This file puts them in the one form which
the sum over the young pairs uses (`StoppingTerms.Matching.YoungPairEstimateWith`): the rate
`ComparisonScales.cauchyRate` of [WL] `eq:cauchy-sequence` times the history factor
`e^{(C_w + 1) P}`, since `1 + P ≤ e^P`.

## Main definitions

* `ComparisonScales.stoppedDensityRate` is the rate in Supplement `eq:stopped-density`.

## Main statements

* `StoppingTerms.ComponentHistory.one_add_totalVolume_mul_historyWeight_le`:
  `(1 + P) e^{b P} ≤ e^{(b + 1) P}`.
* `ComparisonScales.densityRate_le_cauchyRate`, `ComparisonScales.wordRate_le_cauchyRate`,
  `ComparisonScales.excessRate_le_cauchyRate`: each of the three rates is at most the sequence of
  [WL] `eq:cauchy-sequence`.
* `ComparisonScales.tendsto_comparisonRate`: the rate `w` of Supplement `eq:comparison-scales` tends
  to zero.
* `StoppingTerms.Matching.youngPairEstimateWith_of_rates`: the estimates of the young pairs at the
  rate of `eq:cauchy-sequence`, from the three estimates.

## Implementation notes

The three estimates are hypotheses here.  The constant `N` stands for the number `N_q⁴` of cubes of
the torus at the stopping step, `b` for the prefactor of the bound of the words
([WL] `lem:term-bound`), and the geometric term `ρ ^ K` for the rate `λ_K` of
[WL] `eq:leading-word-difference`.  The trivial pair is not a young pair of `youngSet`; its
excess is the subject of [WL] `prop:stopping-shells`.

## References

* [WL] `eq:young-old`, `thm:lf-comparison`, `eq:lf-comparison`, `sec:cauchy-proof`,
  `eq:cauchy-sequence`.
* Supplement `eq:comparison-scales`, `prop:two-run-stopping`, `prop:dressed-loops-two-runs`,
  `eq:loop-numbers`.
-/

@[expose] public section

noncomputable section

open Filter Finset

open scoped Topology

namespace CoreLean.WilsonLoop

/-! ### The three rates -/

namespace ComparisonScales

variable (S : ComparisonScales)

/-- The rate `e^{-cH} + H^{2 - a_*} + (1 + H) w` of Supplement `eq:stopped-density` and [WL]
`eq:lf-comparison`, at the cutoff `K`. -/
def stoppedDensityRate (c : ℝ) (K : ℕ) : ℝ :=
  Real.exp (-(c * S.intervalLength K)) + (S.intervalLength K : ℝ) ^ (2 - S.aStar) +
    (1 + S.intervalLength K) * S.comparisonRate K

/-- `(1 + H) w ≤ x^W_K`: the square `(1 + H)² w` is one of the terms of Supplement
`eq:loop-numbers`. -/
theorem one_add_intervalLength_mul_comparisonRate_le_loopNumber (K : ℕ) :
    (1 + S.intervalLength K) * S.comparisonRate K ≤ S.loopNumber K := by
  have hw := S.comparisonRate_nonneg K
  have hH : (1 + S.intervalLength K : ℝ) ≤
      (1 + (S.intervalLength K : ℝ)) ^ 2 + (1 + Real.log K) ^ 4 :=
    (le_self_pow₀ (by simp) two_ne_zero).trans (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right hH hw).trans (le_add_of_nonneg_right (by positivity))

/-- `w ≤ x^W_K` (Supplement `eq:comparison-scales`, `eq:loop-numbers`). -/
theorem comparisonRate_le_loopNumber (K : ℕ) : S.comparisonRate K ≤ S.loopNumber K :=
  (le_mul_of_one_le_left (S.comparisonRate_nonneg K) (by simp)).trans
    (S.one_add_intervalLength_mul_comparisonRate_le_loopNumber K)

/-- `w → 0` for the rate `w = Λ K^{1 - a_*}` (Supplement `eq:comparison-scales`). -/
theorem tendsto_comparisonRate : Tendsto S.comparisonRate atTop (𝓝 0) :=
  squeeze_zero S.comparisonRate_nonneg S.comparisonRate_le_loopNumber
    S.summable_loopNumber.tendsto_atTop_zero

/-- The rate `x^W_K + ρ^K` of the words (Supplement `prop:dressed-loops-two-runs`, with a geometric
term for `λ_K`) is at most the sequence of [WL] `eq:cauchy-sequence`. -/
theorem wordRate_le_cauchyRate (c ρ : ℝ) (K : ℕ) :
    S.loopNumber K + ρ ^ K ≤ S.cauchyRate c ρ K := by
  have : 0 ≤ (S.intervalLength K : ℝ) ^ (2 - S.aStar) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have := Real.exp_pos (-(c * S.intervalLength K))
  unfold cauchyRate
  linarith

variable {c ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
include hρ

/-- The rate `e^{-cH} + H^{2 - a_*} + (1 + H) w` of the densities ([WL] `eq:lf-comparison`,
Supplement `prop:two-run-stopping`) is at most the sequence of [WL] `eq:cauchy-sequence`. -/
theorem densityRate_le_cauchyRate :
    S.stoppedDensityRate c K ≤ S.cauchyRate c ρ K := by
  have := S.one_add_intervalLength_mul_comparisonRate_le_loopNumber K
  have := pow_nonneg hρ K
  unfold stoppedDensityRate cauchyRate
  linarith

/-- The rate `e^{-cH} + w` of the summed excesses ([WL] `thm:lf-comparison`) is at most the sequence
of [WL] `eq:cauchy-sequence`. -/
theorem excessRate_le_cauchyRate :
    Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K ≤ S.cauchyRate c ρ K := by
  have : 0 ≤ (S.intervalLength K : ℝ) ^ (2 - S.aStar) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have := S.comparisonRate_le_loopNumber K
  have := pow_nonneg hρ K
  unfold cauchyRate
  linarith

end ComparisonScales

namespace StoppingTerms

/-! ### The history volume of a term -/

namespace ComponentHistory

variable {W : ℂ} {L K' : ℕ} {A : StoppingTerms W L K'} (H : A.ComponentHistory)

/-- `(1 + P) e^{b P} ≤ e^{(b + 1) P}` ([WL] `sec:cauchy-proof`: "since `1 + P ≤ e^P`"). -/
theorem one_add_totalVolume_mul_historyWeight_le (b : ℝ) (ℓ : A.expansion.Index) :
    (1 + H.totalVolume ℓ) * H.historyWeight b ℓ ≤ H.historyWeight (b + 1) ℓ := by
  have h := Real.add_one_le_exp (H.totalVolume ℓ)
  rw [historyWeight_eq_exp, historyWeight_eq_exp, add_one_mul b, add_comm (b * _), Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

end ComponentHistory

/-! ### The estimates of the young pairs -/

namespace Matching

variable {W W' : ℂ} {L K' : ℕ} {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)}

/-- **The estimates of the nontrivial young pairs at the rate of [WL] `eq:cauchy-sequence`**
([WL] `sec:cauchy-proof`), with the history coefficient `C_w + 1`.  Below, `P` is
`H.totalVolume ℓ` for the component history `H` of run A, and the `H` of the rates is the length
`S.intervalLength K`.  Assumed here, for the nontrivial young pairs at the depth `m = ⌊H/2⌋` of
[WL] `eq:young-old`:

* `hp`: a presentation in common variables with the estimates `(D, β, d, σ)` of a pair;
* `hD`: the factor of [WL] `eq:lf-comparison` (expected from Supplement `prop:two-run-stopping`),
  `D ≤ C (N + P) (e^{-cH} + H^{2 - a_*} + (1 + H) w)`;
* `hβ`: the bound `β ≤ b e^{C_w P}` of the words (expected from [WL] `lem:term-bound`);
* `hd`: the bound `d ≤ C (1 + P) e^{C_w P} (x^W_K + ρ^K)` of their difference (expected from
  Supplement `prop:dressed-loops-two-runs`, with `λ_K` at most a multiple of `ρ^K`);
* `hs`, `ht`: the excesses with the weight `e^{C_w P}` are summable, with sum at most
  `C (e^{-cH} + w)` times the masses of the two runs (expected from [WL] `thm:lf-comparison`).

The constant of the conclusion is `(1 + b) C (1 + N)`. -/
theorem youngPairEstimateWith_of_rates (M : A.Matching B)
    (H : A.ComponentHistory) (S : ComparisonScales) (K : ℕ)
    {c ρ C N b Cw : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hb : 0 ≤ b) (hw : 0 ≤ Cw) (D β d σ : A.expansion.Index → ℝ)
    (hp : ∀ ℓ ∈ H.youngSet (S.youngDepth K),
      ∃ p : A.PairPresentation B ℓ (M ℓ), p.Estimate (D ℓ) (β ℓ) (d ℓ) (σ ℓ))
    (hD : ∀ ℓ ∈ H.youngSet (S.youngDepth K),
      D ℓ ≤ C * (N + H.totalVolume ℓ) * S.stoppedDensityRate c K)
    (hβ : ∀ ℓ ∈ H.youngSet (S.youngDepth K), β ℓ ≤ b * H.historyWeight Cw ℓ)
    (hd : ∀ ℓ ∈ H.youngSet (S.youngDepth K),
      d ℓ ≤ C * (1 + H.totalVolume ℓ) * H.historyWeight Cw ℓ * (S.loopNumber K + ρ ^ K))
    (hs : Summable ((H.youngSet (S.youngDepth K)).indicator fun ℓ ↦ H.historyWeight Cw ℓ * σ ℓ))
    (ht : ∑' ℓ, (H.youngSet (S.youngDepth K)).indicator
        (fun i ↦ H.historyWeight Cw i * σ i) ℓ ≤
      C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
        (A.totalMass + B.totalMass)) :
    M.YoungPairEstimateWith H (Cw + 1) (S.youngDepth K)
      ((1 + b) * C * (1 + N) * S.cauchyRate c ρ K) := by
  set Y := H.youngSet (S.youngDepth K)
  set r := S.cauchyRate c ρ K
  have hr : 0 ≤ r := S.cauchyRate_nonneg hρ K
  have hZ : 0 ≤ A.totalMass + B.totalMass := add_nonneg A.totalMass_nonneg B.totalMass_nonneg
  -- `C r` is at most the rate of the conclusion, also with one of the factors `1 + b`, `1 + N`
  have hCr : 0 ≤ C * r := mul_nonneg hC hr
  have hθb : (1 + b) * (C * r) ≤ (1 + b) * C * (1 + N) * r := by
    have := mul_nonneg (mul_nonneg (add_nonneg zero_le_one hb) hCr) hN
    linarith
  have hθ : C * r ≤ (1 + b) * C * (1 + N) * r :=
    (le_mul_of_one_le_left hCr (le_add_of_nonneg_right hb)).trans hθb
  -- the factor of the words, on a young pair
  have hβ' : ∀ ℓ ∈ Y, 1 + β ℓ ≤ (1 + b) * H.historyWeight Cw ℓ := fun ℓ hℓ ↦ by
    linarith [hβ ℓ hℓ, H.one_le_historyWeight hw ℓ]
  -- the excesses with the factor of the words, against those with the history factor
  have hσ₀ : ∀ ℓ, 0 ≤ Y.indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ :=
    Set.indicator_nonneg fun ℓ hℓ ↦ by
      obtain ⟨p, hpℓ⟩ := hp ℓ hℓ
      exact mul_nonneg (add_nonneg zero_le_one hpℓ.β_nonneg) hpℓ.σ_nonneg
  have hσ : ∀ ℓ, Y.indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ ≤
      (1 + b) * Y.indicator (fun ℓ ↦ H.historyWeight Cw ℓ * σ ℓ) ℓ := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ Y
    · obtain ⟨p, hpℓ⟩ := hp ℓ hℓ
      simp only [Set.indicator_of_mem hℓ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hβ' ℓ hℓ) hpℓ.σ_nonneg
    · simp only [Set.indicator_of_notMem hℓ, mul_zero, le_refl]
  have hsσ := (hs.mul_left (1 + b)).of_nonneg_of_le hσ₀ hσ
  refine ⟨D, β, d, σ, hp, fun ℓ hℓ ↦ ⟨?_, ?_⟩, hsσ, ?_⟩
  · obtain ⟨p, hpℓ⟩ := hp ℓ hℓ
    have hP := H.totalVolume_nonneg ℓ
    have hE := (H.historyWeight_pos Cw ℓ).le
    have hNP : N + H.totalVolume ℓ ≤ (1 + N) * (1 + H.totalVolume ℓ) := by
      linarith [mul_nonneg hN hP]
    have hDr : D ℓ ≤ C * ((1 + N) * (1 + H.totalVolume ℓ)) * r :=
      (hD ℓ hℓ).trans <| (mul_le_mul_of_nonneg_left (S.densityRate_le_cauchyRate hρ K)
        (by positivity)).trans (by gcongr)
    calc (1 + β ℓ) * D ℓ
        ≤ (1 + β ℓ) * (C * ((1 + N) * (1 + H.totalVolume ℓ)) * r) :=
          mul_le_mul_of_nonneg_left hDr (add_nonneg zero_le_one hpℓ.β_nonneg)
      _ ≤ (1 + b) * H.historyWeight Cw ℓ * (C * ((1 + N) * (1 + H.totalVolume ℓ)) * r) :=
          mul_le_mul_of_nonneg_right (hβ' ℓ hℓ) (by positivity)
      _ = (1 + b) * C * (1 + N) * r * ((1 + H.totalVolume ℓ) * H.historyWeight Cw ℓ) := by ring
      _ ≤ (1 + b) * C * (1 + N) * r * H.historyWeight (Cw + 1) ℓ :=
          mul_le_mul_of_nonneg_left (H.one_add_totalVolume_mul_historyWeight_le Cw ℓ)
            (by positivity)
  · have hP := H.totalVolume_nonneg ℓ
    have hE := (H.historyWeight_pos Cw ℓ).le
    calc d ℓ ≤ C * (1 + H.totalVolume ℓ) * H.historyWeight Cw ℓ * r :=
          (hd ℓ hℓ).trans <|
            mul_le_mul_of_nonneg_left (S.wordRate_le_cauchyRate c ρ K) (by positivity)
      _ = C * r * ((1 + H.totalVolume ℓ) * H.historyWeight Cw ℓ) := by ring
      _ ≤ (1 + b) * C * (1 + N) * r * H.historyWeight (Cw + 1) ℓ :=
          mul_le_mul hθ (H.one_add_totalVolume_mul_historyWeight_le Cw ℓ) (by positivity)
            (hCr.trans hθ)
  · calc ∑' ℓ, Y.indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ
        ≤ (1 + b) * ∑' ℓ, Y.indicator (fun ℓ ↦ H.historyWeight Cw ℓ * σ ℓ) ℓ := by
          rw [← tsum_mul_left]
          exact hsσ.tsum_le_tsum hσ (hs.mul_left _)
      _ ≤ (1 + b) * (C * r * (A.totalMass + B.totalMass)) := by
          refine mul_le_mul_of_nonneg_left (ht.trans ?_) (add_nonneg zero_le_one hb)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (S.excessRate_le_cauchyRate hρ K) hC) hZ
      _ = (1 + b) * (C * r) * (A.totalMass + B.totalMass) := by ring
      _ ≤ (1 + b) * C * (1 + N) * r * (A.totalMass + B.totalMass) :=
          mul_le_mul_of_nonneg_right hθb hZ

end Matching

end StoppingTerms

end CoreLean.WilsonLoop
