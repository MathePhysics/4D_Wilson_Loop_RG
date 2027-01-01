module

import CoreLean.WilsonLoop.Proof.HistoryPairRates
public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.PhysicalQuotient
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates

/-!
# The all-small-field pair at the Cauchy rate — [WL] `sec:cauchy-proof`

## Main statement

`StoppingTerms.trivialPairEstimate_of_rates` puts the density, word and stopping-shell
estimates of the pair of trivial terms at the rate of [WL] `eq:cauchy-sequence`.
The history volume is zero. The excess is charged to the masses of the two trivial terms,
separately from the sum over the nontrivial young pairs.

## Implementation notes

In [WL] the number `N` is `N_q⁴`, `lam` is the leading-word bound `λ_K` and `r` can be taken
to be the stopping-shell rate. At `K' = K - j_q`,
`Ensemble.leadingWordRate_add_stoppingShellRate_le` bounds their sum with ratio
`ρ = L^{-min(κ, σ)}` for the two geometric exponents. One can enlarge `C` to cover this
coefficient and the density and word bounds before choosing `K`.

## References

* [WL] `thm:lf-comparison`, `eq:stopping-shells`, `eq:leading-word-difference`,
  `eq:cauchy-sequence`.
* Supplement `eq:comparison-scales`, `prop:two-run-stopping`, `prop:dressed-loops-two-runs`,
  `eq:loop-numbers`.
-/

public section

noncomputable section

namespace CoreLean.WilsonLoop.StoppingTerms

variable {W W' : ℂ} {L k k' : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L k'}

/-- The all-small-field pair satisfies the estimates of [WL] `sec:cauchy-proof` at
`(1 + b) C (1 + N + C)` times the rate of `eq:cauchy-sequence`.

The presentation and its estimates are assumed here, including the integral identities for
both runs (expected from Supplement `lem:matched-terms` and [WL] `sec:cauchy-proof`).
At zero history volume we assume the density comparison of [WL] `thm:lf-comparison`
(Supplement `prop:two-run-stopping`), the word bound of [WL] `lem:term-bound`, the word
difference bound of Supplement `prop:dressed-loops-two-runs` and the integrated excess
bound expected from [WL] `prop:stopping-shells`.
The hypothesis `hgeo` bounds the sum of the rates of `eq:leading-word-difference` and
`eq:stopping-shells`. -/
theorem trivialPairEstimate_of_rates (S : ComparisonScales) (K : ℕ)
    {c ρ C N b D β d σ lam r : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hr : 0 ≤ r) (hl : 0 ≤ lam) (hgeo : lam + r ≤ C * ρ ^ K)
    (p : A.PairPresentation B A.trivialTerm B.trivialTerm) (hp : p.Estimate D β d σ)
    (hD : D ≤ C * N * (Real.exp (-(c * S.intervalLength K)) +
      (S.intervalLength K : ℝ) ^ (2 - S.aStar) +
      (1 + S.intervalLength K) * S.comparisonRate K))
    (hβ : β ≤ b) (hd : d ≤ C * (S.loopNumber K + lam))
    (hs : σ ≤ r * (A.mass A.trivialTerm + B.mass B.trivialTerm)) :
    A.TrivialPairEstimate B ((1 + b) * C * (1 + N + C) * S.cauchyRate c ρ K) := by
  set a := S.cauchyRate c ρ K
  have ha : 0 ≤ a := S.cauchyRate_nonneg hρ K
  have hb := hp.β_nonneg.trans hβ
  have hβ₀ := add_nonneg zero_le_one hp.β_nonneg
  -- Both geometric errors fit in the same part of the Cauchy rate.
  have hpow : ρ ^ K ≤ a :=
    (le_add_of_nonneg_left (S.loopNumber_nonneg K)).trans (S.wordRate_le_cauchyRate c ρ K)
  have hsum : lam + r ≤ C * a := hgeo.trans (mul_le_mul_of_nonneg_left hpow hC)
  -- Enlarge the word factor only after bounding the error, without a sign assumption on `D`.
  rw [mul_assoc (1 + b) C, mul_assoc (1 + b)]
  have hfactor {x : ℝ} (hx : x ≤ C * (1 + N + C) * a) :
      (1 + β) * x ≤ (1 + b) * (C * (1 + N + C) * a) := by
    refine (mul_le_mul_of_nonneg_left hx hβ₀).trans ?_
    gcongr
  refine ⟨p, D, β, d, σ, hp, ?_, ?_, ?_⟩
  · apply hfactor
    calc
      D ≤ C * N * a :=
        hD.trans (mul_le_mul_of_nonneg_left (S.densityRate_le_cauchyRate hρ K) (by positivity))
      _ ≤ C * (1 + N + C) * a := by
        gcongr
        exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hC)
  · have hlam : lam ≤ C * a := (le_add_of_nonneg_right hr).trans hsum
    have hloop : S.loopNumber K ≤ a := S.loopNumber_le_cauchyRate hρ K
    calc
      d ≤ C * (S.loopNumber K + lam) := hd
      _ ≤ C * (a + C * a) := by gcongr
      _ = C * (1 + C) * a := by rw [mul_assoc, one_add_mul]
      _ ≤ C * (1 + N + C) * a := by
        gcongr
        exact le_add_of_nonneg_right hN
      _ ≤ (1 + b) * (C * (1 + N + C) * a) :=
        le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hb)
  · have hr' : r ≤ C * (1 + N + C) * a := by
      refine ((le_add_of_nonneg_left hl).trans hsum).trans ?_
      have h₁ : (1 : ℝ) ≤ 1 + N + C :=
        (le_add_of_nonneg_right hN).trans (le_add_of_nonneg_right hC)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC h₁) ha
    have hm := add_le_add (A.mass_le_totalMass A.trivialTerm) (B.mass_le_totalMass B.trivialTerm)
    have hσ := hs.trans (mul_le_mul_of_nonneg_left hm hr)
    refine (mul_le_mul_of_nonneg_left hσ hβ₀).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfactor hr')
      (add_nonneg A.totalMass_nonneg B.totalMass_nonneg)

end CoreLean.WilsonLoop.StoppingTerms
