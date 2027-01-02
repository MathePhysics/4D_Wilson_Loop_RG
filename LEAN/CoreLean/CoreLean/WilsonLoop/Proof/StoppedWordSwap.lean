module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ExpMulAddSub
public import CoreLean.WilsonLoop.Proof.PhysicalQuotient
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates

/-!
# Restoring the constant exponent of a stopped word

In [WL] `sec:cauchy-proof` the two numerators first use the constant exponent of run A.
Equation `eq:constant-swap` restores the exponent of run B at the quotient. Here we restore
it on each word on the common support, so the pair estimate compares the actual words.

## Main statements

* `ComparisonScales.eventually_norm_sub_le_of_constSwap` bounds the additional cost by
  increasing the coefficient of the word estimate from `C` to `C + 2 D b`.
* `ComparisonScales.eventually_norm_sub_le_of_leadingWordRate` absorbs the leading word
  rate at `K - j` into the geometric term of [WL] `eq:cauchy-sequence`.

## Implementation notes

For `z = E_const^B - E_const^A`, the word of run B with the exponent of A is `exp (-z) * B`.
We apply `Complex.norm_sub_le_norm_exp_neg_mul_sub_add` and the individual bound on `B` without
dividing by a word or by the history weight `F`. On a young pair, `P` is the total volume by
descent and `F` the history weight. The trivial pair uses `P = 0` and `F = 1`.

## References

* Supplement `prop:dressed-loops-two-runs`, `eq:loop-numbers`.
* [WL] `lem:term-bound`, `eq:leading-word-difference`, `sec:cauchy-proof`,
  `eq:cauchy-sequence`, `eq:constant-swap`.
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ComparisonScales

@[deprecated (since := "2027-01-01")]
alias norm_sub_le_of_constSwap := Complex.norm_sub_le_norm_exp_neg_mul_sub_add

/-- Restore the second exponent of [WL] `eq:constant-swap` on individual words, for any
nonnegative error `lam`. The bounds on the exponent difference and on the difference with
a common exponent are assumed here (expected from Supplement `prop:dressed-loops-two-runs`
with `eq:loop-numbers`). The individual bound on `B` is assumed here (expected from [WL]
`lem:term-bound`). -/
theorem eventually_norm_sub_le_of_constSwap (S : ComparisonScales) (C : ℝ) {D b : ℝ}
    (hD : 0 ≤ D) (hb : 0 ≤ b) :
    ∀ᶠ K : ℕ in atTop, ∀ (z A B : ℂ) (P F lam : ℝ), 0 ≤ P → 0 ≤ F → 0 ≤ lam →
      ‖z‖ ≤ D * S.loopNumber K → ‖B‖ ≤ b * F →
      ‖Complex.exp (-z) * B - A‖ ≤ C * (1 + P) * F * (S.loopNumber K + lam) →
      ‖B - A‖ ≤ (C + 2 * D * b) * (1 + P) * F * (S.loopNumber K + lam) := by
  have hlim : Tendsto (fun K ↦ D * S.loopNumber K) atTop (𝓝 0) := by
    simpa only [mul_zero] using S.summable_loopNumber.tendsto_atTop_zero.const_mul D
  filter_upwards [hlim.eventually_le_const one_pos] with K hK
  intro z A B P F lam hP hF hlam hz hB hcommon
  have hx := S.loopNumber_nonneg K
  have hswap : 2 * ‖z‖ * ‖B‖ ≤ 2 * D * b * (1 + P) * F * (S.loopNumber K + lam) := by
    calc
      _ ≤ 2 * (D * S.loopNumber K) * (b * F) := by gcongr
      _ = 2 * D * b * 1 * F * S.loopNumber K := by ring
      _ ≤ _ := by
        gcongr
        · exact le_add_of_nonneg_right hP
        · exact le_add_of_nonneg_right hlam
  refine (Complex.norm_sub_le_norm_exp_neg_mul_sub_add (hz.trans hK) A B).trans
    ((add_le_add hcommon hswap).trans_eq ?_)
  ring

/-- Restore the second exponent with `lam` from [WL] `eq:leading-word-difference` at `K - j`.
The coefficient is uniform in `K` for every `ρ ≥ L ^ (-κ)`, allowing the common ratio
`L ^ (-min κ σ)` of the leading word and stopping shell in `eq:cauchy-sequence`.

The exponent difference and common-exponent word bounds are assumed here (expected from
Supplement `prop:dressed-loops-two-runs`), as is the individual bound on `B` (expected
from [WL] `lem:term-bound`). -/
theorem eventually_norm_sub_le_of_leadingWordRate (S : ComparisonScales)
    {m n : ℕ} {G : GaugeGroup m} (E : Ensemble n G)
    {C D b c ε κ L ρ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hκ : 0 ≤ κ) (hL : 1 ≤ L) (hρ : L ^ (-κ) ≤ ρ)
    (r j : ℕ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ K : ℕ in atTop, ∀ (z A B : ℂ) (P F : ℝ), 0 ≤ P → 0 ≤ F →
      ‖z‖ ≤ D * S.loopNumber K → ‖B‖ ≤ b * F →
      ‖Complex.exp (-z) * B - A‖ ≤ C * (1 + P) * F *
        (S.loopNumber K + E.leadingWordRate c ε κ r L (K - j)) →
      ‖B - A‖ ≤ U * (1 + P) * F * (S.loopNumber K + ρ ^ K) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hbase := Real.rpow_nonneg hL₀ (-κ)
  have hρ₀ := hbase.trans hρ
  have hcoeff := E.leadingWordCoeff_nonneg hc hε r
  let a := E.leadingWordCoeff c ε r * L ^ (κ * j)
  have ha : 0 ≤ a := mul_nonneg hcoeff (Real.rpow_nonneg hL₀ _)
  refine ⟨(C + 2 * D * b) * (1 + a), by positivity, ?_⟩
  filter_upwards [S.eventually_norm_sub_le_of_constSwap C hD hb] with K hswap
  intro z A B P F hP hF hz hB hcommon
  have hlam : 0 ≤ E.leadingWordRate c ε κ r L (K - j) := by
    rw [E.leadingWordRate_eq]
    exact mul_nonneg hcoeff (Real.rpow_nonneg hL₀ _)
  have hgeo : E.leadingWordRate c ε κ r L (K - j) ≤ a * ρ ^ K :=
    (E.leadingWordRate_le hc hε hκ hL r j K).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase hρ K) ha)
  have hrate : S.loopNumber K + E.leadingWordRate c ε κ r L (K - j) ≤
      (1 + a) * (S.loopNumber K + ρ ^ K) := by
    rw [add_mul, one_mul]
    exact add_le_add (le_add_of_nonneg_right (pow_nonneg hρ₀ K))
      (hgeo.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (S.loopNumber_nonneg K)) ha))
  refine (hswap z A B P F _ hP hF hlam hz hB hcommon).trans ?_
  exact (mul_le_mul_of_nonneg_left hrate (by positivity)).trans_eq (by ring)

end CoreLean.WilsonLoop.ComparisonScales
