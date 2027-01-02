module

public import CoreLean.WilsonLoop.Proof.ComparisonDecay
public import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# Late first-family terms in the stopped density

## Main statement

`ComparisonScales.eventually_sum_late_first_le` sums the first-family contribution for
`l < j ≤ n` in Supplement `prop:two-run-stopping`, including the cost of passing from
the projected field to the actual field. The bound is uniform in the stopping order
`n ≤ K`, the volume and the constants in the individual estimates.

## Implementation notes

Write `H = S.intervalLength K`, `l = K - H` and `w = S.comparisonRate K`. At each late
order the weight costs at most `2w`. The mesh error and the projection loss with the full
cell count each cost at most `w`. The bare geometric estimate for the mesh works for
every logarithmic power in `eq:comparison-scales`.

In the application take `V = N_q^4 + P` with `N_q` from [WL] `eq:stopping-sites`. Take
`t < 1` at least as large as both the geometric base of the comparison weight and the
reciprocal block factor. The reference couplings satisfy the required upper bound by
`ParameterConstants.TubeSetting.ref_lt_one`.

For the per-order estimate, `Label.IsNested.layer_term_le` at `q = 1` bounds the
determining points and the collar together at each layer. The sum over layers is
bounded by `V` in `StoppingTerms.ComponentHistory.sum_card_layer_le_totalVolume`.
For the projection loss, the fourth power of the site count in
`ParameterConstants.TubeSetting.cellNum_eq_cellNum_mul_pow` gives the factor
`N_q^4 L^(4 (n - j))`.

## References

Supplement `eq:comparison-scales`, `lem:young-constants`, `prop:two-run-stopping`,
`eq:stopped-density` and [WL] `eq:stopping-sites`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter Finset

variable (S : ComparisonScales)

/-- The scalar bound at a late order in Supplement `prop:two-run-stopping`. Even with
the full cell count, the projection loss costs at most one copy of the rate in
`eq:comparison-scales` whenever the lag is at most the interval length. -/
private theorem eventually_late_first_le {t c L : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hc : 0 < c) (hL : 1 ≤ L) :
    ∀ᶠ K : ℕ in atTop, ∀ n j : ℕ, K ≤ j + S.intervalLength K → n - j ≤ S.intervalLength K →
      ∀ {G : ℕ → ℝ} {U : ℝ}, 0 ≤ U → G j ≤ 1 →
        U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j + t ^ j +
          L ^ (4 * (n - j)) * Real.exp (-c * K) ≤ (2 * U + 2) * S.comparisonRate K := by
  filter_upwards [S.eventually_logFactor_mul_succ_mul_pow_le_comparisonRate ht ht',
    S.eventually_pow_le_comparisonRate 0 ht ht',
    S.eventually_full_count_le_comparisonRate hc hL 1]
    with K hlog hpow hfull n j hj hlag G U hU hG
  have hH := S.eight_mul_intervalLength_le K
  have hm : comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j ≤
      2 * S.comparisonRate K := by
    rw [comparisonWeight, two_mul]
    exact add_le_add (hlog j (by omega)) (mul_le_of_le_one_left (S.comparisonRate_nonneg K) hG)
  have hmesh := hpow j (by omega)
  have hproj : L ^ (4 * (n - j)) * Real.exp (-c * K) ≤ S.comparisonRate K := by
    specialize hfull n j hlag
    rw [one_mul, mul_assoc] at hfull
    refine le_trans ?_ hfull
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  calc
    _ ≤ U * (2 * S.comparisonRate K) + S.comparisonRate K + S.comparisonRate K :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm hU) hmesh) hproj
    _ = _ := by ring

/-- The late first-family part of Supplement `eq:stopped-density`, summed over `l < j ≤ n`
for `l = K - H`. The bound on `e` is assumed here (expected from `lem:young-constants`).
The per-order bound on `f` is assumed here (expected from the pullback and the Schwarz
estimate for the projected field in `prop:two-run-stopping`). The cutoff precedes all
run data, including the constants `B`, `U` and the volume `V`. -/
theorem eventually_sum_late_first_le {t c L : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (hc : 0 < c) (hL : 1 ≤ L) :
    ∀ᶠ K : ℕ in atTop, ∀ {n l : ℕ}, l + S.intervalLength K = K → n ≤ K →
      ∀ {G e f : ℕ → ℝ} {B U V : ℝ}, 0 ≤ B → 0 ≤ U → 0 ≤ V →
      (∀ j ∈ Ioc l n, G j ≤ 1) →
      (∀ j ∈ Ioc l n, e j ≤ U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j) →
      (∀ j ∈ Ioc l n, |f j| ≤ B * V *
        (e j + t ^ j + L ^ (4 * (n - j)) * Real.exp (-c * K))) →
      |∑ j ∈ Ioc l n, f j| ≤ B * V * (2 * U + 2) *
        ((1 + S.intervalLength K) * S.comparisonRate K) := by
  filter_upwards [S.eventually_late_first_le ht ht' hc hL]
    with K hlate n l hl hn G e f B U V hB hU hV hG he hf
  have hterm (j : ℕ) (hj : j ∈ Ioc l n) :
      |f j| ≤ B * V * ((2 * U + 2) * S.comparisonRate K) := by
    have hlj := (mem_Ioc.mp hj).1
    refine (hf j hj).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB hV))
    refine le_trans ?_ (hlate n j (by omega) (by omega) hU (hG j hj))
    gcongr
    exact he j hj
  have hcard : (#(Ioc l n) : ℝ) ≤ 1 + S.intervalLength K := by
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (show n - l ≤ S.intervalLength K by omega)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hw := S.comparisonRate_nonneg K
  calc
    _ ≤ ∑ j ∈ Ioc l n, |f j| := abs_sum_le_sum_abs _ _
    _ ≤ #(Ioc l n) • (B * V * ((2 * U + 2) * S.comparisonRate K)) :=
      sum_le_card_nsmul _ _ _ hterm
    _ ≤ (1 + S.intervalLength K) * (B * V * ((2 * U + 2) * S.comparisonRate K)) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end CoreLean.WilsonLoop.ComparisonScales
