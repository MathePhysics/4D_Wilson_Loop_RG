module

public import CoreLean.WilsonLoop.Proof.HistoryPairRates
import CoreLean.WilsonLoop.Core.ComponentFactor
import CoreLean.WilsonLoop.Proof.ComparisonStrip
import CoreLean.WilsonLoop.Proof.StoppedLayers

/-!
# The exponents of two runs at the stopping order, from costs per determining point

The proof of Supplement `prop:two-run-stopping` charges most of the difference of the two real
exponents to the determining points of the label, layer by layer. In a young term the layers of
low order are empty, so a cost which decays geometrically in the distance from the order
`l = K - H` is exponentially small in `H` at every layer which occurs. The number of determining
points is at most `N_q⁴ + P`, and the sum has the rate of `eq:stopped-density`.

## Main statements

* `ComparisonScales.eventually_four_mul_le_intervalLength` gives the order conditions for each
  fixed stopping offset `j` and all sufficiently large cutoffs.
* `ComparisonScales.stoppedDensityRate_le_cauchyRate`: this rate is at most the sequence of [WL]
  `eq:cauchy-sequence`.
* `StoppingTerms.ComponentHistory.le_of_layer_nonempty`: a nonempty layer `i` of a young term
  satisfies `H ≤ 2 (i - l + j + 1)`, where the run stops at the order `n = K - j`.
* `StoppingTerms.ComponentHistory.abs_sub_le_stoppedDensityRate`: the bound of
  `eq:stopped-density` for two real numbers, from a cost per determining point of each layer and a
  bound of the remaining difference.

## Implementation notes

The last theorem is about two real numbers `A` and `B`. In the application they are the values, at
one point of the common support, of the real exponents of the two runs relative to the constants
of their trivial terms, with the tests left outside. The two estimates of the contributions are
hypotheses, and nothing here identifies `A` and `B` with the exponents of the densities.

The length `H` is that of the cutoff `K`, whereas the orders of the label end at `n = K - j`. The
condition `4 (j + 1) ≤ H` holds for all large `K` when `j` is fixed
(`ComparisonScales.eventually_four_mul_le_intervalLength`).

## References

* Supplement `def:close-densities`, `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:young-old`, `thm:lf-comparison`, `eq:lf-comparison`, `eq:cauchy-sequence`.
-/

@[expose] public section

noncomputable section

open Finset Filter

namespace CoreLean.WilsonLoop

/-! ### The rate -/

namespace ComparisonScales

variable (S : ComparisonScales)

/-- For the orders in Supplement `prop:two-run-stopping`, the interval length `H` of
`def:close-densities` eventually covers four times the fixed offset `j + 1`, and the
stopping order `n = K - j` and comparison order `l = K - H` both exist. -/
theorem eventually_four_mul_le_intervalLength (j : ℕ) :
    ∀ᶠ K in atTop, 4 * (j + 1) ≤ S.intervalLength K ∧
      ∃ n l : ℕ, n + j = K ∧ l + S.intervalLength K = K := by
  filter_upwards [S.tendsto_intervalLength.eventually_ge_atTop (4 * (j + 1))] with K hK
  have := S.eight_mul_intervalLength_le K
  exact ⟨hK, K - j, K - S.intervalLength K, by omega, by omega⟩

/-- The rate of Supplement `eq:stopped-density` is nonnegative. -/
theorem stoppedDensityRate_nonneg (c : ℝ) (K : ℕ) : 0 ≤ S.stoppedDensityRate c K := by
  have := S.comparisonRate_nonneg K
  unfold stoppedDensityRate
  positivity

/-- The rate of Supplement `eq:stopped-density` is at most the sequence of [WL]
`eq:cauchy-sequence`. -/
theorem stoppedDensityRate_le_cauchyRate {c ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    S.stoppedDensityRate c K ≤ S.cauchyRate c ρ K :=
  S.densityRate_le_cauchyRate hρ K

/-- The cost of one determining point in Supplement `prop:two-run-stopping`. At a distance
`d ≥ H / 4` from the order `l = K - H`, the geometric tail `e^{-4cd}`, the powers of the couplings
and the late cost `w` are together at most the rate of `eq:stopped-density`. -/
theorem pointCost_le_stoppedDensityRate {c : ℝ} (hc : 0 ≤ c) {K d : ℕ}
    (hd : S.intervalLength K ≤ 4 * d) :
    Real.exp (-(4 * c) * d) + (S.intervalLength K : ℝ) ^ (2 - S.aStar) + S.comparisonRate K ≤
      S.stoppedDensityRate c K := by
  have hd' : (S.intervalLength K : ℝ) ≤ 4 * d := mod_cast hd
  have hexp : -(4 * c) * d ≤ -(c * S.intervalLength K) := by
    linarith [mul_le_mul_of_nonneg_left hd' hc]
  exact add_le_add (add_le_add (Real.exp_le_exp.2 hexp) le_rfl)
    (le_mul_of_one_le_left (S.comparisonRate_nonneg K) (by simp))

end ComparisonScales

/-! ### The layers of a young term -/

namespace StoppingTerms.ComponentHistory

variable {W : ℂ} {L n : ℕ} {T : StoppingTerms W L n} (R : T.ComponentHistory)
  (S : ComparisonScales) {K j l : ℕ} {k : T.expansion.Index}

/-- The least layer in the proof of Supplement `prop:two-run-stopping`. Let the run stop at the
order `n = K - j`, let `l = K - H` and let the term be young at the depth `⌊H/2⌋` of [WL]
`eq:young-old`. Its domains are full below the order `n - ⌊H/2⌋`, and the determining points of
the layer `i` lie outside the domain of order `i + 1`. Hence `H ≤ 2 (i - l + j + 1)` if the layer
`i` is not empty. -/
theorem le_of_layer_nonempty (hK : n + j = K) (hl : l + S.intervalLength K = K)
    (hy : R.IsYoung (n - S.youngDepth K) k) {i : ℕ} (hi : i ≤ n)
    (hne : ((T.label k).toDomainSeq.layer i (hi.trans (T.label k).ord_le)).Nonempty) :
    S.intervalLength K ≤ 2 * (i - l + j + 1) := by
  have hm : S.youngDepth K = S.intervalLength K / 2 := rfl
  have hle : n - S.youngDepth K ≤ i + 1 := by
    by_contra! hlt
    obtain ⟨z, hz⟩ := hne
    have hz' := (mem_sdiff.1 ((T.label k).toDomainSeq.mem_layer.1 hz)).2
    rw [(T.label k).toDomainSeq_Ω, hy.Ω_eq_univ hlt (by omega)] at hz'
    exact hz' (mem_univ _)
  omega

/-- **The bound of Supplement `eq:stopped-density` from costs per determining point.** Let the run
stop at the order `n = K - j` with `4 (j + 1) ≤ H`, let `l = K - H` and let the term `k` be young
at the depth `⌊H/2⌋` of [WL] `eq:young-old`. Below, `P` is `R.totalVolume k` and `N_q` is the side
of the torus in cells at the order `n`. For real numbers `A` and `B`, assumed here are two
estimates which are expected from the proof of `prop:two-run-stopping`:

* `hu`: the contribution `u i` of the layer `i` costs at most
  `C (e^{-4c (i - l)} + H^{2 - a_*} + w)` per determining point, with the truncated difference
  `i - l` (the centred sums through `l`, and the second family and the operation terms after `l`);
* `hrest`: the rest of the difference is at most `C (N_q⁴ + P) (1 + H) w` (the action, the first
  family after `l`, the projection, the constants, the boundary terms and the measures).

Then `|B - A| ≤ 2 C (N_q⁴ + P) (e^{-cH} + H^{2 - a_*} + (1 + H) w)`. -/
theorem abs_sub_le_stoppedDensityRate (hK : n + j = K) (hl : l + S.intervalLength K = K)
    (hj : 4 * (j + 1) ≤ S.intervalLength K) (hy : R.IsYoung (n - S.youngDepth K) k)
    {c C A B : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) (u : Fin (n + 1) → ℝ)
    (hu : ∀ i : Fin (n + 1), |u i| ≤ C *
      (#((T.label k).toDomainSeq.layer i
        ((Nat.le_of_lt_succ i.isLt).trans (T.label k).ord_le)) : ℝ) *
      (Real.exp (-(4 * c) * (i.val - l : ℕ)) +
        (S.intervalLength K : ℝ) ^ (2 - S.aStar) + S.comparisonRate K))
    (hrest : |B - A - ∑ i, u i| ≤ C *
      ((T.cubeSystem.cellNum n : ℝ) ^ 4 + R.totalVolume k) *
      ((1 + S.intervalLength K) * S.comparisonRate K)) :
    |B - A| ≤ 2 * C * ((T.cubeSystem.cellNum n : ℝ) ^ 4 + R.totalVolume k) *
      S.stoppedDensityRate c K := by
  set V : ℝ := (T.cubeSystem.cellNum n : ℝ) ^ 4 + R.totalVolume k
  set r := S.stoppedDensityRate c K
  have hr₀ : 0 ≤ r := S.stoppedDensityRate_nonneg c K
  have hV : 0 ≤ V := add_nonneg (by positivity) (R.totalVolume_nonneg k)
  -- one layer: an empty layer costs nothing, the others are far above the order `l`
  have hlayer : ∀ i : Fin (n + 1), |u i| ≤ C * r *
      (#((T.label k).toDomainSeq.layer i
        ((Nat.le_of_lt_succ i.isLt).trans (T.label k).ord_le)) : ℝ) := fun i ↦ by
    refine (hu i).trans ?_
    rcases ((T.label k).toDomainSeq.layer i
      ((Nat.le_of_lt_succ i.isLt).trans (T.label k).ord_le)).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hH := R.le_of_layer_nonempty S hK hl hy (Nat.le_of_lt_succ i.isLt) h
      rw [mul_right_comm C r]
      exact mul_le_mul_of_nonneg_left
        (S.pointCost_le_stoppedDensityRate hc (by omega)) (by positivity)
  have hsum : |∑ i, u i| ≤ C * r * V :=
    calc |∑ i, u i| ≤ ∑ i, |u i| := abs_sum_le_sum_abs _ _
      _ ≤ _ := sum_le_sum fun i _ ↦ hlayer i
      _ = _ := (mul_sum _ _ _).symm
      _ ≤ C * r * V :=
        mul_le_mul_of_nonneg_left (R.sum_card_layer_le_totalVolume k) (mul_nonneg hC hr₀)
  have hw : (1 + S.intervalLength K) * S.comparisonRate K ≤ r :=
    le_add_of_nonneg_left (by positivity)
  calc |B - A| = |(B - A - ∑ i, u i) + ∑ i, u i| := by rw [sub_add_cancel]
    _ ≤ |B - A - ∑ i, u i| + |∑ i, u i| := abs_add_le _ _
    _ ≤ C * V * r + C * r * V :=
      add_le_add (hrest.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hC hV))) hsum
    _ = 2 * C * V * r := by ring

end StoppingTerms.ComponentHistory

end CoreLean.WilsonLoop
