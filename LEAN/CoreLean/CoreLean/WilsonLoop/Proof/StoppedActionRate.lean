module

public import CoreLean.WilsonLoop.Proof.ComparisonDecay
public import CoreLean.WilsonLoop.Proof.Tube
import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# The action difference at the common order of two runs

## Main statement

`ComparisonScales.eventually_abs_action_sub_le` bounds the action contribution to Supplement
`eq:stopped-density` by a constant times `V (1 + H) w`. In `prop:two-run-stopping`, the common
order is `l = K - H`, the inverse squared couplings are read at `l` in run A and at `l + 1`
in run B, and `V = N_q^4 + P`. The cancellation giving these two action terms and the
estimates on the underlying fields are separate steps.

## Implementation notes

Here `H = S.intervalLength K` and `w = S.comparisonRate K` as in Supplement
`def:close-densities` and `eq:comparison-scales`. The geometric part of the coupling bound
costs at most `w`. The inverse square multiplies an exponentially small difference, so the
linear upper bound `(2 + b) K` suffices. The cutoff is uniform over tubes with `R.b' ≤ b`
and `R.t ≤ K`. The latter condition holds eventually for each fixed target coupling.

## References

Supplement `eq:coupling-backward`, `prop:two-minima`, `prop:two-run-stopping`,
`eq:stopped-density`. [WL] `def:tube`, `eq:tube-couplings`, `eq:tube-window`,
`eq:recursion-solution`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Filter

variable (S : ComparisonScales)

/-- At the common order of Supplement `prop:two-run-stopping`, the factor in [WL]
`eq:recursion-solution` is eventually at most `(1 + H) w`. -/
private theorem eventually_stopped_coupling_le {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ l : ℕ, l + S.intervalLength K = K →
      S.logFactor K * (l + 2) * t ^ (l + 1) + ((K : ℝ) - l) * S.comparisonRate K ≤
        (1 + S.intervalLength K) * S.comparisonRate K := by
  filter_upwards [S.eventually_logFactor_mul_pow_le ht ht' 3 1, eventually_ge_atTop 1]
    with K hK hK₁ l hl
  have hH := S.eight_mul_intervalLength_le K
  have hgeom := hK (l + 1) (by omega)
  rw [Real.rpow_one, mul_comm _ (S.logFactor K)] at hgeom
  have hΛ := S.logFactor_nonneg K
  have hl' : (l : ℝ) + 2 ≤ 3 * K := by exact_mod_cast (by omega : l + 2 ≤ 3 * K)
  have hdist : (K : ℝ) - l = S.intervalLength K := by
    rw [sub_eq_iff_eq_add', ← Nat.cast_add, hl]
  rw [hdist, add_mul, one_mul]
  exact add_le_add (le_trans (by gcongr) hgeom) le_rfl

/-- For the action difference in Supplement `prop:two-run-stopping`, the tube bound of
[WL] `eq:tube-couplings` absorbs the inverse square at any order into the exponential decay. -/
private theorem eventually_history_mul_exp_le {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b) :
    ∀ᶠ K : ℕ in atTop, ∀ {𝔠 : TubeClass} (R : Tube 𝔠) {x : ℕ → ℝ},
      R.t ≤ K → R.b' ≤ b → R.IsHistory K K x →
      ∀ l ≤ K, |x l| * Real.exp (-c * K) ≤ S.comparisonRate K := by
  filter_upwards [S.eventually_exp_intervalLength_sub_mul_le hc 0 1 (2 + b)]
    with K hK 𝔠 R x ht hb' hx l hl
  rw [Real.rpow_one, zero_mul, zero_sub, ← neg_mul] at hK
  have hslope : R.b' * ((K - l : ℕ) : ℝ) ≤ b * K :=
    mul_le_mul hb' (Nat.cast_le.mpr (Nat.sub_le K l)) (Nat.cast_nonneg _) hb
  have hupper : |x l| ≤ (2 + b) * K := by
    rw [abs_of_pos (hx.pos hl)]
    refine (hx.le_upper l hl).trans ?_
    rw [Tube.upper]
    linarith only [ht, R.CW_lt_t_div, R.t_pos, hslope]
  exact (mul_le_mul_of_nonneg_right hupper (Real.exp_pos _).le).trans hK

/-- The action contribution to Supplement `eq:stopped-density` at `l = K - H`.
The bound on the difference of inverse squares is assumed here (expected from [WL]
`eq:recursion-solution` via Supplement `eq:coupling-backward`). The bound on the action
`A'` and the exponential bound on `A' - A` are assumed here (expected from the plaquette
estimate in the proof of `prop:two-run-stopping` and from `prop:two-minima`, respectively).
The threshold precedes the choice of tube, history, actions and nonnegative volume `V`. -/
theorem eventually_abs_action_sub_le {c t b : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (ht' : t < 1) (hb : 0 ≤ b) :
    ∀ᶠ K : ℕ in atTop, ∀ {𝔠 : TubeClass} (R : Tube 𝔠) {x : ℕ → ℝ},
      R.t ≤ K → R.b' ≤ b → R.IsHistory K K x →
      ∀ l : ℕ, l + S.intervalLength K = K →
      ∀ A A' y B C V : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ V →
      |y - x l| ≤ B * (S.logFactor K * (l + 2) * t ^ (l + 1) +
        ((K : ℝ) - l) * S.comparisonRate K) →
      |A'| ≤ C * V → |A' - A| ≤ C * Real.exp (-c * K) * V →
      |y * A' - x l * A| ≤
        (1 + B) * C * V * ((1 + S.intervalLength K) * S.comparisonRate K) := by
  filter_upwards [S.eventually_stopped_coupling_le ht ht', S.eventually_history_mul_exp_le hc hb]
    with K hcoupling hhistory 𝔠 R x hcut hslope hx l hl A A' y B C V hB hC hV hδ hA' hdiff
  set r := (1 + S.intervalLength K) * S.comparisonRate K
  have hw : S.comparisonRate K ≤ r :=
    le_mul_of_one_le_left (S.comparisonRate_nonneg K) (by simp)
  have hy : |y - x l| ≤ B * r :=
    hδ.trans (mul_le_mul_of_nonneg_left (hcoupling l hl) hB)
  have hexp : |x l| * Real.exp (-c * K) ≤ r :=
    (hhistory R hcut hslope hx l (by omega)).trans hw
  calc
    _ ≤ |y * A' - x l * A'| + |x l * A' - x l * A| := abs_sub_le _ _ _
    _ = |y - x l| * |A'| + |x l| * |A' - A| := by
      rw [← sub_mul, ← mul_sub, abs_mul, abs_mul]
    _ ≤ B * r * (C * V) + |x l| * (C * Real.exp (-c * K) * V) :=
      add_le_add (mul_le_mul hy hA' (abs_nonneg _) ((abs_nonneg _).trans hy))
        (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
    _ = B * r * (C * V) + |x l| * Real.exp (-c * K) * (C * V) := by ring
    _ ≤ B * r * (C * V) + r * (C * V) := by gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop.ComparisonScales
