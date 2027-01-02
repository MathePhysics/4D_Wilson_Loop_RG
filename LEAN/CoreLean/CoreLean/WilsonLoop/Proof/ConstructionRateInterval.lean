module

public import CoreLean.WilsonLoop.Proof.ConstantThresholds

/-!
# Decay rates for a given block exponent — [WL] `app:constants`, stage 3

## Main statement

`WLThresholds.exists_rate_interval` gives an interval of decay rates for which the block
size `M = L^m` meets its threshold. Both lower bounds on the rate hold throughout the
interval. This lets the construction impose these conditions before choosing the rate
of a particular run.

## Implementation notes

By `WLThresholds.exists_m_le` we can bound the required exponent by `c (1 + log κ)`
with `c ≥ 1`. Taking `s = 1 / (2c)` makes this at most `c + m / 2` whenever
`1 ≤ κ ≤ exp (s m)`. The estimate applies pointwise in the rate, so the threshold
function need not be monotone.

## References

* [WL] `app:constants` and `app:conditions`, stage 3, and `def:construction`.
* Supplement `sec:age-weights`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

/-- For the polynomial block choice of [WL] `app:conditions`, stage 3, there is a positive
`s` such that for all large block exponents `m`, every rate between `m log L` and `exp (s m)`
meets the explicit minimum and the rate threshold of `Θ`, and its required block exponent
is at most `m`. -/
theorem WLThresholds.exists_rate_interval (Θ : WLThresholds) {L : ℕ} (hL : 2 ≤ L) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ m : ℕ in atTop, ∀ κ : ℝ,
      m * Real.log L ≤ κ → κ ≤ Real.exp (s * m) →
      wlMinRate ≤ κ ∧ Θ.κ ≤ κ ∧ Θ.m κ ≤ m := by
  obtain ⟨c₀, hc₀⟩ := Θ.exists_m_le
  let c := max 1 c₀
  have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
  let s := 1 / (2 * c)
  have hcs : c * s = 1 / 2 := by
    dsimp [s]
    field_simp
  refine ⟨s, by positivity, ?_⟩
  have hlogL : 0 < Real.log L := Real.log_pos (Nat.one_lt_cast.mpr hL)
  have hnat : Tendsto (fun m : ℕ ↦ (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually (eventually_ge_atTop (2 * c)),
    (hnat.atTop_mul_const hlogL).eventually (eventually_ge_atTop (max 1 (max wlMinRate Θ.κ)))]
    with m hm hmin
  intro κ hlo hhi
  obtain ⟨hκ, hrates⟩ := max_le_iff.mp (hmin.trans hlo)
  obtain ⟨hwl, hΘ⟩ := max_le_iff.mp hrates
  refine ⟨hwl, hΘ, (Nat.cast_le (α := ℝ)).mp ?_⟩
  have hlog : Real.log κ ≤ s * m := by
    simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le hκ) hhi
  calc
    (Θ.m κ : ℝ) ≤ c₀ * (1 + Real.log κ) := hc₀ κ hκ
    _ ≤ c * (1 + s * m) :=
      mul_le_mul (le_max_right _ _) (add_le_add le_rfl hlog)
        (add_nonneg zero_le_one (Real.log_nonneg hκ)) hc.le
    _ = c + m / 2 := by
      rw [mul_add, mul_one, ← mul_assoc, hcs]
      ring
    _ ≤ m := by linarith only [hm]

end CoreLean.WilsonLoop
