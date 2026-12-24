module

public import CoreLean.WilsonLoop.Proof.Tube

@[expose] public section

/-!
# The thresholds of two scales of a tube

A threshold of a tube is `τ_j = τ(ĝ_j)` with `τ(g) = c g (log g⁻²)^p` ([WL]
`def:tube-parameters`).  Part (i) of [WL] `lem:tube-thresholds`, the comparison with the
threshold at the running coupling, is `CoreLean.WilsonLoop.Tube.threshold_le` and
`CoreLean.WilsonLoop.Tube.le_threshold`.  This file proves part (ii)
(`eq:tube-two-eight`), which compares the thresholds of two scales `m < n ≤ K`:

`τ_n ≤ (1 + β₀) (n - m)^{1/2} τ_m` and
`τ_m ≤ (1 + ĝ_n² b' (n - m))^{β₀} τ_n ≤ (1 + β₀) (n - m)^{β₀} τ_n`.

As elsewhere a scale is given by the number of steps between it and the unit scale: `a` for the
scale `n`, and `a + s` for the scale `m`, with `s = n - m ≥ 1`.  The constant `c > 0` of the
threshold is a common factor and is omitted.

## Main definitions

* `CoreLean.WilsonLoop.Tube.threshold`: `ĝ (log ĝ⁻²)^p`.

## Main results

* `CoreLean.WilsonLoop.Tube.threshold_le_mul_sqrt`,
  `CoreLean.WilsonLoop.Tube.threshold_add_le`,
  `CoreLean.WilsonLoop.Tube.one_add_rpow_le`: the three inequalities of
  [WL] `eq:tube-two-eight`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠)

/-- The threshold `ĝ (log ĝ⁻²)^p` of the scale `n` steps below the unit scale, without its
constant ([WL] `def:tube-parameters`). -/
def threshold (p : ℝ) (n : ℕ) : ℝ := T.ref n * Real.log (T.upper n) ^ p

/-- `b' ≤ β₀ u`: the bound `ĝ_n² b' ≤ b^* γ² ≤ β₀` of the proof of [WL]
`lem:tube-couplings`(iii). -/
theorem b'_le_mul_upper (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (n : ℕ) :
    T.b' ≤ 𝔠.β₀ * T.upper n := by
  have h := b'_add_CW_le (T := T) (n := n) hγ (T.lower_le_upper n)
  linarith [T.CW_nonneg]

/-- `1 ≤ u` if `γ ≤ 1`. -/
theorem one_le_upper (hγ1 : 𝔠.γ ≤ 1) (n : ℕ) : 1 ≤ T.upper n :=
  (one_le_zpow_of_nonpos₀ (n := -2) 𝔠.γ_pos hγ1 (by norm_num)).trans
    ((T.gamma_le_lower n).trans (T.lower_le_upper n))

/-- **[WL] `lem:tube-thresholds`(ii)**, the first inequality of `eq:tube-two-eight`:
`τ_n ≤ (1 + β₀) (n - m)^{1/2} τ_m` for `m < n`, with `s = n - m`. -/
theorem threshold_le_mul_sqrt (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (hγ1 : 𝔠.γ ≤ 1) {p : ℝ}
    (hp : 0 ≤ p) (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    T.threshold p a ≤ (1 + 𝔠.β₀) * √s * T.threshold p (a + s) := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hβ := 𝔠.β₀_pos
  have hua := T.upper_pos a
  have hus := T.upper_pos (a + s)
  -- `u_m ≤ (1 + β₀)² (n - m) u_n`
  have h1 : T.upper (a + s) ≤ ((1 + 𝔠.β₀) * √s) ^ 2 * T.upper a := by
    rw [mul_pow, Real.sq_sqrt (by linarith), T.upper_add]
    have h2 := mul_le_mul_of_nonneg_right (T.b'_le_mul_upper hγ a) (by linarith : (0 : ℝ) ≤ s)
    nlinarith [mul_pos hβ hua, mul_pos (mul_pos hβ hβ) hua]
  have hc : 0 ≤ (1 + 𝔠.β₀) * √s := by positivity
  -- `ĝ_n ≤ (1 + β₀) (n - m)^{1/2} ĝ_m`
  have h3 : T.ref a ≤ (1 + 𝔠.β₀) * √s * T.ref (a + s) := by
    unfold ref
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hus),
      inv_mul_le_iff₀ (Real.sqrt_pos.2 hua)]
    calc √(T.upper (a + s)) ≤ √(((1 + 𝔠.β₀) * √s) ^ 2 * T.upper a) := Real.sqrt_le_sqrt h1
      _ = √(T.upper a) * ((1 + 𝔠.β₀) * √s) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc, mul_comm]
  have h4 : Real.log (T.upper a) ^ p ≤ Real.log (T.upper (a + s)) ^ p :=
    Real.rpow_le_rpow (Real.log_nonneg (T.one_le_upper hγ1 a))
      (Real.log_le_log hua (T.upper_mono (Nat.le_add_right a s))) hp
  unfold threshold
  calc T.ref a * Real.log (T.upper a) ^ p
      ≤ ((1 + 𝔠.β₀) * √s * T.ref (a + s)) * Real.log (T.upper (a + s)) ^ p :=
        mul_le_mul h3 h4 (Real.rpow_nonneg (Real.log_nonneg (T.one_le_upper hγ1 a)) _)
          (mul_nonneg hc (inv_nonneg.2 (Real.sqrt_nonneg _)))
    _ = (1 + 𝔠.β₀) * √s * (T.ref (a + s) * Real.log (T.upper (a + s)) ^ p) := mul_assoc _ _ _

/-- **[WL] `lem:tube-thresholds`(ii)**, the second inequality of `eq:tube-two-eight`:
`τ_m ≤ (1 + ĝ_n² b' (n - m))^{β₀} τ_n` for `m < n` and `p ∈ [0, p^*]`, with `s = n - m`, if
`log γ⁻² ≥ p^* / β₀`. -/
theorem threshold_add_le {pstar p : ℝ} (hlog : pstar / 𝔠.β₀ ≤ Real.log (𝔠.γ ^ (-2 : ℤ)))
    (hp : 0 ≤ p) (hp' : p ≤ pstar) (hpos : 0 < pstar) (a s : ℕ) :
    T.threshold p (a + s) ≤ (1 + T.b' * s / T.upper a) ^ 𝔠.β₀ * T.threshold p a := by
  have hua := T.upper_pos a
  have hus := T.upper_pos (a + s)
  have hy : 0 ≤ T.b' * s / T.upper a :=
    div_nonneg (mul_nonneg T.b'_pos.le s.cast_nonneg) hua.le
  have hγlog : pstar ≤ 𝔠.β₀ * Real.log (𝔠.γ ^ (-2 : ℤ)) := by
    have := (div_le_iff₀ 𝔠.β₀_pos).1 hlog
    linarith
  have hlogle : Real.log (𝔠.γ ^ (-2 : ℤ)) ≤ Real.log (T.upper a) :=
    Real.log_le_log 𝔠.gamma_zpow_pos ((T.gamma_le_lower a).trans (T.lower_le_upper a))
  have hlam : 0 < Real.log (T.upper a) := by nlinarith [𝔠.β₀_pos]
  have hmono : Real.log (T.upper a) ≤ Real.log (T.upper (a + s)) :=
    Real.log_le_log hua (T.upper_mono (Nat.le_add_right a s))
  have hsplit : Real.log (T.upper (a + s)) =
      Real.log (T.upper a) + Real.log (1 + T.b' * s / T.upper a) := by
    rw [← Real.log_mul hua.ne' (by linarith), T.upper_add]
    congr 1
    field_simp
  have hpow := rpow_le_of_le_add_log (e := 𝔠.β₀) hlam (hlam.le.trans hmono)
    (by linarith) hsplit.le hp
    (hp'.trans (hγlog.trans (mul_le_mul_of_nonneg_left hlogle 𝔠.β₀_pos.le)))
  -- `ĝ_m ≤ ĝ_n`
  have href : T.ref (a + s) ≤ T.ref a :=
    inv_anti₀ (Real.sqrt_pos.2 hua)
      (Real.sqrt_le_sqrt (T.upper_mono (Nat.le_add_right a s)))
  unfold threshold
  calc T.ref (a + s) * Real.log (T.upper (a + s)) ^ p
      ≤ T.ref a * ((1 + T.b' * s / T.upper a) ^ 𝔠.β₀ * Real.log (T.upper a) ^ p) :=
        mul_le_mul href hpow (Real.rpow_nonneg (hlam.le.trans hmono) _)
          (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ = (1 + T.b' * s / T.upper a) ^ 𝔠.β₀ * (T.ref a * Real.log (T.upper a) ^ p) := by ring

/-- **[WL] `lem:tube-thresholds`(ii)**, the last step of `eq:tube-two-eight`:
`(1 + ĝ_n² b' (n - m))^{β₀} ≤ (1 + β₀) (n - m)^{β₀}` for `m < n`, with `s = n - m`. -/
theorem one_add_rpow_le (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (1 + T.b' * s / T.upper a) ^ 𝔠.β₀ ≤ (1 + 𝔠.β₀) * (s : ℝ) ^ 𝔠.β₀ := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hβ := 𝔠.β₀_pos
  have hua := T.upper_pos a
  have hy : T.b' / T.upper a ≤ 𝔠.β₀ := (div_le_iff₀ hua).2 (T.b'_le_mul_upper hγ a)
  have hy0 : 0 ≤ T.b' / T.upper a := div_nonneg T.b'_pos.le hua.le
  have h1 : 1 + T.b' * s / T.upper a ≤ (1 + 𝔠.β₀) * s := by
    have e : T.b' * s / T.upper a = T.b' / T.upper a * s := by ring
    rw [e]
    nlinarith
  calc (1 + T.b' * s / T.upper a) ^ 𝔠.β₀
      ≤ ((1 + 𝔠.β₀) * s) ^ 𝔠.β₀ :=
        Real.rpow_le_rpow
          (by have := div_nonneg (mul_nonneg T.b'_pos.le s.cast_nonneg) hua.le; linarith)
          h1 hβ.le
    _ = (1 + 𝔠.β₀) ^ 𝔠.β₀ * (s : ℝ) ^ 𝔠.β₀ := Real.mul_rpow (by linarith) (by linarith)
    _ ≤ (1 + 𝔠.β₀) ^ (1 : ℝ) * (s : ℝ) ^ 𝔠.β₀ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by linarith) 𝔠.β₀_le_one)
          (Real.rpow_nonneg (by linarith) _)
    _ = (1 + 𝔠.β₀) * (s : ℝ) ^ 𝔠.β₀ := by rw [Real.rpow_one]

end Tube

end WilsonLoop

end CoreLean
