module

public import CoreLean.WilsonLoop.Core.AdmissibleSystem
public import CoreLean.WilsonLoop.Proof.Tube

/-!
# The couplings and the thresholds of two scales of a tube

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

The first of the inequalities is the one of Core `lem:cascade-factor`(i) for a sequence of couplings
with `def:admissible`(ii) (`IsCouplingSequence.couplingThreshold_le_mul_sqrt`), which the couplings
of a history are ([WL] `eq:tube-two-six`).

## Main definitions

* `CoreLean.WilsonLoop.Tube.threshold`: `ĝ (log ĝ⁻²)^p`.

## Main results

* `CoreLean.WilsonLoop.Tube.IsHistory.isCouplingSequence`: the couplings of a history satisfy Core
  `def:admissible`(ii) ([WL] `eq:tube-two-six`).
* `CoreLean.WilsonLoop.Tube.IsHistory.abs_sub_le`: `|g_j⁻² - g_{j+1}⁻²| ≤ b^* + C_W`.
* `CoreLean.WilsonLoop.Tube.couplingThreshold_ref`: the thresholds of an admissible system at the
  reference couplings are `c` times `Tube.threshold`.
* `CoreLean.WilsonLoop.Tube.threshold_le_mul_sqrt`,
  `CoreLean.WilsonLoop.Tube.threshold_add_le`,
  `CoreLean.WilsonLoop.Tube.one_add_rpow_le`: the three inequalities of
  [WL] `eq:tube-two-eight`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Tube

variable {𝔠 : TubeClass} (T : Tube 𝔠)

/-! ### The couplings of a tube -/

/-- The reference couplings are positive. -/
theorem ref_pos (n : ℕ) : 0 < T.ref n :=
  inv_pos.2 (Real.sqrt_pos.2 (T.upper_pos n))

/-- `ĝ⁻² = u`. -/
@[simp]
theorem ref_zpow (n : ℕ) : T.ref n ^ (-2 : ℤ) = T.upper n :=
  inv_sqrt_zpow_neg_two (T.upper_pos n).le

/-- The reference couplings decrease with the number of steps below the unit scale: `ĝ_j`
increases with `j` ([WL] `lem:tube-couplings`(iii)). -/
theorem ref_anti {n n' : ℕ} (h : n ≤ n') : T.ref n' ≤ T.ref n :=
  inv_anti₀ (Real.sqrt_pos.2 (T.upper_pos n)) (Real.sqrt_le_sqrt (T.upper_mono h))

/-- `ĝ ≤ γ` ([WL], the proof of `prop:construction-admissible`). -/
theorem ref_le_gamma (n : ℕ) : T.ref n ≤ 𝔠.γ :=
  coupling_le_gamma (T.lower_le_upper n)

namespace IsHistory

variable {T} {K k : ℕ} {x : ℕ → ℝ}

/-- **The couplings of a history satisfy Core `def:admissible`(ii)** ([WL] `eq:tube-two-six`):
`g_n ≤ (1 + β₀) (n - m)^{1/2} g_m` and `g_m ≤ (1 + β₀) g_n` for `m < n ≤ k`, if
`b^* γ² ≤ β₀ / 2`. -/
theorem isCouplingSequence (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (h : T.IsHistory K k x) :
    IsCouplingSequence 𝔠.β₀ k fun j ↦ (√(x j))⁻¹ where
  le_mul_sqrt_mul m n hmn hn := by
    have hd : (0 : ℝ) ≤ (n : ℝ) - m := by
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn.le
      linarith
    have hβ := 𝔠.β₀_pos
    refine Real.inv_sqrt_le_mul_inv_sqrt (h.pos hn) (h.pos (hmn.le.trans hn))
      (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) ?_
    rw [mul_pow, Real.sq_sqrt hd]
    refine (h.le_mul_sub_mul hγ hmn hn).trans (mul_le_mul_of_nonneg_right ?_ (h.pos hn).le)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hd
  le_mul m n hmn hn := by
    have hβ := 𝔠.β₀_pos
    have hm := h.pos (hmn.le.trans hn)
    refine Real.inv_sqrt_le_mul_inv_sqrt hm (h.pos hn) (by linarith) ?_
    exact (h.le_mul_of_lt hmn hn).trans (mul_le_mul_of_nonneg_right (by nlinarith) hm.le)

/-- **The decrements of a history** ([WL] `prop:construction-admissible`):
`|g_j⁻² - g_{j+1}⁻²| ≤ b^* + C_W` for `j + 1 ≤ k`, by [WL] `eq:tube-window` with `n = m + 1`. -/
theorem abs_sub_le (h : T.IsHistory K k x) {j : ℕ} (hj : j + 1 ≤ k) :
    |((√(x j))⁻¹) ^ (-2 : ℤ) - ((√(x (j + 1)))⁻¹) ^ (-2 : ℤ)| ≤ 𝔠.bUpp + T.CW := by
  rw [h.coupling_zpow (by omega), h.coupling_zpow hj]
  have h1 := h.le_sub j (j + 1) (by omega) hj
  have h2 := h.sub_le j (j + 1) (by omega) hj
  have e : ((j + 1 : ℕ) : ℝ) - j = 1 := by push_cast; ring
  rw [e] at h1 h2
  rw [abs_le]
  constructor <;> linarith [T.b_pos, T.b'_pos, T.b'_le_bUpp, T.CW_nonneg]

end IsHistory

/-! ### The thresholds -/

/-- The threshold `ĝ (log ĝ⁻²)^p` of the scale `n` steps below the unit scale, without its
constant ([WL] `def:tube-parameters`). -/
def threshold (p : ℝ) (n : ℕ) : ℝ := T.ref n * Real.log (T.upper n) ^ p

/-- A threshold `c ĝ (log ĝ⁻²)^p` at a reference coupling of the tube is `c` times
`Tube.threshold`, so that the bounds of [WL] `lem:tube-thresholds` (`Tube.threshold_add_le`,
`Tube.threshold_le_mul_sqrt`) apply to the thresholds and radii of the system. -/
theorem couplingThreshold_ref (c p : ℝ) (n : ℕ) :
    couplingThreshold c p (T.ref n) = c * T.threshold p n := by
  rw [couplingThreshold, ref_zpow, threshold]
  ring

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
`τ_n ≤ (1 + β₀) (n - m)^{1/2} τ_m` for `m < n`, with `s = n - m`
(`IsCouplingSequence.couplingThreshold_le_mul_sqrt` for the upper ends of the window). -/
theorem threshold_le_mul_sqrt (hγ : 𝔠.bUpp * 𝔠.γ ^ 2 ≤ 𝔠.β₀ / 2) (hγ1 : 𝔠.γ ≤ 1) {p : ℝ}
    (hp : 0 ≤ p) (a : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    T.threshold p a ≤ (1 + 𝔠.β₀) * √s * T.threshold p (a + s) := by
  -- the scales `n` and `m` are `a` and `a + s` steps below the unit scale
  have hseq : IsCouplingSequence 𝔠.β₀ (a + s) fun j ↦ T.ref (a + s - j) :=
    (T.isHistory_upper (a + s)).isCouplingSequence hγ
  have h := hseq.couplingThreshold_le_mul_sqrt (c := 1) (p := p) 𝔠.β₀_pos.le zero_le_one hp hs
    (Nat.le_add_left s a) (T.ref_pos _) (T.ref_anti (Nat.sub_le_sub_left s.zero_le (a + s)))
    (by rw [T.ref_zpow]; exact Real.log_nonneg (T.one_le_upper hγ1 _))
  simpa only [couplingThreshold_ref, one_mul, Nat.add_sub_cancel, Nat.sub_zero, Nat.cast_zero,
    sub_zero] using h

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
