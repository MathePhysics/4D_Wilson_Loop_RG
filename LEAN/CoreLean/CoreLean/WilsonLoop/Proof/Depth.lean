import CoreLean.WilsonLoop.Proof.TubeCubes

/-!
# The depth of the `R`-operation

The `R`-operation of a step acts on the components of the large-field region which are small
and old, and the number of steps which "old" refers to is its depth ([WL] Section 3.4).  The
first of the two numbers which define the depth is `N₀(k)`, the smallest positive integer `N₀`
with `L^{N₀ - 1} = R_{k - N₀ + 1}` ([WL] `def:depth`(i)).  This file defines it and proves that
it exists ([WL] `lem:depth`(i)).

As in `CoreLean.WilsonLoop.StoppingData`, a scale is given by the number `n = K - k` of steps
between it and the unit scale, so that `R_{k - N₀ + 1} = R^{[n + N₀ - 1]}`.

## Main definitions

* `CoreLean.WilsonLoop.StoppingData.depthZero`: the number `N₀`.

## Main results

* `CoreLean.WilsonLoop.exists_eq_of_step_le_one`: an integer sequence with steps at most `1`
  takes every value between two of its values.
* `CoreLean.WilsonLoop.StoppingData.exists_depthZero`: `N₀` exists.
* `CoreLean.WilsonLoop.StoppingData.depthZero_spec`: `L^{N₀ - 1} = R^{[n + N₀ - 1]}`.
* `CoreLean.WilsonLoop.StoppingData.two_le_depthZero`: `N₀ ≥ 2`, if the cube sizes are at least
  `L`.
* `CoreLean.WilsonLoop.StoppingData.depthZero_mono`: `N₀(k)` is nonincreasing in `k`.
* `CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le`: `L^{N₀ + 1} ≤ 4 L² (L + 1)² R_k²`
  ([WL] `eq:depth-n-zero-bound`).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- An integer sequence with steps at most `1` takes every value between two of its values
([WL], the proof of `lem:depth`(i)). -/
theorem exists_eq_of_step_le_one (h : ℕ → ℤ) (hstep : ∀ t, h (t + 1) ≤ h t + 1) {a b : ℕ}
    (hab : a ≤ b) {v : ℤ} (ha : h a ≤ v) (hb : v ≤ h b) : ∃ t, a ≤ t ∧ t ≤ b ∧ h t = v := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm ha hb⟩
  | succ b hab ih =>
    by_cases hv : v ≤ h b
    · obtain ⟨t, h1, h2, h3⟩ := ih hv
      exact ⟨t, h1, h2.trans (Nat.le_succ b), h3⟩
    · exact ⟨b + 1, hab.trans (Nat.le_succ b), le_rfl, by have := hstep b; omega⟩

namespace StoppingData

variable {L : ℕ} (D : StoppingData L) (gbar : ℝ)

/-- The number `N₀` of [WL] `def:depth`(i) at the scale `n` steps below the unit scale: the
smallest positive integer `N₀` with `L^{N₀ - 1} = R^{[n + N₀ - 1]}`, that is,
`N₀ - 1 = log_L R^{[n + N₀ - 1]}`. -/
def depthZero (n : ℕ) : ℕ := sInf {N₀ : ℕ | 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1)}

variable {D gbar}

/-- **[WL] `lem:depth`(i)**: the number `N₀` exists.  The function `h(t) = t - log_L R^{[t]}` is
increasing by at most `1` per step, it is at most `n` at `t = n`, and it is unbounded. -/
theorem exists_depthZero (hg : 0 < gbar) (hg1 : gbar < 1) (n : ℕ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1) := by
  -- `h` exceeds `n` somewhere
  obtain ⟨j, hj⟩ := exists_add_qbar_le (D := D) hg hg1.le n
  unfold qbar at hj
  have hjn : n ≤ j + 1 := by omega
  obtain ⟨t, hnt, -, ht⟩ := exists_eq_of_step_le_one
    (fun t ↦ (t : ℤ) - D.cubeExp gbar t) (fun t ↦ by
      have := cubeExp_mono (D := D) hg hg1.le (Nat.le_add_right t 1)
      beta_reduce
      push_cast
      omega) hjn (v := (n : ℤ)) (by beta_reduce; omega) (by beta_reduce; push_cast; omega)
  beta_reduce at ht
  refine ⟨t - n + 1, Nat.succ_pos _, ?_⟩
  have e : n + (t - n + 1) - 1 = t := by omega
  rw [e]
  omega

/-- `N₀` is positive and `N₀ - 1 = log_L R^{[n + N₀ - 1]}`. -/
theorem depthZero_mem (hg : 0 < gbar) (hg1 : gbar < 1) (n : ℕ) :
    0 < D.depthZero gbar n ∧
      D.depthZero gbar n - 1 = D.cubeExp gbar (n + D.depthZero gbar n - 1) :=
  Nat.sInf_mem (s := {N₀ : ℕ | 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1)})
    (exists_depthZero hg hg1 n)

/-- `L^{N₀ - 1} = R^{[n + N₀ - 1]}`, that is, `L^{N₀(k) - 1} = R_{k - N₀(k) + 1}`
([WL] `def:depth`(i)). -/
theorem depthZero_spec (hg : 0 < gbar) (hg1 : gbar < 1) (n : ℕ) :
    L ^ (D.depthZero gbar n - 1) = D.cubeSize gbar (n + D.depthZero gbar n - 1) := by
  rw [cubeSize, ← (depthZero_mem hg hg1 n).2]

/-- `N₀ ≥ 2`, if the cube sizes are at least `L` ([WL] `lem:depth`(i); in [WL] the cube sizes
are at least `(log γ⁻²)^r > 1`). -/
theorem two_le_depthZero (hg : 0 < gbar) (hg1 : gbar < 1)
    (hcube : ∀ t, 1 ≤ D.cubeExp gbar t) (n : ℕ) : 2 ≤ D.depthZero gbar n := by
  have h := depthZero_mem (D := D) hg hg1 n
  have := hcube (n + D.depthZero gbar n - 1)
  omega

/-- **[WL] `lem:depth`(i)**: `N₀(k)` is nonincreasing in `k`, that is, nondecreasing in the
number `n = K - k` of steps below the unit scale.  The function `h(t) = t - log_L R^{[t]}` is
nondecreasing, by [WL] `lem:tube-cubes`(ii). -/
theorem depthZero_mono (hg : 0 < gbar) (hg1 : gbar < 1)
    (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ)) {n n' : ℕ}
    (hnn' : n ≤ n') : D.depthZero gbar n ≤ D.depthZero gbar n' := by
  induction n', hnn' using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih =>
    refine ih.trans ?_
    have h1 := depthZero_mem (D := D) hg hg1 n'
    have h2 := depthZero_mem (D := D) hg hg1 (n' + 1)
    by_contra hcon
    -- `t' = n' + N₀(n' + 1) ≤ t = n' + N₀(n') - 1`, while `h(t') = n' + 1 > n' = h(t)`
    have hle : n' + 1 + D.depthZero gbar (n' + 1) - 1 ≤ n' + D.depthZero gbar n' - 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have h3 := cubeExp_add_le (D := D) hg hg1 hstep
      (n' + 1 + D.depthZero gbar (n' + 1) - 1) d
    rw [← hd] at h3
    omega

/-- `(x + 2)² ≤ 4 L^x` for `L ≥ 3`: the inequality `x + 2 ≤ 2 L^{x/2}` of
[WL] `eq:depth-n-zero`. -/
theorem add_two_sq_le (hL : 3 ≤ L) (x : ℕ) : (x + 2) ^ 2 ≤ 4 * L ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 3 * L ^ x ≤ L ^ (x + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hL
    have h2 : (x + 1 + 2) ^ 2 ≤ 3 * (x + 2) ^ 2 := by
      have e : 3 * (x + 2) ^ 2 = (x + 1 + 2) ^ 2 + (2 * x ^ 2 + 6 * x + 3) := by ring
      omega
    linarith

/-- **[WL] `lem:depth`(ii)**, the bound on `N₀` (`eq:depth-n-zero-bound`):
`L^{N₀ + 1} ≤ 4 L² (L + 1)² R_k²`, for `L ≥ 3`. -/
theorem pow_depthZero_succ_le (hg : 0 < gbar) (hg1 : gbar < 1) (hL : 3 ≤ L) {β₀ : ℝ}
    (hβ0 : 0 ≤ β₀) (hβ1 : β₀ ≤ 1) (hcube : ∀ t, 1 ≤ D.cubeExp gbar t) (n : ℕ)
    (hlog : 1 ≤ Real.log (D.upper gbar n)) (hβ : (D.r : ℝ) ≤ β₀ * Real.log (D.upper gbar n))
    (hsmall : D.b' * L ≤ D.upper gbar n) :
    (L : ℝ) ^ (D.depthZero gbar n + 1) ≤
      4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * (D.cubeSize gbar n : ℝ) ^ 2 := by
  have h2 := two_le_depthZero (D := D) hg hg1 hcube n
  obtain ⟨x, hx⟩ : ∃ x, D.depthZero gbar n = x + 1 := ⟨D.depthZero gbar n - 1, by omega⟩
  have hx1 : 1 ≤ x := by omega
  have hspec := depthZero_spec (D := D) hg hg1 n
  rw [hx, Nat.add_sub_cancel, show n + (x + 1) - 1 = n + x by omega] at hspec
  have hLR : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  -- `L^x = R^{[n + x]} ≤ (L + 1) x^{β₀} R^{[n]} ≤ (L + 1) (x + 2) R^{[n]}`
  have h3 := cubeSize_add_le' (D := D) hg hg1.le hβ0 hβ1 n hx1 hlog hβ hsmall
  rw [← hspec] at h3
  push_cast at h3
  have h4 : (x : ℝ) ^ β₀ ≤ (x : ℝ) + 2 := by
    have := Real.rpow_le_rpow_of_exponent_le hxR hβ1
    rw [Real.rpow_one] at this
    linarith
  have hR : (0 : ℝ) ≤ D.cubeSize gbar n := Nat.cast_nonneg _
  have h5 : (L : ℝ) ^ x ≤ ((L : ℝ) + 1) * ((x : ℝ) + 2) * D.cubeSize gbar n :=
    h3.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4 (by linarith)) hR)
  have h6 : ((x : ℝ) + 2) ^ 2 ≤ 4 * (L : ℝ) ^ x := by exact_mod_cast add_two_sq_le hL x
  have hpow : (0 : ℝ) < (L : ℝ) ^ x := pow_pos hLR x
  -- `(L^x)² ≤ (L + 1)² (x + 2)² R² ≤ 4 (L + 1)² R² L^x`
  have h7 : (L : ℝ) ^ x * (L : ℝ) ^ x ≤
      (4 * ((L : ℝ) + 1) ^ 2 * (D.cubeSize gbar n : ℝ) ^ 2) * (L : ℝ) ^ x := by
    have hsq := mul_self_le_mul_self hpow.le h5
    have hnn : (0 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 * (D.cubeSize gbar n : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 hnn]
  have h8 : (L : ℝ) ^ x ≤ 4 * ((L : ℝ) + 1) ^ 2 * (D.cubeSize gbar n : ℝ) ^ 2 :=
    le_of_mul_le_mul_right h7 hpow
  rw [hx, show x + 1 + 1 = x + 2 by ring, pow_add]
  nlinarith [pow_pos hLR 2]

end StoppingData

end WilsonLoop

end CoreLean
