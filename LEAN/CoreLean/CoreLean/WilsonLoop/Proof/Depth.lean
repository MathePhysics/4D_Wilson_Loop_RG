module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import CoreLean.WilsonLoop.Proof.TubeCubes

@[expose] public section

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
* `CoreLean.WilsonLoop.StoppingData.depthPrime`: the number `N'_k` ([WL] `def:depth`(ii)).
* `CoreLean.WilsonLoop.StoppingData.depth`: the depth `N_k = max (N₀ + 1, N'_k)`
  ([WL] `def:depth`(iii)).

## Main results

* `CoreLean.WilsonLoop.exists_eq_of_step_le_one`: an integer sequence with steps at most `1`
  takes every value between two of its values.
* `CoreLean.WilsonLoop.add_two_sq_le_four_mul_pow`: `(x + 2)² ≤ 4 L^x` for `L ≥ 3`
  ([WL] `eq:depth-n-zero`).
* `CoreLean.WilsonLoop.StoppingData.exists_depthZero`: `N₀` exists.
* `CoreLean.WilsonLoop.StoppingData.depthZero_spec`: `L^{N₀ - 1} = R^{[n + N₀ - 1]}`.
* `CoreLean.WilsonLoop.StoppingData.two_le_depthZero`: `N₀ ≥ 2`, if the cube sizes are at least
  `L`.
* `CoreLean.WilsonLoop.StoppingData.depthZero_mono`: `N₀(k)` is nonincreasing in `k`.
* `CoreLean.WilsonLoop.StoppingData.pow_depthZero_succ_le`: `L^{N₀ + 1} ≤ 4 L² (L + 1)² R_k²`
  ([WL] `eq:depth-n-zero-bound`).
* `CoreLean.WilsonLoop.StoppingData.depthPrime_mono`,
  `CoreLean.WilsonLoop.StoppingData.depth_mono`: [WL] `lem:depth`(i) for `N'_k` and `N_k`.
* `CoreLean.WilsonLoop.StoppingData.zpow_neg_depth_le`,
  `CoreLean.WilsonLoop.StoppingData.pow_depth_le`: [WL] `lem:depth`(ii).
* `CoreLean.WilsonLoop.StoppingData.depth_le_cubeSize`: `N_k ≤ R_k` ([WL] `eq:depth-bounds`).

The bounds for the couplings of a history of a tube ([WL] `lem:depth`(iii)) are in
`CoreLean.WilsonLoop.DepthConstants` (file `ConstructionConstants`).

## Implementation notes

The exponent `ν = ν_L` of `N'_k` is a parameter of the definitions; the lemmas assume
`2 r ≤ ν`, which holds for `ν_L = p₀ + q₁ + 7 r + 1` with `p₀, q₁ ≥ 0`.  Like
`pow_depthZero_succ_le`, the bound `pow_depth_le` uses the condition `b' ĝ² ≤ 1 / L` in the
place of the fifth condition of [WL] `eq:gamma-conditions`.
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

/-- `(x + 2)² ≤ 4 L^x` for `L ≥ 3`: the inequality `x + 2 ≤ 2 L^{x/2}` of
[WL] `eq:depth-n-zero`. -/
theorem add_two_sq_le_four_mul_pow {L : ℕ} (hL : 3 ≤ L) (x : ℕ) :
    (x + 2) ^ 2 ≤ 4 * L ^ x := by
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

namespace StoppingData

variable {L : ℕ} (D : StoppingData L) (gbar : ℝ)

/-- The number `N₀` of [WL] `def:depth`(i) at the scale `n` steps below the unit scale: the
smallest positive integer `N₀` with `L^{N₀ - 1} = R^{[n + N₀ - 1]}`, that is,
`N₀ - 1 = log_L R^{[n + N₀ - 1]}`. -/
def depthZero (n : ℕ) : ℕ := sInf {N₀ : ℕ | 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1)}

variable {D gbar} (hg : 0 < gbar) (hg1 : gbar ≤ 1)
include hg hg1

/-- **[WL] `lem:depth`(i)**: the number `N₀` exists.  The function `h(t) = t - log_L R^{[t]}` is
increasing by at most `1` per step, it is at most `n` at `t = n`, and it is unbounded. -/
theorem exists_depthZero (n : ℕ) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1) := by
  -- `h` exceeds `n` somewhere
  obtain ⟨j, hj⟩ := exists_add_qbar_le (D := D) hg hg1 n
  unfold qbar at hj
  have hjn : n ≤ j + 1 := by omega
  have hstep : ∀ t : ℕ, ((t + 1 : ℕ) : ℤ) - D.cubeExp gbar (t + 1) ≤
      (t : ℤ) - D.cubeExp gbar t + 1 := fun t ↦ by
    have := cubeExp_mono (D := D) hg hg1 (Nat.le_add_right t 1)
    push_cast
    omega
  have hn : (n : ℤ) - D.cubeExp gbar n ≤ n := by omega
  have hj' : (n : ℤ) ≤ ((j + 1 : ℕ) : ℤ) - D.cubeExp gbar (j + 1) := by
    push_cast
    omega
  obtain ⟨t, hnt, -, ht⟩ : ∃ t, n ≤ t ∧ t ≤ j + 1 ∧ (t : ℤ) - D.cubeExp gbar t = n :=
    exists_eq_of_step_le_one (fun t ↦ (t : ℤ) - D.cubeExp gbar t) hstep hjn hn hj'
  refine ⟨t - n + 1, Nat.succ_pos _, ?_⟩
  have e : n + (t - n + 1) - 1 = t := by omega
  rw [e]
  omega

/-- `N₀` is positive and `N₀ - 1 = log_L R^{[n + N₀ - 1]}`. -/
theorem depthZero_mem (n : ℕ) :
    0 < D.depthZero gbar n ∧
      D.depthZero gbar n - 1 = D.cubeExp gbar (n + D.depthZero gbar n - 1) :=
  Nat.sInf_mem (s := {N₀ : ℕ | 0 < N₀ ∧ N₀ - 1 = D.cubeExp gbar (n + N₀ - 1)})
    (exists_depthZero hg hg1 n)

/-- `L^{N₀ - 1} = R^{[n + N₀ - 1]}`, that is, `L^{N₀(k) - 1} = R_{k - N₀(k) + 1}`
([WL] `def:depth`(i)). -/
theorem depthZero_spec (n : ℕ) :
    L ^ (D.depthZero gbar n - 1) = D.cubeSize gbar (n + D.depthZero gbar n - 1) := by
  rw [cubeSize, ← (depthZero_mem hg hg1 n).2]

/-- `N₀ ≥ 2`, if the cube sizes are at least `L` ([WL] `lem:depth`(i); in [WL] the cube sizes
are at least `(log γ⁻²)^r > 1`). -/
theorem two_le_depthZero (hcube : ∀ t, 1 ≤ D.cubeExp gbar t) (n : ℕ) :
    2 ≤ D.depthZero gbar n := by
  have h := depthZero_mem (D := D) hg hg1 n
  have := hcube (n + D.depthZero gbar n - 1)
  omega

omit hg1 in
/-- **[WL] `lem:depth`(i)**: `N₀(k)` is nonincreasing in `k`, that is, nondecreasing in the
number `n = K - k` of steps below the unit scale.  The function `h(t) = t - log_L R^{[t]}` is
nondecreasing, by [WL] `lem:tube-cubes`(ii). -/
theorem depthZero_mono (hg1 : gbar < 1)
    (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ)) {n n' : ℕ}
    (hnn' : n ≤ n') : D.depthZero gbar n ≤ D.depthZero gbar n' := by
  induction n', hnn' using Nat.le_induction with
  | base => exact le_rfl
  | succ n' _ ih =>
    refine ih.trans ?_
    have h1 := depthZero_mem (D := D) hg hg1.le n'
    have h2 := depthZero_mem (D := D) hg hg1.le (n' + 1)
    by_contra hcon
    -- `t' = n' + N₀(n' + 1) ≤ t = n' + N₀(n') - 1`, while `h(t') = n' + 1 > n' = h(t)`
    have hle : n' + 1 + D.depthZero gbar (n' + 1) - 1 ≤ n' + D.depthZero gbar n' - 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have h3 := cubeExp_add_le (D := D) hg hg1 hstep
      (n' + 1 + D.depthZero gbar (n' + 1) - 1) d
    rw [← hd] at h3
    omega

/-- **[WL] `lem:depth`(ii)**, the bound on `N₀` (`eq:depth-n-zero-bound`):
`L^{N₀ + 1} ≤ 4 L² (L + 1)² R_k²`, for `L ≥ 3`.

As `CoreLean.WilsonLoop.StoppingData.cubeSize_add_le_succ_mul_rpow`, on which it rests, this
uses the condition `hsmall`, `b' ĝ² ≤ 1 / L`, in the place of the fifth condition of
[WL] `eq:gamma-conditions`. -/
theorem pow_depthZero_succ_le (hL : 3 ≤ L) {β₀ : ℝ}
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
  have h3 := cubeSize_add_le_succ_mul_rpow (D := D) hg hg1 hβ0 hβ1 n hx1 hlog hβ hsmall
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
  have h6 : ((x : ℝ) + 2) ^ 2 ≤ 4 * (L : ℝ) ^ x := by
    exact_mod_cast add_two_sq_le_four_mul_pow hL x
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

/-! ### The number `N'_k` and the depth -/

section Depth

omit hg hg1

variable (D gbar)

/-- The number `N'_k` of [WL] `def:depth`(ii) at the scale `n = K - k` steps below the unit
scale, for the exponent `ν = ν_L`: the least `N` with `L^{-N} ≤ (log ĝ_k⁻²)^{-ν}`, that is,
with `(log ĝ_k⁻²)^ν ≤ L^N`.

[WL] takes the least integer.  Here `N` ranges over the natural numbers; the two agree as
soon as `(log ĝ_k⁻²)^ν ≥ 1`, which holds for the tubes of [WL] (`log ĝ_k⁻² ≥ log γ⁻² > 1`). -/
def depthPrime (ν : ℝ) (n : ℕ) : ℕ :=
  sInf {N : ℕ | Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ N}

/-- The depth `N_k = max (N₀(k) + 1, N'_k)` of the `R`-operation ([WL] `def:depth`(iii)) at the
scale `n = K - k` steps below the unit scale, for the exponent `ν = ν_L`. -/
def depth (ν : ℝ) (n : ℕ) : ℕ := max (D.depthZero gbar n + 1) (D.depthPrime gbar ν n)

variable {D gbar} {ν : ℝ}

/-- Some power of `L` is at least `(log ĝ⁻²)^ν`. -/
theorem exists_rpow_log_le_pow (ν : ℝ) (n : ℕ) :
    ∃ N : ℕ, Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ N :=
  (pow_unbounded_of_one_lt _ D.one_lt_L).imp fun _ h ↦ h.le

/-- `(log ĝ_k⁻²)^ν ≤ L^{N'_k}`: the defining property of `N'_k`. -/
theorem rpow_log_le_pow_depthPrime (ν : ℝ) (n : ℕ) :
    Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ D.depthPrime gbar ν n :=
  Nat.sInf_mem (s := {N : ℕ | Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ N})
    (exists_rpow_log_le_pow ν n)

/-- `N'_k` is the least `N` with `(log ĝ_k⁻²)^ν ≤ L^N`. -/
theorem depthPrime_le {n N : ℕ} (h : Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ N) :
    D.depthPrime gbar ν n ≤ N :=
  Nat.sInf_le h

/-- `L^{N'_k} < L (log ĝ_k⁻²)^ν` if `(log ĝ_k⁻²)^ν ≥ 1`: the minimality of `N'_k`
([WL], the proof of `lem:depth`(ii)). -/
theorem pow_depthPrime_lt (n : ℕ) (h : 1 ≤ Real.log (D.upper gbar n) ^ ν) :
    (L : ℝ) ^ D.depthPrime gbar ν n < L * Real.log (D.upper gbar n) ^ ν := by
  have hL : (0 : ℝ) < L := by linarith [D.one_lt_L]
  rcases Nat.eq_zero_or_pos (D.depthPrime gbar ν n) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith [D.one_lt_L]
  · have hnot : D.depthPrime gbar ν n - 1 ∉
        {N : ℕ | Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ N} :=
      Nat.notMem_of_lt_sInf (Nat.sub_lt hpos one_pos)
    rw [Set.mem_ofPred_eq, not_le] at hnot
    rw [show D.depthPrime gbar ν n = (D.depthPrime gbar ν n - 1) + 1 by omega, pow_succ']
    exact mul_lt_mul_of_pos_left hnot hL

/-- `N'_k ≤ N_k`. -/
theorem depthPrime_le_depth (ν : ℝ) (n : ℕ) : D.depthPrime gbar ν n ≤ D.depth gbar ν n :=
  le_max_right _ _

/-- `N₀(k) + 1 ≤ N_k`. -/
theorem depthZero_succ_le_depth (ν : ℝ) (n : ℕ) : D.depthZero gbar n + 1 ≤ D.depth gbar ν n :=
  le_max_left _ _

/-- **[WL] `lem:depth`(ii)**, the first inequality, in the form `(log ĝ_k⁻²)^ν ≤ L^{N_k}`. -/
theorem rpow_log_le_pow_depth (ν : ℝ) (n : ℕ) :
    Real.log (D.upper gbar n) ^ ν ≤ (L : ℝ) ^ D.depth gbar ν n :=
  (rpow_log_le_pow_depthPrime ν n).trans
    (pow_le_pow_right₀ D.one_lt_L.le (depthPrime_le_depth ν n))

/-- **[WL] `lem:depth`(ii)**, the first inequality: `L^{-N_k} ≤ (log ĝ_k⁻²)^{-ν}`, if
`log ĝ_k⁻² > 0`. -/
theorem zpow_neg_depth_le (n : ℕ) (hlog : 0 < Real.log (D.upper gbar n)) :
    (L : ℝ) ^ (-(D.depth gbar ν n : ℤ)) ≤ Real.log (D.upper gbar n) ^ (-ν) := by
  rw [zpow_neg, zpow_natCast, Real.rpow_neg hlog.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hlog ν) (rpow_log_le_pow_depth ν n)

section LeOne

include hg hg1

/-- **[WL] `lem:depth`(i)** for `N'_k`: `N'_k` is nonincreasing in `k`, that is, nondecreasing
in the number `n = K - k` of steps below the unit scale, because `ĝ_k` increases with `k`. -/
theorem depthPrime_mono (hν : 0 ≤ ν) {n n' : ℕ} (hnn' : n ≤ n') :
    D.depthPrime gbar ν n ≤ D.depthPrime gbar ν n' := by
  refine depthPrime_le ((Real.rpow_le_rpow (log_upper_nonneg hg hg1 n) ?_ hν).trans
    (rpow_log_le_pow_depthPrime ν n'))
  exact Real.log_le_log (by linarith [one_le_upper (D := D) hg hg1 n]) (upper_mono hnn')

omit hg1 in
/-- **[WL] `lem:depth`(i)** for the depth: `N_k` is nonincreasing in `k`, that is,
nondecreasing in the number `n = K - k` of steps below the unit scale. -/
theorem depth_mono (hg1 : gbar < 1)
    (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ))
    (hν : 0 ≤ ν) {n n' : ℕ} (hnn' : n ≤ n') : D.depth gbar ν n ≤ D.depth gbar ν n' :=
  max_le_max (Nat.succ_le_succ (depthZero_mono hg hg1 hstep hnn'))
    (depthPrime_mono hg hg1.le hν hnn')

/-- **[WL] `lem:depth`(ii)**, the second inequality: `L^{N_k} ≤ 4 L⁴ (L + 1)² (log ĝ_k⁻²)^ν`,
for `L ≥ 3` and `ν ≥ 2 r` (in [WL], `ν_L = p₀ + q₁ + 7 r + 1`).

As `pow_depthZero_succ_le`, on which it rests, this uses the condition `hsmall`,
`b' ĝ² ≤ 1 / L`, in the place of the fifth condition of [WL] `eq:gamma-conditions`. -/
theorem pow_depth_le (hL : 3 ≤ L) {β₀ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ ≤ 1)
    (hcube : ∀ t, 1 ≤ D.cubeExp gbar t) (hν : 2 * (D.r : ℝ) ≤ ν) (n : ℕ)
    (hlog : 1 ≤ Real.log (D.upper gbar n)) (hβ : (D.r : ℝ) ≤ β₀ * Real.log (D.upper gbar n))
    (hsmall : D.b' * L ≤ D.upper gbar n) :
    (L : ℝ) ^ D.depth gbar ν n ≤
      4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * Real.log (D.upper gbar n) ^ ν := by
  have hL1 : (1 : ℝ) ≤ L := D.one_lt_L.le
  set l := Real.log (D.upper gbar n) with hl
  have hνpos : 0 ≤ ν := le_trans (by positivity) hν
  have hrpow : 1 ≤ l ^ ν := Real.one_le_rpow hlog hνpos
  rcases max_cases (D.depthZero gbar n + 1) (D.depthPrime gbar ν n) with ⟨h, -⟩ | ⟨h, -⟩
  · -- `L^{N₀ + 1} ≤ 4 L² (L + 1)² R² < 4 L⁴ (L + 1)² (log ĝ⁻²)^{2r}`
    rw [depth, h]
    have h1 := pow_depthZero_succ_le hg hg1 hL hβ0 hβ1 hcube n hlog hβ hsmall
    have hR := cubeSize_lt (D := D) (gbar := gbar) n (one_le_pow₀ (by linarith))
    have hR0 : (0 : ℝ) ≤ D.cubeSize gbar n := Nat.cast_nonneg _
    have h3 : l ^ (2 * D.r) ≤ l ^ ν := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog (by push_cast; linarith)
    have h2 : (D.cubeSize gbar n : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * l ^ ν :=
      calc (D.cubeSize gbar n : ℝ) ^ 2 ≤ ((L : ℝ) * l ^ D.r) ^ 2 :=
            pow_le_pow_left₀ hR0 hR.le 2
        _ = (L : ℝ) ^ 2 * l ^ (2 * D.r) := by ring
        _ ≤ (L : ℝ) ^ 2 * l ^ ν := mul_le_mul_of_nonneg_left h3 (by positivity)
    calc (L : ℝ) ^ (D.depthZero gbar n + 1)
        ≤ 4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * (D.cubeSize gbar n : ℝ) ^ 2 := h1
      _ ≤ 4 * (L : ℝ) ^ 2 * ((L : ℝ) + 1) ^ 2 * ((L : ℝ) ^ 2 * l ^ ν) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * l ^ ν := by ring
  · -- `L^{N'} < L (log ĝ⁻²)^ν`
    rw [depth, h]
    refine (pow_depthPrime_lt n hrpow).le.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have h4 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
    have h5 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    have h6 : (L : ℝ) ≤ (L : ℝ) ^ 4 := le_self_pow₀ hL1 (by norm_num)
    nlinarith

/-- **[WL] `lem:depth`(iii)**, the bound `N_k ≤ R_k` of `eq:depth-bounds`, under the condition
[WL] `eq:gamma-depth` at `λ = log ĝ_k⁻²`.  [WL] derives it from the bound on `L^{N_k}` in terms
of the running coupling `g_k` and `eq:gamma-depth` at `λ = log g_k⁻²`; at `λ = log ĝ_k⁻²` it
follows from (ii) in the same way, with no reference to a history. -/
theorem depth_le_cubeSize (hL : 3 ≤ L) {β₀ : ℝ} (hβ0 : 0 ≤ β₀) (hβ1 : β₀ ≤ 1)
    (hcube : ∀ t, 1 ≤ D.cubeExp gbar t) (hν : 2 * (D.r : ℝ) ≤ ν) (n : ℕ)
    (hlog : 1 ≤ Real.log (D.upper gbar n)) (hβ : (D.r : ℝ) ≤ β₀ * Real.log (D.upper gbar n))
    (hsmall : D.b' * L ≤ D.upper gbar n)
    (hdepth : Real.logb L (16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2) +
      ν * Real.logb L (Real.log (D.upper gbar n)) ≤ Real.log (D.upper gbar n) ^ D.r) :
    D.depth gbar ν n ≤ D.cubeSize gbar n := by
  have hL1 : (1 : ℝ) < L := D.one_lt_L
  have hL0 : (0 : ℝ) < L := by linarith
  have hlog0 : 0 < Real.log (D.upper gbar n) := by linarith
  have h1 := pow_depth_le hg hg1 hL hβ0 hβ1 hcube hν n hlog hβ hsmall
  have hC : (0 : ℝ) < 16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 := by positivity
  have hC' : 4 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 ≤ 16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 := by
    nlinarith [pow_pos hL0 4, pow_pos (by linarith : (0 : ℝ) < L + 1) 2]
  have h2 : (L : ℝ) ^ D.depth gbar ν n ≤
      16 * (L : ℝ) ^ 4 * ((L : ℝ) + 1) ^ 2 * Real.log (D.upper gbar n) ^ ν :=
    h1.trans (mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hlog0.le ν))
  have h3 := Real.logb_le_logb_of_le hL1 (pow_pos hL0 _) h2
  rw [Real.logb_pow, Real.logb_self_eq_one hL1, mul_one,
    Real.logb_mul hC.ne' (Real.rpow_pos_of_pos hlog0 ν).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hlog0] at h3
  have h4 : (D.depth gbar ν n : ℝ) ≤ D.cubeSize gbar n :=
    (h3.trans hdepth).trans (log_pow_le_cubeSize n)
  exact_mod_cast h4

end LeOne

end Depth

end StoppingData

end WilsonLoop

end CoreLean
