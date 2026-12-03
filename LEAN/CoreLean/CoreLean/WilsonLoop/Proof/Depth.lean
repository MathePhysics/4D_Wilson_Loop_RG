import CoreLean.WilsonLoop.Proof.StoppingIndex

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

end StoppingData

end WilsonLoop

end CoreLean
