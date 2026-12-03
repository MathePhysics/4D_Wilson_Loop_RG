import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Axis-parallel intervals with end points in a coarse lattice

The proof of [WL] `lem:separation` rests on one claim about the `ℓ^∞`-distance: two closed
axis-parallel intervals of `ℝ^d` with end points in `a ℤ^d` which do not meet are at distance at
least `a`.  It gives the bounds `δ(C) ≥ a` on the separation of a loop whose corners lie in
`x_* + a ℤ⁴` and the distance `≥ a` between two such loops without a common site.  This file
proves the claim.

## Main definitions

* `CoreLean.WilsonLoop.axisInterval a x μ s t`: the closed interval parallel to `e_μ` through the
  point `a x`, between the values `a s` and `a t` of the coordinate `μ`.

## Main results

* `CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval`: the claim.
-/

namespace CoreLean

namespace WilsonLoop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed interval of `ℝ^d` parallel to the axis `μ` on which the other coordinates are
those of `a x`, `x ∈ ℤ^d`, and the coordinate `μ` runs from `a s` to `a t`.  Its end points lie
in `a ℤ^d`. -/
def axisInterval (a : ℕ) (x : ι → ℤ) (μ : ι) (s t : ℤ) : Set (ι → ℝ) :=
  {y | (∀ i, i ≠ μ → y i = a * x i) ∧ (a : ℝ) * s ≤ y μ ∧ y μ ≤ a * t}

omit [DecidableEq ι] in
/-- A coordinate in which two points differ by at least `a` gives the `ℓ^∞`-distance at least
`a`. -/
theorem le_dist_of_le_sub {a : ℝ} {y z : ι → ℝ} (i : ι) (h : a ≤ y i - z i ∨ a ≤ z i - y i) :
    a ≤ dist y z := by
  refine le_trans ?_ (dist_le_pi_dist y z i)
  rw [Real.dist_eq]
  rcases h with h | h
  · exact h.trans (le_abs_self _)
  · exact h.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Integers `k < k'` give `a k' - a k ≥ a`. -/
theorem le_mul_sub_mul_of_lt {a : ℕ} {k k' : ℤ} (h : k < k') :
    (a : ℝ) ≤ a * k' - a * k := by
  have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
  have h2 : (0 : ℝ) ≤ a := a.cast_nonneg
  nlinarith

/-- **The claim of [WL] `lem:separation`**: two closed axis-parallel intervals with end points
in `a ℤ^d` which do not meet are at `ℓ^∞`-distance at least `a`. -/
theorem le_dist_of_disjoint_axisInterval (a : ℕ) {x x' : ι → ℤ} {μ ν : ι} {s t s' t' : ℤ}
    (hst : s ≤ t) (hst' : s' ≤ t')
    (hdisj : Disjoint (axisInterval a x μ s t) (axisInterval a x' ν s' t'))
    {y z : ι → ℝ} (hy : y ∈ axisInterval a x μ s t) (hz : z ∈ axisInterval a x' ν s' t') :
    (a : ℝ) ≤ dist y z := by
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  -- a third coordinate with different values on the two intervals
  by_cases hthird : ∃ i, i ≠ μ ∧ i ≠ ν ∧ x i ≠ x' i
  · obtain ⟨i, hiμ, hiν, hne⟩ := hthird
    rcases lt_or_gt_of_ne hne with h | h
    · exact le_dist_of_le_sub i (Or.inr (by
        rw [hy1 i hiμ, hz1 i hiν]; exact le_mul_sub_mul_of_lt h))
    · exact le_dist_of_le_sub i (Or.inl (by
        rw [hy1 i hiμ, hz1 i hiν]; exact le_mul_sub_mul_of_lt h))
  push Not at hthird
  rw [Set.disjoint_left] at hdisj
  by_cases hμν : μ = ν
  · -- the two intervals lie on one line
    subst hμν
    by_cases hmeet : max s s' ≤ min t t'
    · exfalso
      refine hdisj (a := fun i ↦ if i = μ then (a : ℝ) * (max s s' : ℤ) else a * x i) ?_ ?_
      · refine ⟨fun i hi ↦ by simp [hi], ?_, ?_⟩
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_left s s') ha
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmeet.trans (min_le_left t t')) ha
      · refine ⟨fun i hi ↦ by simp [hi, hthird i hi hi], ?_, ?_⟩
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right s s') ha
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmeet.trans (min_le_right t t')) ha
    · have hcase : t < s' ∨ t' < s := by
        by_contra hcon
        push Not at hcon
        exact hmeet (max_le (le_min hst hcon.2) (le_min hcon.1 hst'))
      rcases hcase with h | h
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub μ (Or.inr (by linarith))
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub μ (Or.inl (by linarith))
  · -- the two intervals are perpendicular
    have hνμ : ν ≠ μ := fun h ↦ hμν h.symm
    by_cases hmeet : (s ≤ x' μ ∧ x' μ ≤ t) ∧ (s' ≤ x ν ∧ x ν ≤ t')
    · exfalso
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmeet
      refine hdisj (a := fun i ↦ if i = μ then (a : ℝ) * x' μ else a * x i) ?_ ?_
      · refine ⟨fun i hi ↦ by simp [hi], ?_, ?_⟩
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) ha
        · simp only [ite_true]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) ha
      · refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
        · by_cases hiμ : i = μ
          · simp [hiμ]
          · simp [hiμ, hthird i hiμ hi]
        · simp only [hνμ, ite_false]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h3) ha
        · simp only [hνμ, ite_false]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast h4) ha
    · have hzμ := hz1 μ hμν
      have hyν := hy1 ν hνμ
      have hcase : x' μ < s ∨ t < x' μ ∨ x ν < s' ∨ t' < x ν := by
        by_contra hcon
        push Not at hcon
        exact hmeet ⟨⟨hcon.1, hcon.2.1⟩, hcon.2.2.1, hcon.2.2.2⟩
      rcases hcase with h | h | h | h
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub μ (Or.inl (by linarith))
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub μ (Or.inr (by linarith))
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub ν (Or.inr (by linarith))
      · have := le_mul_sub_mul_of_lt (a := a) h
        exact le_dist_of_le_sub ν (Or.inl (by linarith))

end WilsonLoop

end CoreLean
