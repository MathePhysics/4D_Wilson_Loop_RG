module

public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push

/-!
# Axis-parallel intervals with end points in a coarse lattice

The proof of [WL] `lem:separation` rests on one claim about the `ℓ^∞`-distance: two closed
axis-parallel intervals of `ℝ^d` with end points in `x_* + a ℤ^d` which do not meet are at
distance at least `a`.  It gives the bounds `δ(C) ≥ a` on the separation of a loop whose corners
lie in `x_* + a ℤ⁴` and the distance `≥ a` between two such loops without a common site.  This
file proves the claim, in the form which the applications use: two such intervals have a common
point in `x_* + a ℤ^d`, or they are at distance at least `a`.

## Main definitions

* `CoreLean.WilsonLoop.axisInterval o a x μ s t`: the closed interval parallel to `e_μ` through
  the point `o + a x`, between the values `o_μ + a s` and `o_μ + a t` of the coordinate `μ`.

## Main results

* `CoreLean.WilsonLoop.exists_lattice_point_or_le_dist`: two intervals have a common point of
  the lattice `o + a ℤ^d`, or all their points are at distance at least `a`.
* `CoreLean.WilsonLoop.le_dist_of_disjoint_axisInterval`: the claim of [WL].
* `CoreLean.WilsonLoop.exists_mem_axisInterval`: a line through a point of `o + a ℤ^d` is the
  union of such intervals, so that the claim extends to lines.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {ι : Type*} [Fintype ι]

/-- The closed interval of `ℝ^d` parallel to the axis `μ` on which the other coordinates are
those of `o + a x`, `x ∈ ℤ^d`, and the coordinate `μ` runs from `o_μ + a s` to `o_μ + a t`.  Its
end points lie in `o + a ℤ^d`. -/
def axisInterval (o : ι → ℝ) (a : ℕ) (x : ι → ℤ) (μ : ι) (s t : ℤ) : Set (ι → ℝ) :=
  {y | (∀ i, i ≠ μ → y i = o i + a * x i) ∧ o μ + (a : ℝ) * s ≤ y μ ∧ y μ ≤ o μ + a * t}

omit [Fintype ι] in
/-- A point whose coordinates other than `μ` are those of `o + a x` lies on an interval of
length `a` parallel to `e_μ` with end points in `o + a ℤ^d`: a line parallel to `e_μ` through a
point of `o + a ℤ^d` is the union of such intervals.  This reduces the claim of
[WL] `lem:separation` for lines, as in the proof of [WL] `prop:loops-on-torus`(iv), to the claim
for intervals. -/
theorem exists_mem_axisInterval (o : ι → ℝ) {a : ℕ} (ha : 0 < a) {x : ι → ℤ} {μ : ι}
    {y : ι → ℝ} (hy : ∀ i, i ≠ μ → y i = o i + a * x i) :
    ∃ s : ℤ, y ∈ axisInterval o a x μ s (s + 1) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  refine ⟨⌊(y μ - o μ) / a⌋, hy, ?_, ?_⟩
  · have h := Int.floor_le ((y μ - o μ) / a)
    rw [le_div_iff₀ haR] at h
    linarith
  · have h := Int.lt_floor_add_one ((y μ - o μ) / a)
    rw [div_lt_iff₀ haR] at h
    push_cast
    linarith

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

/-- Two closed axis-parallel intervals with end points in `o + a ℤ^d` have a common point in
`o + a ℤ^d`, or every point of the first is at `ℓ^∞`-distance at least `a` from every point of
the second ([WL], the proof of `lem:separation`). -/
theorem exists_lattice_point_or_le_dist (o : ι → ℝ) (a : ℕ) {x x' : ι → ℤ} {μ ν : ι}
    {s t s' t' : ℤ} (hst : s ≤ t) (hst' : s' ≤ t')
    {y z : ι → ℝ} (hy : y ∈ axisInterval o a x μ s t) (hz : z ∈ axisInterval o a x' ν s' t') :
    (∃ p : ι → ℤ, (fun i ↦ o i + (a : ℝ) * p i) ∈ axisInterval o a x μ s t ∧
        (fun i ↦ o i + (a : ℝ) * p i) ∈ axisInterval o a x' ν s' t') ∨
      (a : ℝ) ≤ dist y z := by
  classical
  obtain ⟨hy1, hy2, hy3⟩ := hy
  obtain ⟨hz1, hz2, hz3⟩ := hz
  have ha : (0 : ℝ) ≤ a := a.cast_nonneg
  have hmono : ∀ {k k' : ℤ}, k ≤ k' → o μ + (a : ℝ) * k ≤ o μ + a * k' := fun h ↦
    add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha) _
  have hmono' : ∀ {k k' : ℤ}, k ≤ k' → o ν + (a : ℝ) * k ≤ o ν + a * k' := fun h ↦
    add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha) _
  -- a third coordinate with different values on the two intervals
  by_cases hthird : ∃ i, i ≠ μ ∧ i ≠ ν ∧ x i ≠ x' i
  · right
    obtain ⟨i, hiμ, hiν, hne⟩ := hthird
    rcases lt_or_gt_of_ne hne with h | h
    · exact le_dist_of_le_sub i (Or.inr (by
        rw [hy1 i hiμ, hz1 i hiν]; linarith [le_mul_sub_mul_of_lt (a := a) h]))
    · exact le_dist_of_le_sub i (Or.inl (by
        rw [hy1 i hiμ, hz1 i hiν]; linarith [le_mul_sub_mul_of_lt (a := a) h]))
  push Not at hthird
  by_cases hμν : μ = ν
  · -- the two intervals lie on one line
    subst hμν
    by_cases hmeet : max s s' ≤ min t t'
    · left
      refine ⟨fun i ↦ if i = μ then max s s' else x i, ⟨fun i hi ↦ by simp [hi], ?_, ?_⟩,
        ⟨fun i hi ↦ by simp [hi, hthird i hi hi], ?_, ?_⟩⟩
      · simp only [ite_true]
        exact hmono (le_max_left s s')
      · simp only [ite_true]
        exact hmono (hmeet.trans (min_le_left t t'))
      · simp only [ite_true]
        exact hmono (le_max_right s s')
      · simp only [ite_true]
        exact hmono (hmeet.trans (min_le_right t t'))
    · right
      have hcase : t < s' ∨ t' < s := by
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
    · left
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hmeet
      refine ⟨fun i ↦ if i = μ then x' μ else x i, ⟨fun i hi ↦ by simp [hi], ?_, ?_⟩,
        ⟨fun i hi ↦ ?_, ?_, ?_⟩⟩
      · simp only [ite_true]
        exact hmono h1
      · simp only [ite_true]
        exact hmono h2
      · by_cases hiμ : i = μ
        · simp [hiμ]
        · simp [hiμ, hthird i hiμ hi]
      · simp only [hνμ, ite_false]
        exact hmono' h3
      · simp only [hνμ, ite_false]
        exact hmono' h4
    · right
      have hzμ := hz1 μ hμν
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

/-- **The claim of [WL] `lem:separation`**: two closed axis-parallel intervals with end points
in `o + a ℤ^d` which do not meet are at `ℓ^∞`-distance at least `a`. -/
theorem le_dist_of_disjoint_axisInterval (o : ι → ℝ) (a : ℕ) {x x' : ι → ℤ} {μ ν : ι}
    {s t s' t' : ℤ} (hst : s ≤ t) (hst' : s' ≤ t')
    (hdisj : Disjoint (axisInterval o a x μ s t) (axisInterval o a x' ν s' t'))
    {y z : ι → ℝ} (hy : y ∈ axisInterval o a x μ s t) (hz : z ∈ axisInterval o a x' ν s' t') :
    (a : ℝ) ≤ dist y z := by
  rcases exists_lattice_point_or_le_dist o a hst hst' hy hz with ⟨p, hp, hp'⟩ | h
  · exact (Set.disjoint_left.1 hdisj hp hp').elim
  · exact h

end WilsonLoop

end CoreLean
