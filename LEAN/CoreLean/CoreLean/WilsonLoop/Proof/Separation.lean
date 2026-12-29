module

public import CoreLean.WilsonLoop.Proof.AxisIntervals
public import CoreLean.WilsonLoop.Proof.Lift

/-!
# The separation of a loop whose corners lie in a coarse lattice

This file proves the bound `δ(C) ≥ a` of [WL] `lem:separation`(i) for the loops of
`CoreLean.WilsonLoop.Loop`: if all corners of a loop on the torus with `n` sites per side lie in
`x_* + a ℤ⁴`, where `a` divides `n`, then two distinct non-adjacent segments of its unfolding are
at `ℓ^∞`-distance at least `a`.

The proof is that of [WL].  The segments of the unfolding are axis-parallel intervals with end
points in `x_* + a ℤ⁴`, and two such intervals have a common point of this lattice or are at
distance at least `a` (`CoreLean.WilsonLoop.exists_lattice_point_or_le_dist`).  A common lattice
point is a site of the lift on both segments; since the loop visits no site twice, the two
indices agree modulo the perimeter, and then the point is a common corner or the two segments
are equal.

## Main definitions

* `CoreLean.WilsonLoop.Loop.segSet`: a segment of the unfolding, as a set.
* `CoreLean.WilsonLoop.Loop.separationDists`: the distances of which `δ(C)` is the infimum.

## Main results

* `CoreLean.WilsonLoop.Loop.IsSegment.exists_axisInterval`: a segment of the unfolding is an
  axis-parallel interval with end points in `x_* + a ℤ⁴`.
* `CoreLean.WilsonLoop.Loop.segSet_eq_or_exists_cornerLift`: two segments with a common site are
  equal or share the preimage of a corner.
* `CoreLean.WilsonLoop.Loop.natCast_le_dist_of_mem_lineSet`: two different lines of the
  unfolding of a loop without corners are at distance at least `n`.
* `CoreLean.WilsonLoop.Loop.le_separation`: `δ(C) ≥ a`.
* `CoreLean.WilsonLoop.Loop.min_le_cornerIsolation`: `r(C) ≥ min(a/2, P(C)/8)`.
* `CoreLean.WilsonLoop.Loop.separation_le`, `CoreLean.WilsonLoop.Loop.one_le_separation`:
  `1 ≤ δ(C) ≤ n` ([WL] `prop:loops-on-torus`(iii)).
* `CoreLean.WilsonLoop.Loop.separation_pos`, `CoreLean.WilsonLoop.Loop.cornerIsolation_pos`:
  `δ(C) > 0` and `r(C) > 0`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

/-- The segment of the unfolding which is the lift of the bonds `i, …, j - 1`, translated by the
period vector `n k` ([WL], before `def:torus-lengths`). -/
def segSet (C : Loop n) (i j : ℕ) (k : Fin 4 → ℤ) : Set (Fin 4 → ℝ) :=
  {x | ∃ t : ℝ, (i : ℝ) ≤ t ∧ t ≤ (j : ℝ) ∧ x = C.point t + periodShift n k}

variable {C : Loop n}

/-- The corners are periodic in the index: a corner recurs after every turn. -/
theorem IsCornerAt.add_mul_perimeter {i : ℕ} (h : C.IsCornerAt i) (c : ℕ) :
    C.IsCornerAt (i + c * C.perimeter) := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact ih.add_perimeter

/-- The corners are periodic in the index: an index `i ≥ 1` is a corner if it is one after
some turns. -/
theorem IsCornerAt.of_add_mul_perimeter {i c : ℕ} (hi : 1 ≤ i)
    (h : C.IsCornerAt (i + c * C.perimeter)) : C.IsCornerAt i := by
  refine ⟨hi, ?_⟩
  have h2 := h.2
  have e : i + c * C.perimeter - 1 = (i - 1) + c * C.perimeter := by omega
  rwa [e, C.orientAt_add_mul_perimeter, C.orientAt_add_mul_perimeter] at h2

/-- A segment of the unfolding is an axis-parallel interval with end points in `x_* + a ℤ⁴`, and
the points of `x_* + a ℤ⁴` on it are sites of the lift ([WL], the proof of
`lem:separation`). -/
theorem IsSegment.exists_axisInterval {i j : ℕ} (h : C.IsSegment i j) {a : ℕ} (ha : 0 < a)
    (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) (k : Fin 4 → ℤ) :
    ∃ (X : Fin 4 → ℤ) (s t : ℤ), s ≤ t ∧
      C.segSet i j k ⊆ axisInterval (fun μ ↦ (xs μ : ℝ)) a X (C.orientAt i).1 s t ∧
      ∀ p : Fin 4 → ℤ, (fun μ ↦ (xs μ : ℝ) + (a : ℝ) * p μ) ∈
          axisInterval (fun μ ↦ (xs μ : ℝ)) a X (C.orientAt i).1 s t →
        ∃ m, i ≤ m ∧ m ≤ j ∧ ∀ μ, xs μ + a * p μ = C.liftSite m μ + n * k μ := by
  obtain ⟨n', hn'⟩ := hn
  choose ci hci using fun μ ↦ hcorner i h.isCornerAt_left μ
  choose cj hcj using fun μ ↦ hcorner j h.isCornerAt_right μ
  set o := C.orientAt i with ho
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hnZ : (n : ℤ) = a * n' := by exact_mod_cast hn'
  -- the end points
  have hEi : ∀ μ, xs μ + a * (ci μ + n' * k μ) = C.liftSite i μ + n * k μ := by
    intro μ
    have := hci μ
    rw [hnZ]
    linear_combination -this
  have hEj : ∀ μ, xs μ + a * (cj μ + n' * k μ) = C.liftSite j μ + n * k μ := by
    intro μ
    have := hcj μ
    rw [hnZ]
    linear_combination -this
  have hlift : ∀ m, i ≤ m → m ≤ j → ∀ μ,
      C.liftSite m μ = C.liftSite i μ + ((m - i : ℕ) : ℤ) * orientVec o μ := by
    intro m him hmj μ
    have := congrFun (h.liftSite_eq him hmj) μ
    simpa using this
  have hij : ((j - i : ℕ) : ℤ) = (j : ℤ) - i := Nat.cast_sub h.lt.le
  have hEiR : ∀ μ, (xs μ : ℝ) + a * ((ci μ + n' * k μ : ℤ) : ℝ) = C.liftSite i μ + n * k μ := by
    intro μ
    exact_mod_cast hEi μ
  have hEjR : ∀ μ, (xs μ : ℝ) + a * ((cj μ + n' * k μ : ℤ) : ℝ) = C.liftSite j μ + n * k μ := by
    intro μ
    exact_mod_cast hEj μ
  have hjR : (C.liftSite j o.1 : ℝ) = C.liftSite i o.1 + ((j : ℝ) - i) * orientVec o o.1 := by
    have := hlift j h.lt.le le_rfl o.1
    rw [hij] at this
    exact_mod_cast this
  have hminX : ((min (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) ≤
      ((ci o.1 + n' * k o.1 : ℤ) : ℝ) := by exact_mod_cast min_le_left _ _
  have hminY : ((min (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) ≤
      ((cj o.1 + n' * k o.1 : ℤ) : ℝ) := by exact_mod_cast min_le_right _ _
  have hmaxX : ((ci o.1 + n' * k o.1 : ℤ) : ℝ) ≤
      ((max (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) := by
    exact_mod_cast le_max_left _ _
  have hmaxY : ((cj o.1 + n' * k o.1 : ℤ) : ℝ) ≤
      ((max (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) := by
    exact_mod_cast le_max_right _ _
  refine ⟨fun μ ↦ ci μ + n' * k μ, min (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1),
    max (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1), min_le_max, ?_, ?_⟩
  · -- the segment lies in the interval
    rintro x ⟨t, hit, htj, rfl⟩
    have hpt : ∀ μ, (C.point t + periodShift n k) μ =
        C.liftSite i μ + (t - i) * orientVec o μ + n * k μ := by
      intro μ
      simp only [Pi.add_apply, periodShift, h.point_eq hit htj μ]
      rfl
    have h0 : 0 ≤ t - i := by linarith
    have h1 : t - i ≤ (j : ℝ) - i := by linarith
    refine ⟨fun μ hμ ↦ ?_, ?_, ?_⟩
    · rw [hpt μ, orientVec_apply_ne o hμ, hEiR μ]
      simp
    · rw [hpt o.1]
      rcases orientVec_apply_self o with hσ | hσ
      · rw [hσ, Int.cast_one, mul_one] at hjR ⊢
        linarith [hEiR o.1, mul_le_mul_of_nonneg_left hminX haR.le]
      · rw [hσ, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hjR ⊢
        linarith [hEjR o.1, mul_le_mul_of_nonneg_left hminY haR.le]
    · rw [hpt o.1]
      rcases orientVec_apply_self o with hσ | hσ
      · rw [hσ, Int.cast_one, mul_one] at hjR ⊢
        linarith [hEjR o.1, mul_le_mul_of_nonneg_left hmaxY haR.le]
      · rw [hσ, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hjR ⊢
        linarith [hEiR o.1, mul_le_mul_of_nonneg_left hmaxX haR.le]
  · -- the lattice points of the interval are sites of the lift
    rintro p ⟨hp1, hp2, hp3⟩
    have hpμ : ∀ μ, μ ≠ o.1 → xs μ + a * p μ = C.liftSite i μ + n * k μ := by
      intro μ hμ
      have h' : (xs μ : ℝ) + a * p μ = xs μ + a * ((ci μ + n' * k μ : ℤ) : ℝ) := hp1 μ hμ
      rw [← hEi μ]
      exact_mod_cast h'
    have hp2' : xs o.1 + a * min (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) ≤
        xs o.1 + a * p o.1 := by
      have h' : (xs o.1 : ℝ) +
          a * ((min (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) ≤
          xs o.1 + a * p o.1 := hp2
      exact_mod_cast h'
    have hp3' : xs o.1 + a * p o.1 ≤
        xs o.1 + a * max (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) := by
      have h' : (xs o.1 : ℝ) + a * p o.1 ≤ xs o.1 +
          a * ((max (ci o.1 + n' * k o.1) (cj o.1 + n' * k o.1) : ℤ) : ℝ) := hp3
      exact_mod_cast h'
    have hjZ := hlift j h.lt.le le_rfl o.1
    rw [hij] at hjZ
    have hEio := hEi o.1
    have hEjo := hEj o.1
    rcases orientVec_apply_self o with hσ | hσ
    · -- the segment runs in the positive direction
      rw [hσ, mul_one] at hjZ
      have hXY : ci o.1 + n' * k o.1 ≤ cj o.1 + n' * k o.1 := by
        refine le_of_mul_le_mul_left ?_ haZ
        linarith
      rw [min_eq_left hXY] at hp2'
      rw [max_eq_right hXY] at hp3'
      set d : ℤ := xs o.1 + a * p o.1 - (C.liftSite i o.1 + n * k o.1) with hd
      have hd0 : 0 ≤ d := by linarith
      have hdj : d ≤ (j : ℤ) - i := by linarith
      refine ⟨i + d.toNat, Nat.le_add_right _ _, ?_, fun μ ↦ ?_⟩
      · have : (d.toNat : ℤ) ≤ (j : ℤ) - i := by rw [Int.toNat_of_nonneg hd0]; exact hdj
        omega
      · rw [hlift (i + d.toNat) (Nat.le_add_right _ _) (by
          have : (d.toNat : ℤ) ≤ (j : ℤ) - i := by rw [Int.toNat_of_nonneg hd0]; exact hdj
          omega) μ, Nat.add_sub_cancel_left, Int.toNat_of_nonneg hd0]
        by_cases hμ : μ = o.1
        · rw [hμ, hσ]
          linarith
        · rw [orientVec_apply_ne o hμ, hpμ μ hμ]
          ring
    · -- the segment runs in the negative direction
      rw [hσ] at hjZ
      have hXY : cj o.1 + n' * k o.1 ≤ ci o.1 + n' * k o.1 := by
        refine le_of_mul_le_mul_left ?_ haZ
        have : (0 : ℤ) ≤ (j : ℤ) - i := by
          have := h.lt.le
          omega
        linarith
      rw [min_eq_right hXY] at hp2'
      rw [max_eq_left hXY] at hp3'
      set d : ℤ := C.liftSite i o.1 + n * k o.1 - (xs o.1 + a * p o.1) with hd
      have hd0 : 0 ≤ d := by linarith
      have hdj : d ≤ (j : ℤ) - i := by linarith
      refine ⟨i + d.toNat, Nat.le_add_right _ _, ?_, fun μ ↦ ?_⟩
      · have : (d.toNat : ℤ) ≤ (j : ℤ) - i := by rw [Int.toNat_of_nonneg hd0]; exact hdj
        omega
      · rw [hlift (i + d.toNat) (Nat.le_add_right _ _) (by
          have : (d.toNat : ℤ) ≤ (j : ℤ) - i := by rw [Int.toNat_of_nonneg hd0]; exact hdj
          omega) μ, Nat.add_sub_cancel_left, Int.toNat_of_nonneg hd0]
        by_cases hμ : μ = o.1
        · rw [hμ, hσ]
          linarith
        · rw [orientVec_apply_ne o hμ, hpμ μ hμ]
          ring

/-- Two segments of the unfolding which contain the same site of the lift in their interiors,
the indices of the site differing by a multiple of the perimeter, are equal. -/
theorem segSet_eq_of_interior {i j i' j' m c : ℕ} {k k' : Fin 4 → ℤ} (h : C.IsSegment i j)
    (h' : C.IsSegment i' j') (him : i < m) (hmj : m < j) (him' : i' < m + c * C.perimeter)
    (hmj' : m + c * C.perimeter < j')
    (heq : ∀ μ, C.liftSite m μ + n * k μ = C.liftSite (m + c * C.perimeter) μ + n * k' μ) :
    C.segSet i j k = C.segSet i' j' k' := by
  have hi1 : 1 ≤ i := h.one_le
  -- the two segments have the same indices up to the multiple of the perimeter
  have hi' : i' = i + c * C.perimeter := by
    rcases lt_trichotomy i' (i + c * C.perimeter) with hlt | he | hgt
    · exact (h'.not_isCornerAt hlt (by omega) (h.2.1.add_mul_perimeter c)).elim
    · exact he
    · have hc : C.IsCornerAt (i' - c * C.perimeter) :=
        IsCornerAt.of_add_mul_perimeter (c := c) (by omega)
          (by rw [Nat.sub_add_cancel (by omega)]; exact h'.isCornerAt_left)
      exact (h.not_isCornerAt (by omega) (by omega) hc).elim
  have hj' : j' = j + c * C.perimeter := by
    rcases lt_trichotomy j' (j + c * C.perimeter) with hlt | he | hgt
    · have hc : C.IsCornerAt (j' - c * C.perimeter) :=
        IsCornerAt.of_add_mul_perimeter (c := c) (by omega)
          (by rw [Nat.sub_add_cancel (by omega)]; exact h'.isCornerAt_right)
      exact (h.not_isCornerAt (by omega) (by omega) hc).elim
    · exact he
    · exact (h'.not_isCornerAt (by omega) hgt (h.isCornerAt_right.add_mul_perimeter c)).elim
  subst hi' hj'
  -- the translation between the two segments
  have hliftc : ∀ (l : ℕ) (μ : Fin 4), C.liftSite (l + c * C.perimeter) μ =
      C.liftSite l μ + c * (C.liftSite C.perimeter μ - C.liftSite 0 μ) := by
    intro l μ
    have h2 := congrFun (C.liftSite_add_mul_perimeter' l c) μ
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at h2
    rwa [nsmul_eq_mul] at h2
  have hW : ∀ μ, (n : ℤ) * k μ =
      c * (C.liftSite C.perimeter μ - C.liftSite 0 μ) + n * k' μ := by
    intro μ
    have h1 := heq μ
    rw [hliftc m μ] at h1
    linarith
  have hcast : ∀ l : ℕ, ((l + c * C.perimeter : ℕ) : ℝ) = l + ((c * C.perimeter : ℕ) : ℝ) :=
    fun l ↦ Nat.cast_add _ _
  have hpt : ∀ t : ℝ, (i : ℝ) ≤ t → t ≤ j →
      C.point (t + ((c * C.perimeter : ℕ) : ℝ)) + periodShift n k' =
        C.point t + periodShift n k := by
    intro t ht1 ht2
    funext μ
    have h2 := hliftc i μ
    have hWR : (n : ℝ) * k μ =
        c * ((C.liftSite C.perimeter μ : ℝ) - C.liftSite 0 μ) + n * k' μ := by
      exact_mod_cast hW μ
    simp only [Pi.add_apply, periodShift]
    rw [h.point_eq ht1 ht2 μ,
      h'.point_eq (by rw [hcast]; linarith) (by rw [hcast]; linarith) μ,
      C.orientAt_add_mul_perimeter, h2, hcast]
    push_cast
    linarith
  ext x
  constructor
  · rintro ⟨t, ht1, ht2, rfl⟩
    exact ⟨t + ((c * C.perimeter : ℕ) : ℝ), by rw [hcast]; linarith, by rw [hcast]; linarith,
      (hpt t ht1 ht2).symm⟩
  · rintro ⟨t, ht1, ht2, rfl⟩
    rw [hcast] at ht1 ht2
    refine ⟨t - ((c * C.perimeter : ℕ) : ℝ), by linarith, by linarith, ?_⟩
    have := hpt (t - ((c * C.perimeter : ℕ) : ℝ)) (by linarith) (by linarith)
    rw [sub_add_cancel] at this
    exact this

/-- Two segments of the unfolding with a common site of the lift are equal, or they share the
preimage of a corner: a simple loop meets itself only at the corner between two adjacent
segments ([WL], the proof of `lem:separation`). -/
theorem segSet_eq_or_exists_cornerLift [NeZero n] {i j i' j' m m' : ℕ} {k k' : Fin 4 → ℤ}
    (h : C.IsSegment i j) (h' : C.IsSegment i' j') (him : i ≤ m) (hmj : m ≤ j)
    (him' : i' ≤ m') (hmj' : m' ≤ j')
    (heq : ∀ μ, C.liftSite m μ + n * k μ = C.liftSite m' μ + n * k' μ) :
    C.segSet i j k = C.segSet i' j' k' ∨
      ∃ x ∈ C.cornerLifts, x ∈ C.segSet i j k ∧ x ∈ C.segSet i' j' k' := by
  have hpt : C.point (m : ℝ) + periodShift n k = C.point (m' : ℝ) + periodShift n k' := by
    funext μ
    simp only [Pi.add_apply, periodShift, C.point_natCast]
    exact_mod_cast heq μ
  have hmem : C.point (m : ℝ) + periodShift n k ∈ C.segSet i j k :=
    ⟨m, by exact_mod_cast him, by exact_mod_cast hmj, rfl⟩
  have hmem' : C.point (m : ℝ) + periodShift n k ∈ C.segSet i' j' k' :=
    ⟨m', by exact_mod_cast him', by exact_mod_cast hmj', hpt⟩
  by_cases hc : C.IsCornerAt m ∨ C.IsCornerAt m'
  · right
    rcases hc with hc | hc
    · exact ⟨_, ⟨m, k, hc, rfl⟩, hmem, hmem'⟩
    · exact ⟨_, ⟨m', k', hc, hpt⟩, hmem, hmem'⟩
  · left
    push Not at hc
    have him1 : i < m := lt_of_le_of_ne him fun e ↦ hc.1 (e ▸ h.isCornerAt_left)
    have hmj1 : m < j := lt_of_le_of_ne hmj fun e ↦ hc.1 (e ▸ h.isCornerAt_right)
    have him1' : i' < m' := lt_of_le_of_ne him' fun e ↦ hc.2 (e ▸ h'.isCornerAt_left)
    have hmj1' : m' < j' := lt_of_le_of_ne hmj' fun e ↦ hc.2 (e ▸ h'.isCornerAt_right)
    have hmod : m % C.perimeter = m' % C.perimeter := C.mod_eq_of_liftSite_add_eq heq
    rcases le_total m m' with hle | hle
    · obtain ⟨c, hc'⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
      obtain rfl : m' = m + c * C.perimeter := by rw [mul_comm]; omega
      exact segSet_eq_of_interior h h' him1 hmj1 him1' hmj1' heq
    · obtain ⟨c, hc'⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
      obtain rfl : m = m' + c * C.perimeter := by rw [mul_comm]; omega
      exact (segSet_eq_of_interior h' h him1' hmj1' him1 hmj1 fun μ ↦ (heq μ).symm).symm

/-- A line of the unfolding of a loop without corners, translated by the period vector `n k`
([WL], before `def:torus-lengths`). -/
def lineSet (C : Loop n) (k : Fin 4 → ℤ) : Set (Fin 4 → ℝ) :=
  {x | ∃ s : ℝ, x = C.point 0 + s • (fun μ ↦ (orientVec (C.orientAt 0) μ : ℝ)) +
    periodShift n k}

/-- Two lines of the unfolding whose period vectors agree in the directions perpendicular to the
lines are equal. -/
theorem lineSet_subset (C : Loop n) {k k' : Fin 4 → ℤ}
    (hk : ∀ μ, μ ≠ (C.orientAt 0).1 → k μ = k' μ) : C.lineSet k ⊆ C.lineSet k' := by
  rintro x ⟨s, rfl⟩
  rcases orientVec_apply_self (C.orientAt 0) with hσ | hσ
  · refine ⟨s + n * ((k (C.orientAt 0).1 : ℝ) - k' (C.orientAt 0).1), ?_⟩
    funext μ
    by_cases hμ : μ = (C.orientAt 0).1
    · subst hμ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, hσ]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift,
        orientVec_apply_ne _ hμ, hk μ hμ]
      push_cast
      ring
  · refine ⟨s - n * ((k (C.orientAt 0).1 : ℝ) - k' (C.orientAt 0).1), ?_⟩
    funext μ
    by_cases hμ : μ = (C.orientAt 0).1
    · subst hμ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift, hσ]
      push_cast
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, periodShift,
        orientVec_apply_ne _ hμ, hk μ hμ]
      push_cast
      ring

/-- The coordinates of a point of a line of the unfolding in the directions perpendicular to the
line. -/
theorem apply_of_mem_lineSet (C : Loop n) {k : Fin 4 → ℤ} {x : Fin 4 → ℝ} (hx : x ∈ C.lineSet k)
    {μ : Fin 4} (hμ : μ ≠ (C.orientAt 0).1) : x μ = C.point 0 μ + n * k μ := by
  obtain ⟨s, rfl⟩ := hx
  simp [periodShift, orientVec_apply_ne _ hμ]

/-- Two different lines `C.lineSet k` (the lines of the unfolding when `C` has no corner) are at
`ℓ^∞`-distance at least `n`: they differ by a period which is perpendicular to them
([WL] the proof of `prop:loops-on-torus`(iv)). -/
theorem natCast_le_dist_of_mem_lineSet (C : Loop n) {k k' : Fin 4 → ℤ}
    (hne : C.lineSet k ≠ C.lineSet k') {x y : Fin 4 → ℝ} (hx : x ∈ C.lineSet k)
    (hy : y ∈ C.lineSet k') : (n : ℝ) ≤ dist x y := by
  by_cases hk : ∀ μ, μ ≠ (C.orientAt 0).1 → k μ = k' μ
  · exact (hne (Set.Subset.antisymm (C.lineSet_subset hk)
      (C.lineSet_subset fun μ hμ ↦ (hk μ hμ).symm))).elim
  push Not at hk
  obtain ⟨μ, hμ, hkμ⟩ := hk
  have h1 := C.apply_of_mem_lineSet hx hμ
  have h2 := C.apply_of_mem_lineSet hy hμ
  rcases lt_or_gt_of_ne hkμ with hlt | hgt
  · have := le_mul_sub_mul_of_lt (a := n) hlt
    exact le_dist_of_le_sub μ (Or.inr (by rw [h1, h2]; linarith))
  · have := le_mul_sub_mul_of_lt (a := n) hgt
    exact le_dist_of_le_sub μ (Or.inl (by rw [h1, h2]; linarith))

/-- The coordinates of a point of a segment of the unfolding in the directions perpendicular to
the segment. -/
theorem IsSegment.apply_of_mem_segSet {i j : ℕ} (h : C.IsSegment i j) {k : Fin 4 → ℤ}
    {x : Fin 4 → ℝ} (hx : x ∈ C.segSet i j k) {μ : Fin 4} (hμ : μ ≠ (C.orientAt i).1) :
    x μ = C.liftSite i μ + n * k μ := by
  obtain ⟨t, hit, htj, rfl⟩ := hx
  simp [periodShift, h.point_eq hit htj μ, orientVec_apply_ne _ hμ]

/-! ### The distances between non-adjacent segments -/

/-- The `ℓ^∞`-distances between the points of two distinct non-adjacent segments of the
unfolding.  The separation `δ(C)` is the infimum of this set ([WL] `def:torus-lengths`). -/
def separationDists (C : Loop n) : Set ℝ :=
  {d | ∃ S ∈ C.unfoldingSegments, ∃ S' ∈ C.unfoldingSegments, S ≠ S' ∧
    (¬ ∃ x ∈ C.cornerLifts, x ∈ S ∧ x ∈ S') ∧ ∃ x ∈ S, ∃ y ∈ S', d = dist x y}

/-- The separation is the infimum of the distances between two distinct non-adjacent segments
of the unfolding. -/
theorem separation_eq_sInf (C : Loop n) : C.separation = sInf C.separationDists := rfl

/-- The distances between segments are not negative. -/
theorem nonneg_of_mem_separationDists {d : ℝ} (hd : d ∈ C.separationDists) : 0 ≤ d := by
  obtain ⟨-, -, -, -, -, -, x, -, y, -, rfl⟩ := hd
  exact dist_nonneg

/-- The distances between segments are bounded below. -/
theorem bddBelow_separationDists (C : Loop n) : BddBelow C.separationDists :=
  ⟨0, fun _ ↦ nonneg_of_mem_separationDists⟩

/-- A point and its translate by one period along an axis are at distance `n`. -/
theorem dist_add_periodShift_single (p : Fin 4 → ℝ) (ν : Fin 4) :
    dist (p + periodShift n 0) (p + periodShift n (Pi.single ν 1)) = n := by
  rw [dist_add_left]
  refine le_antisymm ((dist_pi_le_iff (Nat.cast_nonneg n)).2 fun μ ↦ ?_) ?_
  · by_cases hμ : μ = ν <;> simp [periodShift, Real.dist_eq, hμ]
  · refine le_trans ?_ (dist_le_pi_dist _ _ ν)
    simp [periodShift, Real.dist_eq]

/-- A segment of the unfolding and its translate by a period along a perpendicular axis are
distinct, not adjacent, and at distance `n`.  In particular a loop has two distinct
non-adjacent segments of its unfolding. -/
theorem natCast_mem_separationDists [NeZero n] (C : Loop n) : (n : ℝ) ∈ C.separationDists := by
  by_cases hex : ∃ i, C.IsCornerAt i
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨j, hseg⟩ := hi.exists_isSegment
    obtain ⟨ν, hν⟩ := exists_ne (C.orientAt i).1
    have hdisj : ∀ z, z ∈ C.segSet i j 0 → z ∉ C.segSet i j (Pi.single ν 1) := by
      intro z hz hz'
      have h1 := hseg.apply_of_mem_segSet hz hν
      have h2 := hseg.apply_of_mem_segSet hz' hν
      rw [h1] at h2
      exact NeZero.ne n (by simpa using h2)
    have hx0 : C.point (i : ℝ) + periodShift n 0 ∈ C.segSet i j 0 :=
      ⟨i, le_rfl, by exact_mod_cast hseg.lt.le, rfl⟩
    have hy0 : C.point (i : ℝ) + periodShift n (Pi.single ν 1) ∈
        C.segSet i j (Pi.single ν 1) := ⟨i, le_rfl, by exact_mod_cast hseg.lt.le, rfl⟩
    exact ⟨C.segSet i j 0, Or.inl ⟨i, j, 0, hseg, rfl⟩, C.segSet i j (Pi.single ν 1),
      Or.inl ⟨i, j, Pi.single ν 1, hseg, rfl⟩, fun e ↦ hdisj _ hx0 (e ▸ hx0),
      fun ⟨z, _, hz, hz'⟩ ↦ hdisj z hz hz', _, hx0, _, hy0,
      (dist_add_periodShift_single _ ν).symm⟩
  · obtain ⟨ν, hν⟩ := exists_ne (C.orientAt 0).1
    have hdisj : ∀ z, z ∈ C.lineSet 0 → z ∉ C.lineSet (Pi.single ν 1) := by
      intro z hz hz'
      have h1 := C.apply_of_mem_lineSet hz hν
      have h2 := C.apply_of_mem_lineSet hz' hν
      rw [h1] at h2
      exact NeZero.ne n (by simpa using h2)
    have hx0 : C.point 0 + (0 : ℝ) • (fun μ ↦ (orientVec (C.orientAt 0) μ : ℝ)) +
        periodShift n 0 ∈ C.lineSet 0 := ⟨0, rfl⟩
    have hy0 : C.point 0 + (0 : ℝ) • (fun μ ↦ (orientVec (C.orientAt 0) μ : ℝ)) +
        periodShift n (Pi.single ν 1) ∈ C.lineSet (Pi.single ν 1) := ⟨0, rfl⟩
    exact ⟨C.lineSet 0, Or.inr ⟨hex, 0, rfl⟩, C.lineSet (Pi.single ν 1),
      Or.inr ⟨hex, Pi.single ν 1, rfl⟩, fun e ↦ hdisj _ hx0 (e ▸ hx0),
      fun ⟨z, _, hz, hz'⟩ ↦ hdisj z hz hz', _, hx0, _, hy0,
      (dist_add_periodShift_single _ ν).symm⟩

/-- **[WL] `lem:separation`(i)**, `δ(C) ≥ a`: if all corners of a loop on the torus with `n`
sites per side lie in `x_* + a ℤ⁴`, where `a ≥ 1` divides `n`, then the separation of the loop
is at least `a`. -/
theorem le_separation [NeZero n] (C : Loop n) {a : ℕ} (ha : 0 < a) (hn : a ∣ n)
    (xs : Fin 4 → ℤ) (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) :
    (a : ℝ) ≤ C.separation := by
  have hna : (a : ℝ) ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hn
  rw [separation_eq_sInf]
  refine le_csInf ⟨_, C.natCast_mem_separationDists⟩ ?_
  · rintro d ⟨S, hS, S', hS', hne, hnadj, x, hx, y, hy, rfl⟩
    rcases hS with ⟨i, j, k, hseg, rfl⟩ | ⟨hno, k, rfl⟩
    · rcases hS' with ⟨i', j', k', hseg', rfl⟩ | ⟨hno', -⟩
      · -- two segments of a loop with corners
        obtain ⟨X, s, t, hst, hsub, hlat⟩ := hseg.exists_axisInterval ha hn xs hcorner k
        obtain ⟨X', s', t', hst', hsub', hlat'⟩ :=
          hseg'.exists_axisInterval ha hn xs hcorner k'
        rcases exists_lattice_point_or_le_dist _ a hst hst' (hsub hx) (hsub' hy) with
          ⟨p, hp, hp'⟩ | hd
        · exfalso
          obtain ⟨m, him, hmj, hm⟩ := hlat p hp
          obtain ⟨m', him', hmj', hm'⟩ := hlat' p hp'
          rcases segSet_eq_or_exists_cornerLift hseg hseg' him hmj him' hmj'
            (fun μ ↦ (hm μ).symm.trans (hm' μ)) with he | hc
          · exact hne he
          · exact hnadj hc
        · exact hd
      · exact (hno' ⟨i, hseg.isCornerAt_left⟩).elim
    · rcases hS' with ⟨i', j', k', hseg', -⟩ | ⟨-, k', rfl⟩
      · exact (hno ⟨i', hseg'.isCornerAt_left⟩).elim
      · -- two lines of a loop without corners
        exact hna.trans (C.natCast_le_dist_of_mem_lineSet hne hx hy)

/-- The separation is a lower bound for the distance between two distinct non-adjacent segments
of the unfolding: the definition ([WL] `def:torus-lengths`). -/
theorem separation_le_dist (C : Loop n) {S S' : Set (Fin 4 → ℝ)} (hS : S ∈ C.unfoldingSegments)
    (hS' : S' ∈ C.unfoldingSegments) (hne : S ≠ S')
    (hnadj : ¬ ∃ x ∈ C.cornerLifts, x ∈ S ∧ x ∈ S') {x y : Fin 4 → ℝ} (hx : x ∈ S)
    (hy : y ∈ S') : C.separation ≤ dist x y :=
  csInf_le C.bddBelow_separationDists ⟨S, hS, S', hS', hne, hnadj, x, hx, y, hy, rfl⟩

/-- **[WL] `prop:loops-on-torus`(iii)**, `δ(C) ≤ N`: a segment of the unfolding and its translate
by a period along a perpendicular axis are distinct, not adjacent, and at distance `n`. -/
theorem separation_le [NeZero n] (C : Loop n) : C.separation ≤ n :=
  csInf_le C.bddBelow_separationDists C.natCast_mem_separationDists

/-- The separation of a loop is at least `1`, the mesh of the lattice ([WL], before
`lem:separation`). -/
theorem one_le_separation [NeZero n] (C : Loop n) : 1 ≤ C.separation := by
  have h := C.le_separation (a := 1) one_pos (one_dvd n) 0 fun _ _ _ ↦ one_dvd _
  simpa using h

/-- The separation of a loop is positive. -/
theorem separation_pos [NeZero n] (C : Loop n) : 0 < C.separation :=
  one_pos.trans_le C.one_le_separation

/-- `r(C) ≥ 3/8`: the shortest segment has at least one bond, the separation is at least `1`,
and a loop has at least three bonds. -/
theorem three_eighths_le_cornerIsolation [NeZero n] (C : Loop n) :
    3 / 8 ≤ C.cornerIsolation := by
  have h1 : (1 : ℝ) ≤ C.shortestSegment := by exact_mod_cast C.shortestSegment_pos
  have h2 := C.one_le_separation
  have h3 : (3 : ℝ) ≤ C.perimeter := by exact_mod_cast C.three_le
  unfold cornerIsolation
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

/-- The corner isolation of a loop is positive.  In particular the ratio `P(C)/r(C)` of
[WL] (before `rem:chord-arc`) is that of two positive numbers. -/
theorem cornerIsolation_pos [NeZero n] (C : Loop n) : 0 < C.cornerIsolation :=
  lt_of_lt_of_le (by norm_num) C.three_eighths_le_cornerIsolation

/-- The corner isolation `r(C) = min(s(C)/2, δ(C), P(C)/8)` of a loop whose corners lie in
`x_* + a ℤ⁴`, `a` dividing `n`, is at least `min(a/2, P(C)/8)` ([WL] `lem:separation`(i) and
`eq:corner-isolation`). -/
theorem min_le_cornerIsolation [NeZero n] (C : Loop n) {a : ℕ} (ha : 0 < a) (hn : a ∣ n)
    (xs : Fin 4 → ℤ) (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) :
    min ((a : ℝ) / 2) ((C.perimeter : ℝ) / 8) ≤ C.cornerIsolation := by
  have h1 : (a : ℝ) ≤ C.shortestSegment := by
    exact_mod_cast C.le_shortestSegment_of_dvd hn xs hcorner
  have h2 := C.le_separation ha hn xs hcorner
  have h3 : (0 : ℝ) ≤ a := a.cast_nonneg
  unfold cornerIsolation
  exact le_min ((min_le_left _ _).trans (by linarith))
    (le_min ((min_le_left _ _).trans (by linarith)) (min_le_right _ _))

/-- `P(C)/r(C) ≤ max(2 P(C), 8)`: the ratio of the perimeter to the corner isolation is bounded
by the number of the bonds ([WL], the proof of `cor:remainder-sum`: "`P(C)/r(C) ≤ 2 P_q(C)`", for
`P_q(C) ≥ 4`). -/
theorem isolationRatio_le [NeZero n] (C : Loop n) :
    C.isolationRatio ≤ max (2 * (C.perimeter : ℝ)) 8 := by
  have hP : (0 : ℝ) ≤ C.perimeter := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ C.shortestSegment := by exact_mod_cast C.shortestSegment_pos
  have h2 := C.one_le_separation
  have hM : (0 : ℝ) ≤ max (2 * (C.perimeter : ℝ)) 8 := le_trans (by norm_num) (le_max_right _ _)
  unfold isolationRatio
  rw [div_le_iff₀ C.cornerIsolation_pos]
  unfold cornerIsolation
  rw [mul_min_of_nonneg _ _ hM, mul_min_of_nonneg _ _ hM]
  refine le_min ?_ (le_min ?_ ?_)
  · calc (C.perimeter : ℝ) = 2 * C.perimeter * (1 / 2) := by ring
      _ ≤ max (2 * (C.perimeter : ℝ)) 8 * (C.shortestSegment / 2) :=
          mul_le_mul (le_max_left _ _) (by linarith) (by norm_num) hM
  · calc (C.perimeter : ℝ) ≤ 2 * C.perimeter * 1 := by linarith
      _ ≤ max (2 * (C.perimeter : ℝ)) 8 * C.separation :=
          mul_le_mul (le_max_left _ _) h2 zero_le_one hM
  · calc (C.perimeter : ℝ) = 8 * (C.perimeter / 8) := by ring
      _ ≤ max (2 * (C.perimeter : ℝ)) 8 * (C.perimeter / 8) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Loop

end WilsonLoop

end CoreLean
