module

public import CoreLean.WilsonLoop.Proof.FourCorners

/-!
# Two adjacent segments of a loop

Near a corner a loop is a bent path, two perpendicular arms ([WL] Section 2.4, "The
Neighbourhood of a Corner").  This file proves the fact about two adjacent segments on which the
upper bound of [WL] `lem:chord-arc` and [WL] `lem:square-properties`(iii) rest: for a site at
the distance `α` from the corner on one segment and a site at the distance `β` on the other,
the `ℓ^∞`-distance is `max(α, β)`, while the arc through the corner has the length
`α + β ≤ 2 max(α, β)`.  On two consecutive segments the chord–arc constant is therefore `2`.

## Main results

* `CoreLean.WilsonLoop.Loop.IsSegment.abs_liftSite_sub_of_adjacent`,
  `CoreLean.WilsonLoop.Loop.IsSegment.abs_liftSite_sub_of_adjacent'`: the two coordinates in
  which the sites differ.
* `CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist`,
  `CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist_point`: the arc through the corner is
  at most twice the `ℓ^∞`-distance, for sites and for points.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n} {h i j m m' : ℕ}

/-- The directions of two adjacent segments are different ([WL] `lem:corners`(ii)). -/
theorem IsSegment.dir_ne_of_adjacent (s : C.IsSegment h i) (s' : C.IsSegment i j) :
    (C.orientAt h).1 ≠ (C.orientAt i).1 := by
  have := s'.2.1.dir_ne
  rwa [s.orientAt_eq (m := i - 1) (by have := s.lt; omega) (by have := s.lt; omega)] at this

/-- A site of a segment and a site of the next one differ, in the direction of the second
segment, by the distance of the second site from the corner between them. -/
theorem IsSegment.abs_liftSite_sub_of_adjacent (s : C.IsSegment h i) (s' : C.IsSegment i j)
    (hm : h ≤ m) (hmi : m ≤ i) (hm' : i ≤ m') (hmj : m' ≤ j) :
    |C.liftSite m' (C.orientAt i).1 - C.liftSite m (C.orientAt i).1| = ((m' - i : ℕ) : ℤ) := by
  have h1 := congrFun (s'.liftSite_eq hm' hmj) (C.orientAt i).1
  have h2 : C.liftSite i (C.orientAt i).1 = C.liftSite m (C.orientAt i).1 :=
    liftSite_apply_eq_of_dir_ne hmi fun k hk hki ↦ by
      rw [s.orientAt_eq (hm.trans hk) hki]
      exact s.dir_ne_of_adjacent s'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  rw [h1, h2, add_sub_cancel_left]
  rcases orientVec_apply_self (C.orientAt i) with hσ | hσ
  · rw [hσ, mul_one, abs_of_nonneg (Int.natCast_nonneg _)]
  · rw [hσ, mul_neg, mul_one, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]

/-- A site of a segment and a site of the next one differ, in the direction of the first
segment, by the distance of the first site from the corner between them. -/
theorem IsSegment.abs_liftSite_sub_of_adjacent' (s : C.IsSegment h i) (s' : C.IsSegment i j)
    (hm : h ≤ m) (hmi : m ≤ i) (hm' : i ≤ m') (hmj : m' ≤ j) :
    |C.liftSite m' (C.orientAt h).1 - C.liftSite m (C.orientAt h).1| = ((i - m : ℕ) : ℤ) := by
  have h1 := congrFun (s.liftSite_eq hm hmi) (C.orientAt h).1
  have h1' := congrFun (s.liftSite_eq s.lt.le le_rfl) (C.orientAt h).1
  have h2 : C.liftSite m' (C.orientAt h).1 = C.liftSite i (C.orientAt h).1 :=
    liftSite_apply_eq_of_dir_ne hm' fun k hk hkm ↦ by
      rw [s'.orientAt_eq hk (lt_of_lt_of_le hkm hmj)]
      exact (s.dir_ne_of_adjacent s').symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h1'
  have hcast : ((i - h : ℕ) : ℤ) - ((m - h : ℕ) : ℤ) = ((i - m : ℕ) : ℤ) := by omega
  rw [h2, h1', h1]
  rcases orientVec_apply_self (C.orientAt h) with hσ | hσ
  · rw [hσ, mul_one, mul_one, add_sub_add_left_eq_sub, hcast,
      abs_of_nonneg (Int.natCast_nonneg _)]
  · rw [hσ, mul_neg, mul_one, mul_neg, mul_one, add_sub_add_left_eq_sub, neg_sub_neg,
      ← hcast, abs_sub_comm]
    exact abs_of_nonneg (by omega)

/-- **On two consecutive segments the chord–arc constant is `2`**
([WL] `lem:square-properties`(iii); the case of two adjacent segments in the proof of
[WL] `lem:chord-arc`): the arc through the corner between a site of a segment and a site of the
next one is at most twice their `ℓ^∞`-distance. -/
theorem IsSegment.sub_le_two_mul_dist (s : C.IsSegment h i) (s' : C.IsSegment i j)
    (hm : h ≤ m) (hmi : m ≤ i) (hm' : i ≤ m') (hmj : m' ≤ j) :
    (m' : ℝ) - m ≤ 2 * dist (C.point (m' : ℝ)) (C.point (m : ℝ)) := by
  have h1 := s.abs_liftSite_sub_of_adjacent s' hm hmi hm' hmj
  have h2 := s.abs_liftSite_sub_of_adjacent' s' hm hmi hm' hmj
  have d1 := dist_le_pi_dist (C.point (m' : ℝ)) (C.point (m : ℝ)) (C.orientAt i).1
  have d2 := dist_le_pi_dist (C.point (m' : ℝ)) (C.point (m : ℝ)) (C.orientAt h).1
  rw [Real.dist_eq, C.point_natCast, C.point_natCast] at d1 d2
  have h1R : |(C.liftSite m' (C.orientAt i).1 : ℝ) - C.liftSite m (C.orientAt i).1| =
      (m' : ℝ) - i := by
    have := congrArg (Int.cast : ℤ → ℝ) h1
    push_cast [Nat.cast_sub hm'] at this
    exact this
  have h2R : |(C.liftSite m' (C.orientAt h).1 : ℝ) - C.liftSite m (C.orientAt h).1| =
      (i : ℝ) - m := by
    have := congrArg (Int.cast : ℤ → ℝ) h2
    push_cast [Nat.cast_sub hmi] at this
    exact this
  rw [h1R] at d1
  rw [h2R] at d2
  linarith

/-- The same for two points of the two segments: for arc lengths `h ≤ t ≤ i ≤ t' ≤ j`, the arc
through the corner `x̃_i` between the points at `t` and `t'` is at most twice their
`ℓ^∞`-distance, which is `max(t' - i, i - t)`. -/
theorem IsSegment.sub_le_two_mul_dist_point (s : C.IsSegment h i) (s' : C.IsSegment i j)
    {t t' : ℝ} (ht : (h : ℝ) ≤ t) (hti : t ≤ i) (ht' : (i : ℝ) ≤ t') (htj : t' ≤ j) :
    t' - i ≤ dist (C.point t') (C.point t) ∧ i - t ≤ dist (C.point t') (C.point t) ∧
      t' - t ≤ 2 * dist (C.point t') (C.point t) := by
  have hne := s.dir_ne_of_adjacent s'
  have hi := congrFun (s.liftSite_eq s.lt.le le_rfl)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  have hhi : ((i - h : ℕ) : ℝ) = (i : ℝ) - h := Nat.cast_sub s.lt.le
  -- the coordinate along the second segment
  have d1 := dist_le_pi_dist (C.point t') (C.point t) (C.orientAt i).1
  rw [Real.dist_eq, s'.point_eq ht' htj, s.point_eq ht hti, hi (C.orientAt i).1,
    orientVec_apply_ne _ hne.symm] at d1
  -- the coordinate along the first segment
  have d2 := dist_le_pi_dist (C.point t') (C.point t) (C.orientAt h).1
  rw [Real.dist_eq, s'.point_eq ht' htj, s.point_eq ht hti, hi (C.orientAt h).1,
    orientVec_apply_ne _ hne] at d2
  have e1 : t' - i ≤ dist (C.point t') (C.point t) := by
    refine le_trans ?_ d1
    rcases orientVec_apply_self (C.orientAt i) with hσ | hσ
    · rw [hσ]
      push_cast
      rw [show (C.liftSite h (C.orientAt i).1 : ℝ) + ((i - h : ℕ) : ℝ) * 0 + (t' - i) * 1 -
        (C.liftSite h (C.orientAt i).1 + (t - h) * 0) = t' - i by ring]
      exact le_abs_self _
    · rw [hσ]
      push_cast
      rw [show (C.liftSite h (C.orientAt i).1 : ℝ) + ((i - h : ℕ) : ℝ) * 0 + (t' - i) * -1 -
        (C.liftSite h (C.orientAt i).1 + (t - h) * 0) = -(t' - i) by ring, abs_neg]
      exact le_abs_self _
  have e2 : i - t ≤ dist (C.point t') (C.point t) := by
    refine le_trans ?_ d2
    rcases orientVec_apply_self (C.orientAt h) with hσ | hσ
    · rw [hσ]
      push_cast
      rw [hhi, show (C.liftSite h (C.orientAt h).1 : ℝ) + ((i : ℝ) - h) * 1 + (t' - i) * 0 -
        (C.liftSite h (C.orientAt h).1 + (t - h) * 1) = i - t by ring]
      exact le_abs_self _
    · rw [hσ]
      push_cast
      rw [hhi, show (C.liftSite h (C.orientAt h).1 : ℝ) + ((i : ℝ) - h) * -1 + (t' - i) * 0 -
        (C.liftSite h (C.orientAt h).1 + (t - h) * -1) = -(i - t) by ring, abs_neg]
      exact le_abs_self _
  exact ⟨e1, e2, by linarith⟩

end Loop

end WilsonLoop

end CoreLean
