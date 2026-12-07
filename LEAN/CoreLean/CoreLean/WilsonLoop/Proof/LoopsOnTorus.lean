import CoreLean.WilsonLoop.Proof.CornerIsolation

/-!
# Loops on a torus: segments, separation, and corner isolation

This file proves the parts of [WL] `prop:loops-on-torus` (ii)–(iv) which concern the segments
and the separation of a loop on the torus `(ℤ / n ℤ)⁴` and which are not proved in the files
on which it builds.

* (ii) Two distinct segments of a loop with corners share at most one corner.  The segments of
  the loop are the segments `x̃_i → x̃_j` of its lift (`CoreLean.WilsonLoop.Loop.IsSegment`),
  read modulo the perimeter: a segment is determined by its initial corner
  (`CoreLean.WilsonLoop.Loop.IsSegment.eq_of_left`) and recurs after each turn
  (`CoreLean.WilsonLoop.Loop.IsSegment.add_perimeter`).  So two segments are the same segment
  of the loop if and only if their initial indices agree modulo `P(C)`.
* (iii) Two distinct non-adjacent segments of the unfolding are disjoint, and for a loop with
  corners `δ(C) ≤ N - s(C)`, whence `r(C) ≤ N/3`.
* (iv) A loop without corners has `δ(C) = N`.

Here `N = n` is the number of sites per side.  The statements hold for every `n ≥ 1`; [WL]
assumes `N ≥ 4` even, which is not needed.

## Main results

* `CoreLean.WilsonLoop.Loop.IsSegment.lt_add_perimeter_of_isSegment`: two consecutive segments
  `x̃_i → x̃_j → x̃_k` have `k < i + P(C)`.
* `CoreLean.WilsonLoop.Loop.IsSegment.mod_eq_of_shares_two_corners`: two segments which share
  two corners are the same segment ([WL] `prop:loops-on-torus`(ii)).
* `CoreLean.WilsonLoop.Loop.disjoint_of_mem_unfoldingSegments`: two distinct non-adjacent
  segments of the unfolding are disjoint ([WL] `prop:loops-on-torus`(iii)).
* `CoreLean.WilsonLoop.Loop.separation_le_sub_shortestSegment`: `δ(C) ≤ N - s(C)` for a loop
  with corners ([WL] `prop:loops-on-torus`(iii)).
* `CoreLean.WilsonLoop.Loop.cornerIsolation_le_div_three`: `r(C) ≤ N/3`
  ([WL] `prop:loops-on-torus`(iii)).
* `CoreLean.WilsonLoop.Loop.separation_eq_of_no_corner`: `δ(C) = N` for a loop without corners
  ([WL] `prop:loops-on-torus`(iv)).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- Two indices strictly within one turn of each other are different modulo the perimeter. -/
theorem mod_ne_of_lt_of_lt {P a b : ℕ} (hab : a < b) (hb : b < a + P) : a % P ≠ b % P := by
  intro h
  have hdvd := (Nat.modEq_iff_dvd' hab.le).1 h
  have := Nat.le_of_dvd (by omega) hdvd
  omega

namespace Loop

variable {C : Loop n}

/-! ### Two segments share at most one corner -/

/-- Two consecutive segments `x̃_i → x̃_j → x̃_k` of the lift end within one turn of the
first corner: `k < i + P(C)`.  A loop with corners has at least four corners in each turn
(`CoreLean.WilsonLoop.Loop.exists_four_corners`). -/
theorem IsSegment.lt_add_perimeter_of_isSegment [NeZero n] {i j k : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment j k) : k < i + C.perimeter := by
  obtain ⟨c₂, c₃, c₄, h12, h23, h34, h4, h₂, h₃, -⟩ :=
    exists_four_corners s.isCornerAt_left
  have hj : j ≤ c₂ := by
    by_contra h
    exact s.not_isCornerAt h12 (not_le.1 h) h₂
  have hk : k ≤ c₃ := by
    by_contra h
    exact s'.not_isCornerAt (by omega) (not_le.1 h) h₃
  omega

/-- **[WL] `prop:loops-on-torus`(ii)**: two distinct segments of a loop share at most one
corner.  If the segments `x̃_i → x̃_j` and `x̃_{i'} → x̃_{j'}` of the lift have both of
their corners over the same two corners of the loop, then they lie over the same segment of
the loop: `i' ≡ i` and `j' ≡ j` modulo `P(C)`.

A segment beginning over the final corner `x̃_j` ends over the corner after it, which is
neither over `x̃_i` nor over `x̃_j`, because a loop with corners has at least four corners in
each turn. -/
theorem IsSegment.mod_eq_of_shares_two_corners [NeZero n] {i j i' j' : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j')
    (hi : i' % C.perimeter = i % C.perimeter ∨ i' % C.perimeter = j % C.perimeter)
    (hj : j' % C.perimeter = i % C.perimeter ∨ j' % C.perimeter = j % C.perimeter) :
    i' % C.perimeter = i % C.perimeter ∧ j' % C.perimeter = j % C.perimeter := by
  have hP := C.perimeter_pos
  rcases hi with hi | hi
  · refine ⟨hi, ?_⟩
    have hlen := s.sub_eq_of_mod_eq s' hi.symm
    have := s.lt
    have := s'.lt
    have e1 : j' = i' + (j - i) := by omega
    have e2 : j = i + (j - i) := by omega
    calc j' % C.perimeter = (i' + (j - i)) % C.perimeter := by rw [← e1]
      _ = (i + (j - i)) % C.perimeter := Nat.ModEq.add_right _ hi
      _ = j % C.perimeter := by rw [← e2]
  · exfalso
    obtain ⟨k, s''⟩ := s.isCornerAt_right.exists_isSegment
    have hlen := s''.sub_eq_of_mod_eq s' hi.symm
    have hk : k < i + C.perimeter := s.lt_add_perimeter_of_isSegment s''
    have hij := s.lt
    have hjk := s''.lt
    have := s'.lt
    -- the end of the segment after `x̃_j` lies over the end of `x̃_{i'} → x̃_{j'}`
    have hk' : k % C.perimeter = j' % C.perimeter := by
      have e1 : k = j + (k - j) := by omega
      have e2 : j' = i' + (k - j) := by omega
      calc k % C.perimeter = (j + (k - j)) % C.perimeter := by rw [← e1]
        _ = (i' + (k - j)) % C.perimeter := Nat.ModEq.add_right _ hi.symm
        _ = j' % C.perimeter := by rw [← e2]
    have hik : i < k := hij.trans hjk
    have hjk' : k < j + C.perimeter := by omega
    rcases hj with hj | hj
    · exact mod_ne_of_lt_of_lt hik hk (by rw [hk', hj])
    · exact mod_ne_of_lt_of_lt hjk hjk' (by rw [hk', hj])

/-! ### Non-adjacent segments of the unfolding -/

/-- **[WL] `prop:loops-on-torus`(iii)**: two distinct non-adjacent segments of the unfolding are
disjoint.  A common point would be at distance `0 < 1 ≤ δ(C)`. -/
theorem disjoint_of_mem_unfoldingSegments [NeZero n] {S S' : Set (Fin 4 → ℝ)}
    (hS : S ∈ C.unfoldingSegments) (hS' : S' ∈ C.unfoldingSegments) (hne : S ≠ S')
    (hnadj : ¬ ∃ x ∈ C.cornerLifts, x ∈ S ∧ x ∈ S') : Disjoint S S' := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h := C.separation_le_dist hS hS' hne hnadj hx hx'
  rw [dist_self] at h
  linarith [C.one_le_separation]

/-- The coordinate along a segment of a point of the unfolding over it. -/
theorem IsSegment.apply_dir_of_mem_segSet {i j : ℕ} (s : C.IsSegment i j) {k : Fin 4 → ℤ}
    {x : Fin 4 → ℝ} (hx : x ∈ C.segSet i j k) :
    ∃ t : ℝ, (i : ℝ) ≤ t ∧ t ≤ j ∧ x (C.orientAt i).1 =
      C.liftSite i (C.orientAt i).1 + (t - i) * orientVec (C.orientAt i) (C.orientAt i).1 +
        n * k (C.orientAt i).1 := by
  obtain ⟨t, hit, htj, rfl⟩ := hx
  exact ⟨t, hit, htj, by simp [periodShift, s.point_eq hit htj]⟩

/-- **[WL] `prop:loops-on-torus`(iii)**: for a loop with corners, `δ(C) ≤ N - s(C)`.  A
shortest segment and its translate by `N` along its own axis lie on one line, at the distance
`N - s(C) > 0` from each other, so that they are disjoint, hence distinct and not adjacent. -/
theorem separation_le_sub_shortestSegment [NeZero n] (h : ∃ i, C.IsCornerAt i) :
    C.separation ≤ (n : ℝ) - C.shortestSegment := by
  obtain ⟨i, j, hseg, hlen⟩ : ∃ i j, C.IsSegment i j ∧ C.shortestSegment = j - i := by
    rcases C.shortestSegment_mem with h' | ⟨hno, -⟩
    · exact h'
    · exact (hno h).elim
  have hlt := hseg.lt
  have hsub := hseg.sub_lt
  have hσ := orientVec_apply_self (C.orientAt i)
  -- the translate of the segment by `n` along its own axis
  have hdisj : ∀ z, z ∈ C.segSet i j 0 → z ∉ C.segSet i j (orientVec (C.orientAt i)) := by
    intro z hz hz'
    obtain ⟨t, hit, htj, ht⟩ := hseg.apply_dir_of_mem_segSet hz
    obtain ⟨t', hit', htj', ht'⟩ := hseg.apply_dir_of_mem_segSet hz'
    have e : ((orientVec (C.orientAt i) (C.orientAt i).1 : ℤ) : ℝ) * ((t' - t) + n) = 0 := by
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at ht
      linear_combination ht - ht'
    have hne : (t' - t) + (n : ℝ) ≠ 0 := by
      have : ((j - i : ℕ) : ℝ) < n := by exact_mod_cast hsub
      push_cast [Nat.cast_sub hlt.le] at this
      intro h0
      linarith
    have hσ0 : ((orientVec (C.orientAt i) (C.orientAt i).1 : ℤ) : ℝ) ≠ 0 := by
      rcases hσ with hσ | hσ <;> simp [hσ]
    exact hne ((mul_eq_zero.1 e).resolve_left hσ0)
  have hx : C.point (j : ℝ) + periodShift n 0 ∈ C.segSet i j 0 :=
    ⟨j, by exact_mod_cast hlt.le, le_rfl, rfl⟩
  have hy : C.point (i : ℝ) + periodShift n (orientVec (C.orientAt i)) ∈
      C.segSet i j (orientVec (C.orientAt i)) :=
    ⟨i, le_rfl, by exact_mod_cast hlt.le, rfl⟩
  have hS : C.segSet i j 0 ∈ C.unfoldingSegments := Or.inl ⟨i, j, 0, hseg, rfl⟩
  have hS' : C.segSet i j (orientVec (C.orientAt i)) ∈ C.unfoldingSegments :=
    Or.inl ⟨i, j, _, hseg, rfl⟩
  refine (C.separation_le_dist hS hS' (fun e ↦ hdisj _ hx (e ▸ hx))
    (fun ⟨z, _, hz, hz'⟩ ↦ hdisj z hz hz') hx hy).trans ?_
  have hs : (C.shortestSegment : ℝ) = (j : ℝ) - i := by
    rw [hlen]; push_cast [Nat.cast_sub hlt.le]; ring
  have hsn : (C.shortestSegment : ℝ) ≤ n := by rw [hlen]; exact_mod_cast hsub.le
  refine (dist_pi_le_iff (by linarith)).2 fun ν ↦ ?_
  rw [Real.dist_eq]
  have hpj := hseg.point_eq (t := j) (by exact_mod_cast hlt.le) le_rfl ν
  have hpi := hseg.point_eq (t := i) le_rfl (by exact_mod_cast hlt.le) ν
  simp only [Pi.add_apply, periodShift, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero,
    hpj, hpi, sub_self, zero_mul]
  by_cases hνμ : ν = (C.orientAt i).1
  · subst hνμ
    have e : C.liftSite i (C.orientAt i).1 +
        ((j : ℝ) - i) * (orientVec (C.orientAt i) (C.orientAt i).1 : ℤ) -
        (C.liftSite i (C.orientAt i).1 + n * (orientVec (C.orientAt i) (C.orientAt i).1 : ℤ)) =
        ((orientVec (C.orientAt i) (C.orientAt i).1 : ℤ) : ℝ) * (C.shortestSegment - n) := by
      rw [hs]; ring
    rw [e, abs_mul]
    rcases hσ with hσ | hσ <;> simp [hσ, abs_of_nonpos (sub_nonpos.2 hsn)]
  · rw [orientVec_apply_ne _ hνμ, Int.cast_zero, mul_zero, mul_zero, add_zero, sub_self,
      abs_zero]
    linarith

/-- **[WL] `prop:loops-on-torus`(iii)**: `r(C) ≤ N/3`.  For a loop with corners,
`r(C) ≤ min(s(C)/2, N - s(C)) ≤ N/3`; for a loop without corners, `r(C) ≤ P(C)/8 = N/8`. -/
theorem cornerIsolation_le_div_three [NeZero n] (C : Loop n) :
    C.cornerIsolation ≤ (n : ℝ) / 3 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  by_cases h : ∃ i, C.IsCornerAt i
  · have h1 := C.cornerIsolation_le_min
    have h2 := separation_le_sub_shortestSegment h
    rcases le_total ((C.shortestSegment : ℝ) / 2) ((n : ℝ) / 3) with hs | hs
    · exact h1.trans ((min_le_left _ _).trans hs)
    · exact h1.trans ((min_le_right _ _).trans (by linarith))
  · have hP := C.perimeter_eq_of_no_corner h
    unfold cornerIsolation
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [hP]
    linarith

/-! ### A loop without corners -/

/-- **[WL] `prop:loops-on-torus`(iv)**: a loop without corners has `δ(C) = N`.  Its unfolding
consists of the lines of the translates, and two different lines differ by a period
perpendicular to them, so that they are at distance at least `N`. -/
theorem separation_eq_of_no_corner [NeZero n] (hno : ¬ ∃ i, C.IsCornerAt i) :
    C.separation = n := by
  refine le_antisymm C.separation_le ?_
  rw [separation_eq_sInf]
  refine le_csInf ⟨_, C.natCast_mem_separationDists⟩ ?_
  rintro d ⟨S, hS, S', hS', hne, -, x, hx, y, hy, rfl⟩
  rcases hS with ⟨i, j, -, hseg, -⟩ | ⟨-, k, rfl⟩
  · exact (hno ⟨i, hseg.isCornerAt_left⟩).elim
  rcases hS' with ⟨i, j, -, hseg, -⟩ | ⟨-, k', rfl⟩
  · exact (hno ⟨i, hseg.isCornerAt_left⟩).elim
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

end Loop

end WilsonLoop

end CoreLean
