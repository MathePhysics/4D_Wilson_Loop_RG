import CoreLean.WilsonLoop.Proof.Adjacency

/-!
# The upper bound on the chord–arc constant

This file proves the upper bound of [WL] `lem:chord-arc` (`eq:chord-arc-bounds`) for the loops
of `CoreLean.WilsonLoop.Loop`, in the form of [WL] `prop:loops-on-torus`(v):

`Λ(C) ≤ max(2, P(C) / (2 δ(C)))`.

The proof is that of [WL].  Let `x ≠ y` be points of the loop and `x̃`, `ỹ` preimages at the
periodic distance.  If they lie on one segment of the unfolding, the part of it between them is
an arc of the length of their distance.  If they lie on two adjacent segments, the arc through
the common corner is at most twice the distance
(`CoreLean.WilsonLoop.Loop.IsSegment.sub_le_two_mul_dist_point`).  Otherwise their distance is
at least `δ(C)`, while `d_C(x, y) ≤ P(C)/2`.  A loop without corners is a line, and two of its
points lie on one line of the unfolding or on two lines at the distance `n ≥ δ(C)`.

## Main results

* `CoreLean.WilsonLoop.exists_dist_le_torusDist`: the periodic distance is attained by a
  translate.
* `CoreLean.WilsonLoop.Loop.chordArcLE_max`: `Λ(C) ≤ max(2, P(C) / (2 δ(C)))`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The periodic distance of two points is the distance of the first from a translate of the
second by a period. -/
theorem exists_dist_le_torusDist (x y : Fin 4 → ℝ) :
    ∃ k : Fin 4 → ℤ, dist x (y + periodShift n k) ≤ torusDist n x y := by
  refine ⟨fun μ ↦ round ((x μ - y μ) / n), (dist_pi_le_iff (torusDist_nonneg n x y)).2 fun μ ↦ ?_⟩
  rw [Real.dist_eq]
  have h := Finset.le_sup' (fun μ ↦ |(x μ - y μ) - n * round ((x μ - y μ) / n)|)
    (Finset.mem_univ μ)
  simp only [Pi.add_apply, periodShift]
  rw [show x μ - (y μ + n * (round ((x μ - y μ) / n) : ℝ)) =
    x μ - y μ - n * round ((x μ - y μ) / n) by ring]
  exact h

/-- The shorter of the two arcs between two points less than one turn apart is at most the
distance of the parameters modulo the perimeter. -/
theorem min_abs_le_abs_sub_mul {d P : ℝ} (hd : |d| ≤ P) (z : ℤ) :
    min |d| (P - |d|) ≤ |d - z * P| := by
  have hP : 0 ≤ P := (abs_nonneg d).trans hd
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · refine (min_le_right _ _).trans ?_
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
      have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz
      exact_mod_cast this
    have h2 : |(z : ℝ) * P| - |d| ≤ |d - z * P| := by
      have := abs_sub_abs_le_abs_sub ((z : ℝ) * P) d
      rwa [abs_sub_comm ((z : ℝ) * P) d] at this
    rw [abs_mul, abs_of_nonneg hP] at h2
    nlinarith

namespace Loop

variable {C : Loop n}

/-- Two points of a segment are at the `ℓ^∞`-distance of their arc lengths. -/
theorem IsSegment.abs_sub_le_dist {i j : ℕ} (s : C.IsSegment i j) {τ ρ : ℝ} (hτ : (i : ℝ) ≤ τ)
    (hτj : τ ≤ j) (hρ : (i : ℝ) ≤ ρ) (hρj : ρ ≤ j) :
    |ρ - τ| ≤ dist (C.point τ) (C.point ρ) := by
  have h := dist_le_pi_dist (C.point τ) (C.point ρ) (C.orientAt i).1
  rw [Real.dist_eq, s.point_eq hτ hτj, s.point_eq hρ hρj] at h
  refine le_trans (le_of_eq ?_) h
  rcases orientVec_apply_self (C.orientAt i) with hσ | hσ
  · rw [hσ]
    push_cast
    rw [show (C.liftSite i (C.orientAt i).1 : ℝ) + (τ - i) * 1 -
      (C.liftSite i (C.orientAt i).1 + (ρ - i) * 1) = -(ρ - τ) by ring, abs_neg]
  · rw [hσ]
    push_cast
    rw [show (C.liftSite i (C.orientAt i).1 : ℝ) + (τ - i) * -1 -
      (C.liftSite i (C.orientAt i).1 + (ρ - i) * -1) = ρ - τ by ring]

/-- Two segments of the unfolding whose end points are related: the points of the second are
points of the lift at arc lengths which differ by a multiple of the perimeter, and the arc
between a point of the first and a point of the second is at most twice their distance.  Here
the first segment is not the first one of the lift; `IsSegment.exists_arc_le` has no such
hypothesis. -/
private theorem IsSegment.exists_arc_le_aux [NeZero n] {i j i' j' c₀ m₁ m₂ : ℕ} {k : Fin 4 → ℤ}
    (s : C.IsSegment i j) (s' : C.IsSegment i' j') (hc₀ : C.IsCornerAt c₀) (hc₀i : c₀ < i)
    (hm₁ : m₁ = i ∨ m₁ = j) (hm₂ : m₂ = i' ∨ m₂ = j')
    (hx : ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ) {τ τ' : ℝ} (hτ : (i : ℝ) ≤ τ)
    (hτj : τ ≤ j) (hτ' : (i' : ℝ) ≤ τ') (hτj' : τ' ≤ j') :
    ∃ (ρ : ℝ) (z : ℤ), ρ = τ' + z * C.perimeter ∧
      |ρ - τ| ≤ 2 * dist (C.point τ) (C.point τ' + periodShift n k) := by
  have hmod : m₁ % C.perimeter = m₂ % C.perimeter :=
    C.mod_eq_of_liftSite_add_eq (k := fun _ ↦ 0) (k' := k) fun μ ↦ by
      rw [hx μ]
      ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (m₁ : ℝ) - m₂ = z * C.perimeter := by
    obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.1 hmod.symm : (C.perimeter : ℤ) ∣ (m₁ : ℤ) - m₂)
    exact ⟨z, by
      have : ((m₁ : ℤ) - m₂ : ℝ) = ((C.perimeter : ℤ) * z : ℤ) := by exact_mod_cast hz
      push_cast at this
      linarith⟩
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi'0 : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
  have hij : (i : ℝ) ≤ j := by exact_mod_cast s.lt.le
  have hij' : (i' : ℝ) ≤ j' := by exact_mod_cast s'.lt.le
  -- the point of the second segment as a point of the lift at the arc length `ρ`
  have hρ : ∀ ρ : ℝ, 0 ≤ ρ → ρ = τ' + ((m₁ : ℝ) - m₂) →
      C.point ρ = C.point τ' + periodShift n k := fun ρ hρ0 hρe ↦
    point_eq_point_add_of_mod_eq hmod hx hρ0 (hi'0.trans hτ') (by linarith)
  have hd0 : 0 ≤ dist (C.point τ) (C.point τ' + periodShift n k) := dist_nonneg
  refine ⟨τ' + ((m₁ : ℝ) - m₂), z, by rw [hz], ?_⟩
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · -- the two segments lie over one segment, beginning at the same corner
    have hlen := s.sub_eq_of_mod_eq s' hmod
    have hlenR : (j : ℝ) - m₁ = (j' : ℝ) - m₂ := by
      have : ((j - m₁ : ℕ) : ℝ) = ((j' - m₂ : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub s.lt.le, Nat.cast_sub s'.lt.le] at this
    rw [← hρ _ (by linarith) rfl]
    exact (s.abs_sub_le_dist hτ hτj (by linarith) (by linarith)).trans
      (le_mul_of_one_le_left dist_nonneg one_le_two)
  · -- the first segment begins where the second ends
    obtain ⟨h, sh, -⟩ := hc₀.exists_isSegment_before s.isCornerAt_left hc₀i
    have hlen := sh.sub_eq_of_mod_eq' s' hmod
    have hlenR : (m₁ : ℝ) - h = (m₂ : ℝ) - i' := by
      have : ((m₁ - h : ℕ) : ℝ) = ((m₂ - i' : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub sh.lt.le, Nat.cast_sub s'.lt.le] at this
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    rw [← hρ _ (by linarith) rfl]
    have := (sh.sub_le_two_mul_dist_point s (t := τ' + ((m₁ : ℝ) - m₂)) (t' := τ)
      (by linarith) (by linarith) hτ hτj).2.2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact this
  · -- the second segment begins where the first ends
    obtain ⟨j₂, sj⟩ := s.isCornerAt_right.exists_isSegment
    have hlen := sj.sub_eq_of_mod_eq s' hmod
    have hlenR : (j₂ : ℝ) - m₁ = (j' : ℝ) - m₂ := by
      have : ((j₂ - m₁ : ℕ) : ℝ) = ((j' - m₂ : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub sj.lt.le, Nat.cast_sub s'.lt.le] at this
    rw [← hρ _ (by linarith) rfl, dist_comm]
    have := (s.sub_le_two_mul_dist_point sj (t := τ) (t' := τ' + ((m₁ : ℝ) - m₂))
      hτ hτj (by linarith) (by linarith)).2.2
    rw [abs_of_nonneg (by linarith)]
    exact this
  · -- the two segments lie over one segment, ending at the same corner
    have hlen := s.sub_eq_of_mod_eq' s' hmod
    have hlenR : (m₁ : ℝ) - i = (m₂ : ℝ) - i' := by
      have : ((m₁ - i : ℕ) : ℝ) = ((m₂ - i' : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub s.lt.le, Nat.cast_sub s'.lt.le] at this
    rw [← hρ _ (by linarith) rfl]
    exact (s.abs_sub_le_dist hτ hτj (by linarith) (by linarith)).trans
      (le_mul_of_one_le_left dist_nonneg one_le_two)

/-- Two segments of the unfolding whose end points are related: the points of the second are
points of the lift at arc lengths which differ by a multiple of the perimeter, and the arc
between a point of the first and a point of the second is at most twice their distance. -/
theorem IsSegment.exists_arc_le [NeZero n] {i j i' j' m₁ m₂ : ℕ} {k : Fin 4 → ℤ}
    (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hm₁ : m₁ = i ∨ m₁ = j) (hm₂ : m₂ = i' ∨ m₂ = j')
    (hx : ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ) {τ τ' : ℝ} (hτ : (i : ℝ) ≤ τ)
    (hτj : τ ≤ j) (hτ' : (i' : ℝ) ≤ τ') (hτj' : τ' ≤ j') :
    ∃ (ρ : ℝ) (z : ℤ), ρ = τ' + z * C.perimeter ∧
      |ρ - τ| ≤ 2 * dist (C.point τ) (C.point τ' + periodShift n k) := by
  -- the same segment one turn later is not the first segment of the lift
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg i).trans hτ
  obtain ⟨ρ, z, hρ, hle⟩ := s.add_perimeter.exists_arc_le_aux s' s.isCornerAt_left
    (Nat.lt_add_of_pos_right C.perimeter_pos) (m₁ := m₁ + C.perimeter) (k := k + C.winding)
    (hm₁.imp (fun e ↦ by rw [e]) (fun e ↦ by rw [e])) hm₂
    (fun μ ↦ by rw [C.liftSite_add_perimeter_apply, hx μ, Pi.add_apply]; ring)
    (τ := τ + C.perimeter) (by rw [Nat.cast_add]; linarith) (by rw [Nat.cast_add]; linarith)
    hτ' hτj'
  refine ⟨ρ - C.perimeter, z - 1, by rw [hρ]; push_cast; ring, ?_⟩
  rw [C.point_add_perimeter hτ0, periodShift_add, ← add_assoc, dist_add_right] at hle
  rwa [show ρ - C.perimeter - τ = ρ - (τ + C.perimeter) by ring]

/-- Two segments of the unfolding whose end points are not related are distinct and not
adjacent, so that their points are at distance at least `δ(C)`. -/
theorem IsSegment.separation_le_dist_of_not [NeZero n] {i j i' j' : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j') (k : Fin 4 → ℤ)
    (hnot : ¬ ∃ m₁ m₂, (m₁ = i ∨ m₁ = j) ∧ (m₂ = i' ∨ m₂ = j') ∧
      ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ)
    {x y : Fin 4 → ℝ} (hx : x ∈ C.segSet i j 0) (hy : y ∈ C.segSet i' j' k) :
    C.separation ≤ dist x y := by
  have hcl : ¬ ∃ x ∈ C.cornerLifts, x ∈ C.segSet i j 0 ∧ x ∈ C.segSet i' j' k := by
    rintro ⟨x, ⟨c, κ, hc, rfl⟩, ⟨σ₁, h1, h1', e1⟩, ⟨σ₂, h2, h2', e2⟩⟩
    obtain ⟨m₁, hm1, hm1', rfl⟩ := s.exists_nat_of_point_eq h1 h1'
      (z := fun μ ↦ C.liftSite c μ + n * κ μ) fun μ ↦ by
        have := congrFun e1 μ
        simp only [Pi.add_apply, periodShift, C.point_natCast, Pi.zero_apply, Int.cast_zero,
          mul_zero, add_zero] at this
        push_cast at this ⊢
        linarith
    obtain ⟨m₂, hm2, hm2', rfl⟩ := s'.exists_nat_of_point_eq h2 h2'
      (z := fun μ ↦ C.liftSite c μ + n * κ μ - n * k μ) fun μ ↦ by
        have := congrFun e2 μ
        simp only [Pi.add_apply, periodShift, C.point_natCast] at this
        push_cast at this ⊢
        linarith
    have E1 : ∀ μ, C.liftSite m₁ μ = C.liftSite c μ + n * κ μ := by
      intro μ
      have := congrFun e1 μ
      simp only [Pi.add_apply, periodShift, C.point_natCast, Pi.zero_apply, Int.cast_zero,
        mul_zero, add_zero] at this
      have h' : (C.liftSite m₁ μ : ℝ) = ((C.liftSite c μ + n * κ μ : ℤ) : ℝ) := by
        push_cast at this ⊢
        linarith
      exact_mod_cast h'
    have E2 : ∀ μ, C.liftSite m₂ μ + n * k μ = C.liftSite c μ + n * κ μ := by
      intro μ
      have := congrFun e2 μ
      simp only [Pi.add_apply, periodShift, C.point_natCast] at this
      have h' : ((C.liftSite m₂ μ + n * k μ : ℤ) : ℝ) = ((C.liftSite c μ + n * κ μ : ℤ) : ℝ) := by
        push_cast at this ⊢
        linarith
      exact_mod_cast h'
    have hcor₁ : C.IsCornerAt m₁ := hc.of_mod_eq (s.one_le.trans hm1)
      (C.mod_eq_of_liftSite_add_eq (k := fun _ ↦ 0) (k' := κ) fun μ ↦ by rw [E1 μ]; ring)
    have hcor₂ : C.IsCornerAt m₂ := hc.of_mod_eq (s'.one_le.trans hm2)
      (C.mod_eq_of_liftSite_add_eq (k := k) (k' := κ) E2)
    refine hnot ⟨m₁, m₂, ?_, ?_, fun μ ↦ by linarith [E1 μ, E2 μ]⟩
    · by_contra hcon
      push Not at hcon
      exact s.not_isCornerAt (lt_of_le_of_ne hm1 (Ne.symm hcon.1))
        (lt_of_le_of_ne hm1' hcon.2) hcor₁
    · by_contra hcon
      push Not at hcon
      exact s'.not_isCornerAt (lt_of_le_of_ne hm2 (Ne.symm hcon.1))
        (lt_of_le_of_ne hm2' hcon.2) hcor₂
  have hmem : C.point (i : ℝ) + periodShift n 0 ∈ C.segSet i j 0 :=
    ⟨i, le_rfl, by exact_mod_cast s.lt.le, rfl⟩
  have hne : C.segSet i j 0 ≠ C.segSet i' j' k := fun e ↦
    hcl ⟨_, ⟨i, 0, s.isCornerAt_left, rfl⟩, hmem, e ▸ hmem⟩
  exact C.separation_le_dist (Or.inl ⟨i, j, 0, s, rfl⟩) (Or.inl ⟨i', j', k, s', rfl⟩) hne hcl
    hx hy

/-- The points of a loop without corners. -/
theorem point_of_no_corner (hno : ¬ ∃ i, C.IsCornerAt i) {u : ℝ} (hu : 0 ≤ u) (μ : Fin 4) :
    C.point u μ = C.liftSite 0 μ + u * orientVec (C.orientAt 0) μ := by
  have h := congrFun (C.liftSite_of_no_corner hno ⌊u⌋₊) μ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  have hfr : (⌊u⌋₊ : ℝ) + Int.fract u = u := by
    have := Int.floor_add_fract u
    rwa [← natCast_floor_eq_intCast_floor hu] at this
  unfold point
  rw [C.orientAt_of_no_corner hno, h]
  push_cast
  linear_combination (orientVec (C.orientAt 0) μ : ℝ) * hfr

/-- **[WL] `lem:chord-arc`**, the upper bound, in the form of [WL] `prop:loops-on-torus`(v):
`Λ(C) ≤ max(2, P(C) / (2 δ(C)))`. -/
theorem chordArcLE_max [NeZero n] (C : Loop n) :
    C.ChordArcLE (max 2 ((C.perimeter : ℝ) / (2 * C.separation))) := by
  have hδ : 1 ≤ C.separation := C.one_le_separation
  have hΛ2 : (2 : ℝ) ≤ max 2 ((C.perimeter : ℝ) / (2 * C.separation)) := le_max_left _ _
  have hΛδ : (C.perimeter : ℝ) / 2 ≤
      max 2 ((C.perimeter : ℝ) / (2 * C.separation)) * C.separation := by
    have h1 : (C.perimeter : ℝ) / (2 * C.separation) ≤
        max 2 ((C.perimeter : ℝ) / (2 * C.separation)) := le_max_right _ _
    calc (C.perimeter : ℝ) / 2 = (C.perimeter : ℝ) / (2 * C.separation) * C.separation := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by linarith)
  refine ⟨hΛ2, fun t t' ht htP ht' htP' ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_dist_le_torusDist (n := n) (C.point t) (C.point t')
  suffices h : C.arcDist t t' ≤ max 2 ((C.perimeter : ℝ) / (2 * C.separation)) *
      dist (C.point t) (C.point t' + periodShift n k) from
    h.trans (mul_le_mul_of_nonneg_left hk (by linarith))
  -- the three cases of the proof
  have hfar : C.separation ≤ dist (C.point t) (C.point t' + periodShift n k) →
      C.arcDist t t' ≤ max 2 ((C.perimeter : ℝ) / (2 * C.separation)) *
        dist (C.point t) (C.point t' + periodShift n k) := fun h ↦
    (C.arcDist_le_half t t').trans (hΛδ.trans (mul_le_mul_of_nonneg_left h (by linarith)))
  have hnear : ∀ z : ℤ, |t - t' - z * C.perimeter| ≤
      2 * dist (C.point t) (C.point t' + periodShift n k) →
      C.arcDist t t' ≤ max 2 ((C.perimeter : ℝ) / (2 * C.separation)) *
        dist (C.point t) (C.point t' + periodShift n k) := by
    intro z hz
    have hd : |t - t'| ≤ C.perimeter := by
      rw [abs_le]
      constructor <;> linarith
    have h1 : C.arcDist t t' ≤ |t - t' - z * C.perimeter| := min_abs_le_abs_sub_mul hd z
    have h2 := mul_le_mul_of_nonneg_right hΛ2
      (dist_nonneg (x := C.point t) (y := C.point t' + periodShift n k))
    linarith
  by_cases hex : ∃ c, C.IsCornerAt c
  · -- a loop with corners
    obtain ⟨c, hc⟩ := hex
    classical
    obtain ⟨hc₀1, hc₀P, hc₀⟩ : 1 ≤ (c - 1) % C.perimeter + 1 ∧
        (c - 1) % C.perimeter + 1 ≤ C.perimeter ∧ C.IsCornerAt ((c - 1) % C.perimeter + 1) := by
      have h := mem_cornerIndices.1 hc.mod
      exact ⟨h.2.one_le, h.1, h.2⟩
    set c₀ := (c - 1) % C.perimeter + 1 with hc₀def
    have hcast : ((2 * C.perimeter : ℕ) : ℝ) = 2 * (C.perimeter : ℝ) := by push_cast; ring
    have hpt : ∀ u : ℝ, 0 ≤ u → C.point (u + ((2 * C.perimeter : ℕ) : ℝ)) =
        C.point u + periodShift n fun μ ↦ 2 * C.winding μ := by
      intro u hu
      funext μ
      have := C.point_add_mul_perimeter hu 2 μ
      simp only [Pi.add_apply, periodShift]
      rw [this]
      push_cast
      ring
    have hdist : dist (C.point (t + ((2 * C.perimeter : ℕ) : ℝ)))
        (C.point (t' + ((2 * C.perimeter : ℕ) : ℝ)) + periodShift n k) =
        dist (C.point t) (C.point t' + periodShift n k) := by
      rw [hpt t ht, hpt t' ht', add_right_comm (C.point t'), dist_add_right]
    have hc₁ : ((c₀ + C.perimeter : ℕ) : ℝ) ≤ 2 * (C.perimeter : ℝ) := by
      have : c₀ + C.perimeter ≤ 2 * C.perimeter := by omega
      exact_mod_cast this
    obtain ⟨i, j, s, hci, hiτ, hτj⟩ := exists_isSegment_of_le hc₀.add_perimeter
      (τ := t + ((2 * C.perimeter : ℕ) : ℝ)) (by rw [hcast]; linarith)
    obtain ⟨i', j', s', -, hiτ', hτj'⟩ := exists_isSegment_of_le hc₀.add_perimeter
      (τ := t' + ((2 * C.perimeter : ℕ) : ℝ)) (by rw [hcast]; linarith)
    by_cases hrel : ∃ m₁ m₂, (m₁ = i ∨ m₁ = j) ∧ (m₂ = i' ∨ m₂ = j') ∧
        ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ
    · obtain ⟨m₁, m₂, hm₁, hm₂, hx⟩ := hrel
      obtain ⟨ρ, z, hρ, hle⟩ := s.exists_arc_le s' hm₁ hm₂ hx hiτ hτj hiτ' hτj'
      rw [hdist] at hle
      refine hnear z ?_
      rw [show t - t' - (z : ℝ) * C.perimeter =
        -(ρ - (t + ((2 * C.perimeter : ℕ) : ℝ))) by rw [hρ]; push_cast; ring, abs_neg]
      exact hle
    · refine hfar ?_
      rw [← hdist]
      exact s.separation_le_dist_of_not s' k hrel
        ⟨_, hiτ, hτj, by funext μ; simp [periodShift]⟩ ⟨_, hiτ', hτj', rfl⟩
  · -- a loop without corners: a line around the torus
    have hPn : (C.perimeter : ℝ) = n := by exact_mod_cast C.perimeter_eq_of_no_corner hex
    by_cases hk0 : ∀ μ, μ ≠ (C.orientAt 0).1 → k μ = 0
    · -- the two points lie on one line of the unfolding
      have h := dist_le_pi_dist (C.point t) (C.point t' + periodShift n k) (C.orientAt 0).1
      rw [Real.dist_eq] at h
      simp only [Pi.add_apply, periodShift, point_of_no_corner hex ht,
        point_of_no_corner hex ht'] at h
      rcases orientVec_apply_self (C.orientAt 0) with hσ | hσ
      · refine hnear (k (C.orientAt 0).1) (le_trans (le_of_eq ?_)
          (h.trans (le_mul_of_one_le_left dist_nonneg one_le_two)))
        rw [hσ, hPn]
        push_cast
        congr 1
        ring
      · refine hnear (-k (C.orientAt 0).1) (le_trans (le_of_eq ?_)
          (h.trans (le_mul_of_one_le_left dist_nonneg one_le_two)))
        rw [hσ, hPn, ← abs_neg]
        push_cast
        congr 1
        ring
    · -- the two points lie on two different lines, at distance at least `n ≥ δ(C)`
      push Not at hk0
      obtain ⟨μ, hμ, hkμ⟩ := hk0
      refine hfar (C.separation_le.trans ?_)
      have h := dist_le_pi_dist (C.point t) (C.point t' + periodShift n k) μ
      rw [Real.dist_eq] at h
      simp only [Pi.add_apply, periodShift, point_of_no_corner hex ht,
        point_of_no_corner hex ht', orientVec_apply_ne _ hμ] at h
      refine le_trans ?_ h
      have h1 : (1 : ℝ) ≤ |(k μ : ℝ)| := by
        have : (1 : ℤ) ≤ |k μ| := Int.one_le_abs hkμ
        exact_mod_cast this
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [show (C.liftSite 0 μ : ℝ) + t * ((0 : ℤ) : ℝ) -
        (C.liftSite 0 μ + t' * ((0 : ℤ) : ℝ) + n * k μ) = -(n * k μ) by push_cast; ring,
        abs_neg, abs_mul, abs_of_nonneg hn0]
      nlinarith

end Loop

end WilsonLoop

end CoreLean
