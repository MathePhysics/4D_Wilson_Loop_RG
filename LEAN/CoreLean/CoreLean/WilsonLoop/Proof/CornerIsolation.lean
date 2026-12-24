module

public import CoreLean.WilsonLoop.Proof.ChordArcBound

@[expose] public section

/-!
# The neighbourhood of a corner

Near a corner a loop coincides with a bent path, two perpendicular arms.  This file proves the
part of [WL] `lem:corner-isolation` which concerns the loop itself, in the form of
[WL] `prop:loops-on-torus`(vi): for a corner `c̃` of the unfolding with the segments `S_in` and
`S_out` which end and begin at it, and a bond assigned to `c̃` with the position `x̃`, every
point of the unfolding which lies neither on `S_in` nor on `S_out` is at `ℓ^∞`-distance at least
`min(s(C)/2, δ(C)) ≥ r(C)` from `x̃`.

The proof is that of [WL].  A segment of the unfolding other than the two is not adjacent to
the segment of `x̃`, and then at distance at least `δ(C)`, or it is the segment before `S_in`
or the segment after `S_out`, which is perpendicular to the segment of `x̃` and meets it at its
other end, at distance at least half its length from `x̃`.

## Main results

* `CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_related`: a segment of the unfolding whose
  end points are related to those of a segment `S` lies over `S`, over the segment after it, or
  over the segment before it.
* `CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt`: two points of the unfolding
  closer than `δ(C)` lie on one segment or on two adjacent ones ([WL] `lem:small-cubes`).
* `CoreLean.WilsonLoop.Loop.IsSegment.min_le_dist_in`,
  `CoreLean.WilsonLoop.Loop.IsSegment.min_le_dist_out`: the distance from a point of `S_in`,
  respectively `S_out`, to the points of the unfolding off the two segments.
* `CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_in`,
  `CoreLean.WilsonLoop.Loop.IsSegment.corner_isolation_out`: [WL] `lem:corner-isolation` for
  the bonds assigned to the corner.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n}

/-- The segment which begins at a corner is unique. -/
theorem IsSegment.eq_of_left {i j j₂ : ℕ} (s : C.IsSegment i j) (s₂ : C.IsSegment i j₂) :
    j = j₂ := by
  rcases lt_trichotomy j j₂ with hlt | he | hgt
  · exact (s₂.not_isCornerAt s.lt hlt s.isCornerAt_right).elim
  · exact he
  · exact (s.not_isCornerAt s₂.lt hgt s₂.isCornerAt_right).elim

/-- The segment which ends at a corner is unique. -/
theorem IsSegment.eq_of_right {h h₂ i : ℕ} (s : C.IsSegment h i) (s₂ : C.IsSegment h₂ i) :
    h = h₂ := by
  rcases lt_trichotomy h h₂ with hlt | he | hgt
  · exact (s.not_isCornerAt hlt s₂.lt s₂.isCornerAt_left).elim
  · exact he
  · exact (s₂.not_isCornerAt hgt s.lt s.isCornerAt_left).elim

/-- A segment of the unfolding whose end points are related to those of a segment `S` of the
lift lies over `S`, over the segment after `S`, or over the segment before `S`: each of its
points is a point of the lift on one of these three segments.  The segment `S` is not the first
segment of the lift, so that the segment before `S` is a segment of the lift. -/
theorem IsSegment.exists_point_of_related [NeZero n] {i j i' j' c₀ m₁ m₂ : ℕ} {k : Fin 4 → ℤ}
    (s : C.IsSegment i j) (s' : C.IsSegment i' j') (hc₀ : C.IsCornerAt c₀) (hc₀i : c₀ < i)
    (hm₁ : m₁ = i ∨ m₁ = j) (hm₂ : m₂ = i' ∨ m₂ = j')
    (hx : ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ) {τ' : ℝ} (hτ' : (i' : ℝ) ≤ τ')
    (hτj' : τ' ≤ j') :
    ∃ ρ : ℝ, C.point ρ = C.point τ' + periodShift n k ∧
      (((i : ℝ) ≤ ρ ∧ ρ ≤ j) ∨ (∃ j₂, C.IsSegment j j₂ ∧ (j : ℝ) ≤ ρ ∧ ρ ≤ j₂) ∨
        ∃ h, C.IsSegment h i ∧ (h : ℝ) ≤ ρ ∧ ρ ≤ i) := by
  have hmod : m₁ % C.perimeter = m₂ % C.perimeter :=
    C.mod_eq_of_liftSite_add_eq (k := fun _ ↦ 0) (k' := k) fun μ ↦ by
      rw [hx μ]
      ring
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi'0 : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
  have hij : (i : ℝ) ≤ j := by exact_mod_cast s.lt.le
  have hij' : (i' : ℝ) ≤ j' := by exact_mod_cast s'.lt.le
  have hρ : ∀ ρ : ℝ, 0 ≤ ρ → ρ = τ' + ((m₁ : ℝ) - m₂) →
      C.point ρ = C.point τ' + periodShift n k := fun ρ hρ0 hρe ↦
    point_eq_point_add_of_mod_eq hmod hx hρ0 (hi'0.trans hτ') (by linarith)
  rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
  · have hlen := s.sub_eq_of_mod_eq s' hmod
    have hlenR : (j : ℝ) - m₁ = (j' : ℝ) - m₂ := by
      have : ((j - m₁ : ℕ) : ℝ) = ((j' - m₂ : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub s.lt.le, Nat.cast_sub s'.lt.le] at this
    exact ⟨_, hρ _ (by linarith) rfl, Or.inl ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h, sh, -⟩ := hc₀.exists_isSegment_before s.isCornerAt_left hc₀i
    have hlen := sh.sub_eq_of_mod_eq' s' hmod
    have hlenR : (m₁ : ℝ) - h = (m₂ : ℝ) - i' := by
      have : ((m₁ - h : ℕ) : ℝ) = ((m₂ - i' : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub sh.lt.le, Nat.cast_sub s'.lt.le] at this
    have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    exact ⟨_, hρ _ (by linarith) rfl, Or.inr (Or.inr ⟨h, sh, by linarith, by linarith⟩)⟩
  · obtain ⟨j₂, sj⟩ := s.isCornerAt_right.exists_isSegment
    have hlen := sj.sub_eq_of_mod_eq s' hmod
    have hlenR : (j₂ : ℝ) - m₁ = (j' : ℝ) - m₂ := by
      have : ((j₂ - m₁ : ℕ) : ℝ) = ((j' - m₂ : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub sj.lt.le, Nat.cast_sub s'.lt.le] at this
    exact ⟨_, hρ _ (by linarith) rfl, Or.inr (Or.inl ⟨j₂, sj, by linarith, by linarith⟩)⟩
  · have hlen := s.sub_eq_of_mod_eq' s' hmod
    have hlenR : (m₁ : ℝ) - i = (m₂ : ℝ) - i' := by
      have : ((m₁ - i : ℕ) : ℝ) = ((m₂ - i' : ℕ) : ℝ) := by exact_mod_cast hlen
      rwa [Nat.cast_sub s.lt.le, Nat.cast_sub s'.lt.le] at this
    exact ⟨_, hρ _ (by linarith) rfl, Or.inl ⟨by linarith, by linarith⟩⟩

/-- A point of the lift on a segment, as a point of the unfolding. -/
theorem mem_segSet_zero {i j : ℕ} {ρ : ℝ} (hρ : (i : ℝ) ≤ ρ) (hρj : ρ ≤ j) :
    C.point ρ ∈ C.segSet i j 0 :=
  ⟨ρ, hρ, hρj, by funext μ; simp⟩

/-- The distance from a point `x̃` of the segment `S_in` which ends at a corner to the points of
the unfolding which lie neither on `S_in` nor on the segment `S_out` which begins at the corner:
at least the distance of `x̃` from the initial corner of `S_in`, or at least `δ(C)`.  Here
`S_in` is not the first segment of the lift; `IsSegment.min_le_dist_in` has no such
hypothesis. -/
private theorem IsSegment.min_le_dist_in_aux [NeZero n] {h i j i' j' c₀ : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hc₀ : C.IsCornerAt c₀) (hc₀h : c₀ < h) {t : ℝ} (ht : (h : ℝ) ≤ t) (hti : t ≤ i)
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) : min (t - h) C.separation ≤ dist (C.point t) y := by
  by_cases hrel : ∃ m₁ m₂, (m₁ = h ∨ m₁ = i) ∧ (m₂ = i' ∨ m₂ = j') ∧
      ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ
  · obtain ⟨m₁, m₂, hm₁, hm₂, hx⟩ := hrel
    obtain ⟨τ', hτ', hτj', rfl⟩ := hy
    obtain ⟨ρ, hρ, hcase⟩ := sh.exists_point_of_related s' hc₀ hc₀h hm₁ hm₂ hx hτ' hτj'
    rw [← hρ] at hin hout ⊢
    rcases hcase with ⟨h1, h2⟩ | ⟨j₂, sj, h1, h2⟩ | ⟨h', sh', h1, h2⟩
    · exact (hin (mem_segSet_zero h1 h2)).elim
    · obtain rfl := s.eq_of_left sj
      exact (hout (mem_segSet_zero h1 h2)).elim
    · exact (min_le_left _ _).trans (sh'.sub_le_two_mul_dist_point sh h1 h2 ht hti).1
  · exact (min_le_right _ _).trans
      (sh.separation_le_dist_of_not s' k hrel (mem_segSet_zero ht hti) hy)

/-- The distance from a point `x̃` of the segment `S_in` which ends at a corner to the points of
the unfolding which lie neither on `S_in` nor on the segment `S_out` which begins at the corner:
at least the distance of `x̃` from the initial corner of `S_in`, or at least `δ(C)`. -/
theorem IsSegment.min_le_dist_in [NeZero n] {h i j i' j' : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j') {t : ℝ}
    (ht : (h : ℝ) ≤ t) (hti : t ≤ i) {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k)
    (hin : y ∉ C.segSet h i 0) (hout : y ∉ C.segSet i j 0) :
    min (t - h) C.separation ≤ dist (C.point t) y := by
  -- the same segments one turn later, where `S_in` is not the first segment of the lift
  have ht0 : 0 ≤ t := (Nat.cast_nonneg h).trans ht
  have hy' : y + periodShift n C.winding ∈ C.segSet i' j' (k + C.winding) := by
    obtain ⟨τ, h1, h2, rfl⟩ := hy
    exact ⟨τ, h1, h2, by rw [periodShift_add, add_assoc]⟩
  have key := sh.add_perimeter.min_le_dist_in_aux s.add_perimeter s' sh.isCornerAt_left
    (Nat.lt_add_of_pos_right C.perimeter_pos) (t := t + C.perimeter)
    (by rw [Nat.cast_add]; linarith) (by rw [Nat.cast_add]; linarith) hy'
    (fun hmem ↦ hin (add_periodShift_winding_mem_segSet_iff.1 hmem))
    (fun hmem ↦ hout (add_periodShift_winding_mem_segSet_iff.1 hmem))
  rwa [C.point_add_perimeter ht0, dist_add_right, Nat.cast_add, add_sub_add_right_eq_sub]
    at key

/-- The distance from a point `x̃` of the segment `S_out` which begins at a corner to the points
of the unfolding which lie neither on `S_out` nor on the segment `S_in` which ends at the
corner: at least the distance of `x̃` from the final corner of `S_out`, or at least `δ(C)`. -/
theorem IsSegment.min_le_dist_out [NeZero n] {h i j i' j' : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    {t : ℝ} (ht : (i : ℝ) ≤ t) (htj : t ≤ j)
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) : min (j - t) C.separation ≤ dist (C.point t) y := by
  by_cases hrel : ∃ m₁ m₂, (m₁ = i ∨ m₁ = j) ∧ (m₂ = i' ∨ m₂ = j') ∧
      ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ
  · obtain ⟨m₁, m₂, hm₁, hm₂, hx⟩ := hrel
    obtain ⟨τ', hτ', hτj', rfl⟩ := hy
    obtain ⟨ρ, hρ, hcase⟩ :=
      s.exists_point_of_related s' sh.isCornerAt_left sh.lt hm₁ hm₂ hx hτ' hτj'
    rw [← hρ] at hin hout ⊢
    rcases hcase with ⟨h1, h2⟩ | ⟨j₂, sj, h1, h2⟩ | ⟨h', sh', h1, h2⟩
    · exact (hout (mem_segSet_zero h1 h2)).elim
    · rw [dist_comm]
      exact (min_le_left _ _).trans (s.sub_le_two_mul_dist_point sj ht htj h1 h2).2.1
    · obtain rfl := sh.eq_of_right sh'
      exact (hin (mem_segSet_zero h1 h2)).elim
  · exact (min_le_right _ _).trans
      (s.separation_le_dist_of_not s' k hrel (mem_segSet_zero ht htj) hy)

/-- **[WL] `lem:corner-isolation`**, a bond of `S_in`: a site `x̃_m` of the segment `S_in` in its
second half, `2 (m - h) ≥ i - h`, is at distance at least `min(s(C)/2, δ(C))` from the points of
the unfolding which lie neither on `S_in` nor on `S_out`. -/
theorem IsSegment.corner_isolation_in [NeZero n] {h i j i' j' m : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hm : m ≤ i) (hhalf : i - h ≤ 2 * (m - h))
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) :
    min ((C.shortestSegment : ℝ) / 2) C.separation ≤ dist (C.point (m : ℝ)) y := by
  have hs : C.shortestSegment ≤ i - h := C.shortestSegment_le (Or.inl ⟨h, i, sh, rfl⟩)
  have hhm : h ≤ m := by
    have := sh.lt
    omega
  have h1 : (C.shortestSegment : ℝ) / 2 ≤ (m : ℝ) - h := by
    have : (C.shortestSegment : ℝ) ≤ 2 * ((m - h : ℕ) : ℝ) := by exact_mod_cast hs.trans hhalf
    rw [Nat.cast_sub hhm] at this
    linarith
  exact (min_le_min h1 le_rfl).trans
    (sh.min_le_dist_in s s' (by exact_mod_cast hhm) (by exact_mod_cast hm) hy hin hout)

/-- **[WL] `lem:corner-isolation`**, a bond of `S_out`: a site `x̃_m` of the segment `S_out` in
its first half, `2 (j - m) ≥ j - i`, is at distance at least `min(s(C)/2, δ(C))` from the points
of the unfolding which lie neither on `S_in` nor on `S_out`. -/
theorem IsSegment.corner_isolation_out [NeZero n] {h i j i' j' m : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hm : i ≤ m) (hhalf : j - i ≤ 2 * (j - m))
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) :
    min ((C.shortestSegment : ℝ) / 2) C.separation ≤ dist (C.point (m : ℝ)) y := by
  have hs : C.shortestSegment ≤ j - i := C.shortestSegment_le (Or.inl ⟨i, j, s, rfl⟩)
  have hmj : m ≤ j := by
    have := s.lt
    omega
  have h1 : (C.shortestSegment : ℝ) / 2 ≤ (j : ℝ) - m := by
    have : (C.shortestSegment : ℝ) ≤ 2 * ((j - m : ℕ) : ℝ) := by exact_mod_cast hs.trans hhalf
    rw [Nat.cast_sub hmj] at this
    linarith
  exact (min_le_min h1 le_rfl).trans
    (sh.min_le_dist_out s s' (by exact_mod_cast hm) (by exact_mod_cast hmj) hy hin
      hout)

/-- **[WL] `lem:small-cubes`**, the segments: a point of the unfolding closer than `δ(C)` to a
point of a segment `S` lies on `S`, on the segment after `S`, or on the segment before `S`.
The segment `S` is not the first segment of the lift (there is a corner `x̃_{c₀}` before it), so
that the segment before `S` is a segment of the lift; every segment is of this kind after one
turn (`IsSegment.add_perimeter`).  A
cube of side less than `δ(C)` therefore meets one segment or two adjacent segments of the
unfolding ("two segments which meet `Q` are within `ℓ^∞`-distance `t < δ(C)` of each other, so
they are equal or adjacent"). -/
theorem IsSegment.exists_point_of_dist_lt [NeZero n] {i j i' j' c₀ : ℕ} {k : Fin 4 → ℤ}
    (s : C.IsSegment i j) (s' : C.IsSegment i' j') (hc₀ : C.IsCornerAt c₀) (hc₀i : c₀ < i)
    {x y : Fin 4 → ℝ} (hx : x ∈ C.segSet i j 0) (hy : y ∈ C.segSet i' j' k)
    (hlt : dist x y < C.separation) :
    ∃ ρ : ℝ, C.point ρ = y ∧
      (((i : ℝ) ≤ ρ ∧ ρ ≤ j) ∨ (∃ j₂, C.IsSegment j j₂ ∧ (j : ℝ) ≤ ρ ∧ ρ ≤ j₂) ∨
        ∃ h, C.IsSegment h i ∧ (h : ℝ) ≤ ρ ∧ ρ ≤ i) := by
  by_cases hrel : ∃ m₁ m₂, (m₁ = i ∨ m₁ = j) ∧ (m₂ = i' ∨ m₂ = j') ∧
      ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * k μ
  · obtain ⟨m₁, m₂, hm₁, hm₂, hx'⟩ := hrel
    obtain ⟨τ', hτ', hτj', rfl⟩ := hy
    exact s.exists_point_of_related s' hc₀ hc₀i hm₁ hm₂ hx' hτ' hτj'
  · exact absurd (s.separation_le_dist_of_not s' k hrel hx hy) (not_le.2 hlt)

/-- `r(C) ≤ min(s(C)/2, δ(C))`, by the definition of the corner isolation. -/
theorem cornerIsolation_le_min (C : Loop n) :
    C.cornerIsolation ≤ min ((C.shortestSegment : ℝ) / 2) C.separation := by
  unfold cornerIsolation
  exact le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))

/-- [WL] `lem:corner-isolation` with the corner isolation: a bond of `S_in` assigned to the
corner is at distance at least `r(C)` from the points of the unfolding off the two segments. -/
theorem IsSegment.cornerIsolation_le_dist_in [NeZero n] {h i j i' j' m : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hm : m ≤ i) (hhalf : i - h ≤ 2 * (m - h))
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) : C.cornerIsolation ≤ dist (C.point (m : ℝ)) y :=
  C.cornerIsolation_le_min.trans (sh.corner_isolation_in s s' hm hhalf hy hin hout)

/-- [WL] `lem:corner-isolation` with the corner isolation: a bond of `S_out` assigned to the
corner is at distance at least `r(C)` from the points of the unfolding off the two segments. -/
theorem IsSegment.cornerIsolation_le_dist_out [NeZero n] {h i j i' j' m : ℕ} {k : Fin 4 → ℤ}
    (sh : C.IsSegment h i) (s : C.IsSegment i j) (s' : C.IsSegment i' j')
    (hm : i ≤ m) (hhalf : j - i ≤ 2 * (j - m))
    {y : Fin 4 → ℝ} (hy : y ∈ C.segSet i' j' k) (hin : y ∉ C.segSet h i 0)
    (hout : y ∉ C.segSet i j 0) : C.cornerIsolation ≤ dist (C.point (m : ℝ)) y :=
  C.cornerIsolation_le_min.trans (sh.corner_isolation_out s s' hm hhalf hy hin hout)

end Loop

end WilsonLoop

end CoreLean
