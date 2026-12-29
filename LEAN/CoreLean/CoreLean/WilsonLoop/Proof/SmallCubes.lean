module

public import CoreLean.WilsonLoop.Proof.LoopDistance

/-!
# Small cubes

"A cube which is smaller than the separation sees at most one corner of the loop, and the
counts become those of a bent line" ([WL], before `lem:small-cubes`).  This file proves the count of
the sites of [WL] `lem:small-cubes`, in the form of [WL] `prop:loops-on-torus`(v) for loops on the
torus: a set of `ℓ^∞`-diameter at most `t < δ(C)` in `ℝ⁴`, for instance a closed cube of side `t`,
contains at most `2 t + 1` sites of the unfolding of `C`, counted as sites of `C`.

The proof is that of [WL].  Two points of the set are closer than `δ(C)`, so that the sites in
the set lie on one segment of the unfolding or on two adjacent ones
(`CoreLean.WilsonLoop.Loop.IsSegment.exists_point_of_dist_lt`): all of them lie on three
consecutive segments `x̃_h → x̃_i → x̃_j → x̃_{j₂}` of a lift, and the first and the third are
at distance at least `δ(C)`.  On one segment, or on two adjacent ones, the arc between two
sites is at most twice their distance ("on two consecutive segments the chord–arc constant is
`2`"), so that the arc lengths of the sites in the set lie in an interval of length `2 t`.

## Main results

* `CoreLean.WilsonLoop.card_le_of_forall_le_add`: a set of natural numbers of diameter at most
  `D` has at most `D + 1` elements.
* `CoreLean.WilsonLoop.Loop.exists_isCornerAt_lt_mem_segSet`: every point of the unfolding of a
  loop with corners lies on a segment of the unfolding which is not the first one of the lift.
* `CoreLean.WilsonLoop.Loop.sub_le_two_mul_dist_of_isSegment`: on three consecutive segments,
  the arc between two points closer than `δ(C)` is at most twice their distance.
* `CoreLean.WilsonLoop.Loop.card_sites_le_of_dist_le`: [WL] `lem:small-cubes`, the count of the
  sites.

## Implementation notes

The set is given by the translates `x̃_m + n k(m)` of the lifted sites `x̃_m`, `m ∈ S`, which
lie in it; the hypothesis is that these points are pairwise at `ℓ^∞`-distance at most `t`.
For a loop without corners, the sites in such a set lie on one line and are at most `t + 1`;
this case is not treated here.  The other assertions of [WL] `lem:small-cubes` (that the
intersection with the cube is an arc, and the count `2 t + 2` of the bonds which meet the cube)
are not proved here.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- A finite set of natural numbers any two of which differ by at most `D` has at most `D + 1`
elements. -/
theorem card_le_of_forall_le_add (R : Finset ℕ) (D : ℕ) (h : ∀ a ∈ R, ∀ b ∈ R, a ≤ b + D) :
    R.card ≤ D + 1 := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp
  have hsub : R ⊆ Finset.Icc (R.min' hne) (R.min' hne + D) := fun b hb ↦
    Finset.mem_Icc.2 ⟨R.min'_le b hb, h b hb _ (R.min'_mem hne)⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Nat.card_Icc]
  omega

namespace Loop

variable {C : Loop n}

/-- Every point of the unfolding of a loop with corners lies on a segment of the unfolding
which begins after a corner of the lift: the segment one turn later, translated back by the
winding. -/
theorem exists_isCornerAt_lt_mem_segSet [NeZero n] (hex : ∃ i, C.IsCornerAt i) {t : ℝ}
    (ht : 0 ≤ t) (k : Fin 4 → ℤ) :
    ∃ c i j k', C.IsCornerAt c ∧ c < i ∧ C.IsSegment i j ∧
      C.point t + periodShift n k ∈ C.segSet i j k' := by
  obtain ⟨i, j, l, s, τ, hτ1, hτ2, e⟩ := C.exists_mem_segSet hex ht k
  have hP := C.perimeter_pos
  refine ⟨i, i + C.perimeter, j + C.perimeter, l - C.winding, s.isCornerAt_left,
    by simp only [perimeter]; omega, s.add_perimeter, τ + C.perimeter, by push_cast; linarith,
    by push_cast; linarith, ?_⟩
  rw [e, C.point_add_perimeter ((Nat.cast_nonneg i).trans hτ1), add_assoc, ← periodShift_add,
    add_sub_cancel]

/-- On three consecutive segments `x̃_h → x̃_i → x̃_j → x̃_{j₂}` within one turn, the arc
between two points closer than `δ(C)` is at most twice their `ℓ^∞`-distance: they lie on one
segment or on two adjacent ones, since the first and the third segment are at distance at least
`δ(C)`. -/
theorem sub_le_two_mul_dist_of_isSegment [NeZero n] {h i j j₂ : ℕ} (sh : C.IsSegment h i)
    (s : C.IsSegment i j) (s₂ : C.IsSegment j j₂) (hj₂ : j₂ < h + C.perimeter) {u v : ℝ}
    (hu : (h : ℝ) ≤ u) (huv : u ≤ v) (hv : v ≤ j₂)
    (hδ : dist (C.point v) (C.point u) < C.separation) :
    v - u ≤ 2 * dist (C.point v) (C.point u) := by
  have hd0 := dist_nonneg (x := C.point v) (y := C.point u)
  have hi : (h : ℝ) ≤ i := by exact_mod_cast sh.lt.le
  have hij : (i : ℝ) ≤ j := by exact_mod_cast s.lt.le
  have hj : (j : ℝ) ≤ j₂ := by exact_mod_cast s₂.lt.le
  -- two points on one segment
  have one : ∀ {a b : ℕ}, C.IsSegment a b → (a : ℝ) ≤ u → v ≤ b →
      v - u ≤ 2 * dist (C.point v) (C.point u) := fun {a b} sab hau hvb ↦ by
    have := sab.abs_sub_le_dist hau (huv.trans hvb) (hau.trans huv) hvb
    rw [dist_comm] at this
    linarith [le_abs_self (v - u)]
  rcases le_total v i with hvi | hiv
  · exact one sh hu hvi
  rcases le_total u i with hui | hiu
  · rcases le_total v j with hvj | hjv
    · exact (sh.sub_le_two_mul_dist_point s hu hui hiv hvj).2.2
    · -- the first and the third segment are not adjacent
      exfalso
      have hnot : ¬ ∃ m₁ m₂, (m₁ = h ∨ m₁ = i) ∧ (m₂ = j ∨ m₂ = j₂) ∧
          ∀ μ, C.liftSite m₁ μ = C.liftSite m₂ μ + n * (0 : Fin 4 → ℤ) μ := by
        rintro ⟨m₁, m₂, hm₁, hm₂, he⟩
        have hmod := C.mod_eq_of_liftSite_add_eq (k := 0) (k' := 0) (m := m₁) (m' := m₂)
          fun μ ↦ by rw [he μ]; simp
        have := sh.lt
        have := s.lt
        have := s₂.lt
        have hPl : C.perimeter = C.bonds.length := rfl
        exact mod_ne_of_lt_of_lt (P := C.bonds.length) (a := m₁) (b := m₂) (by omega)
          (by omega) hmod
      have hx : C.point u ∈ C.segSet h i 0 := ⟨u, hu, hui, by rw [periodShift_zero, add_zero]⟩
      have hy : C.point v ∈ C.segSet j j₂ 0 := ⟨v, hjv, hv, by rw [periodShift_zero, add_zero]⟩
      have := sh.separation_le_dist_of_not s₂ 0 hnot hx hy
      rw [dist_comm] at this
      linarith
  · rcases le_total v j with hvj | hjv
    · exact one s hiu hvj
    rcases le_total u j with huj | hju
    · exact (s.sub_le_two_mul_dist_point s₂ hiu huj hjv hv).2.2
    · exact one s₂ hju hv

/-- **[WL] `lem:small-cubes`**, the count of the sites, in the form of
[WL] `prop:loops-on-torus`(v): let `C` be a loop with corners and `t` an integer with
`t < δ(C)`.  A set of `ℓ^∞`-diameter at most `t` in `ℝ⁴`, for instance a closed cube of side
`t`, contains at most `2 t + 1` sites of `C`: if the translates `x̃_m + n k(m)`, `m ∈ S`, of
lifted sites with distinct indices `m < P(C)` are pairwise at distance at most `t`, then `S`
has at most `2 t + 1` elements. -/
theorem card_sites_le_of_dist_le [NeZero n] (hex : ∃ i, C.IsCornerAt i) {t : ℕ}
    (htδ : (t : ℝ) < C.separation) (S : Finset ℕ) (hS : ∀ m ∈ S, m < C.perimeter)
    (k : ℕ → Fin 4 → ℤ)
    (hd : ∀ m ∈ S, ∀ m' ∈ S, dist (C.point m + periodShift n (k m))
      (C.point m' + periodShift n (k m')) ≤ t) :
    S.card ≤ 2 * t + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · simp
  obtain ⟨c₀, i, j, l, hc₀, hc₀i, s, hx⟩ :=
    C.exists_isCornerAt_lt_mem_segSet hex (Nat.cast_nonneg m₀) (k m₀)
  obtain ⟨h, sh, -⟩ := hc₀.exists_isSegment_before s.isCornerAt_left hc₀i
  obtain ⟨j₂, s₂⟩ := s.isCornerAt_right.exists_isSegment
  have hhi := sh.lt
  have hij := s.lt
  have hjj := s₂.lt
  -- the three segments lie within one turn
  have hj₂ : j₂ < h + C.perimeter := by
    obtain ⟨c₂, c₃, c₄, h12, h23, h34, h4, h₂, h₃, h₄⟩ := exists_four_corners sh.isCornerAt_left
    have e1 : i ≤ c₂ := by
      by_contra hc
      exact sh.not_isCornerAt h12 (not_le.1 hc) h₂
    have e2 : j ≤ c₃ := by
      by_contra hc
      exact s.not_isCornerAt (by omega) (not_le.1 hc) h₃
    have e3 : j₂ ≤ c₄ := by
      by_contra hc
      exact s₂.not_isCornerAt (by omega) (not_le.1 hc) h₄
    omega
  have hx' : C.point m₀ + periodShift n (k m₀) - periodShift n l ∈ C.segSet i j 0 :=
    mem_segSet_iff.1 hx
  -- every site of `S`, translated by `-n l`, is a site of the lift with an index in `[h, j₂]`
  have key : ∀ m ∈ S, ∃ ρ : ℕ, h ≤ ρ ∧ ρ ≤ j₂ ∧ ρ % C.perimeter = m % C.perimeter ∧
      C.point ρ = C.point m + periodShift n (k m) - periodShift n l := by
    intro m hm
    obtain ⟨i', j', k', s', hy⟩ := C.exists_mem_segSet hex (Nat.cast_nonneg m) (k m)
    have hy' : C.point m + periodShift n (k m) - periodShift n l ∈ C.segSet i' j' (k' - l) := by
      obtain ⟨τ, h1, h2, e⟩ := hy
      refine ⟨τ, h1, h2, ?_⟩
      rw [e]
      funext μ
      simp only [Pi.sub_apply, Pi.add_apply, periodShift]
      push_cast
      ring
    have hlt : dist (C.point m₀ + periodShift n (k m₀) - periodShift n l)
        (C.point m + periodShift n (k m) - periodShift n l) < C.separation := by
      rw [dist_sub_right]
      exact (hd m₀ hm₀ m hm).trans_lt htδ
    obtain ⟨ρ, hρ, hcases⟩ := s.exists_point_of_dist_lt s' hc₀ hc₀i hx' hy' hlt
    have hz : ∀ μ, C.point ρ μ = ((C.liftSite m μ + n * (k m μ - l μ) : ℤ) : ℝ) := by
      intro μ
      rw [hρ]
      simp only [Pi.sub_apply, Pi.add_apply, periodShift, C.point_natCast]
      push_cast
      ring
    obtain ⟨r, hr1, hr2, rfl⟩ : ∃ r : ℕ, h ≤ r ∧ r ≤ j₂ ∧ ρ = r := by
      rcases hcases with ⟨h1, h2⟩ | ⟨j₃, s₃, h1, h2⟩ | ⟨h', sh', h1, h2⟩
      · obtain ⟨r, r1, r2, rfl⟩ := s.exists_nat_of_point_eq h1 h2 hz
        exact ⟨r, by omega, by omega, rfl⟩
      · obtain rfl := s₂.eq_of_left s₃
        obtain ⟨r, r1, r2, rfl⟩ := s₂.exists_nat_of_point_eq h1 h2 hz
        exact ⟨r, by omega, r2, rfl⟩
      · obtain rfl := sh.eq_of_right sh'
        obtain ⟨r, r1, r2, rfl⟩ := sh.exists_nat_of_point_eq h1 h2 hz
        exact ⟨r, r1, by omega, rfl⟩
    refine ⟨r, hr1, hr2, C.mod_eq_of_liftSite_add_eq (k := 0) (k' := k m - l) fun μ ↦ ?_, hρ⟩
    have := hz μ
    rw [C.point_natCast] at this
    simp only [Pi.zero_apply, mul_zero, add_zero, Pi.sub_apply]
    exact_mod_cast this
  choose! ρ hρh hρj hρmod hρpt using key
  have hinj : Set.InjOn ρ S := fun m hm m' hm' e ↦ by
    have h1 := hρmod m hm
    have h2 := hρmod m' hm'
    rw [e, h2, Nat.mod_eq_of_lt (hS m' hm'), Nat.mod_eq_of_lt (hS m hm)] at h1
    exact h1.symm
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_forall_le_add _ _ ?_
  simp only [Finset.mem_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rcases le_total (ρ a) (ρ b) with hab | hba
  · omega
  have hdist : dist (C.point (ρ a)) (C.point (ρ b)) ≤ t := by
    rw [hρpt a ha, hρpt b hb, dist_sub_right]
    exact hd a ha b hb
  have := sub_le_two_mul_dist_of_isSegment sh s s₂ hj₂ (u := ρ b) (v := ρ a)
    (by exact_mod_cast hρh b hb) (by exact_mod_cast hba) (by exact_mod_cast hρj a ha)
    (hdist.trans_lt htδ)
  have h' : ((ρ a : ℕ) : ℝ) ≤ ρ b + 2 * t := by linarith
  exact_mod_cast h'

end Loop

end WilsonLoop

end CoreLean
