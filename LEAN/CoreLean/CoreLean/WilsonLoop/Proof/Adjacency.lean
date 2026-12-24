module

public import CoreLean.WilsonLoop.Proof.BentPath

@[expose] public section

/-!
# The segments of the unfolding of a loop: periodicity and parametrisation

The unfolding of a loop on the torus is the preimage of the loop in `ℝ⁴`, and its segments are
the lifts of the segments of the loop, translated by the periods ([WL] Section 2.5).  This file
collects the facts about the parametrisation of the lift by arc length which relate two segments
of the unfolding that lie over the same segment of the loop, or over two adjacent ones.  They
are used for the upper bound on the chord–arc constant.

## Main results

* `CoreLean.WilsonLoop.Loop.IsCornerAt.of_mod_eq`: the corners are periodic in the index.
* `CoreLean.WilsonLoop.Loop.exists_isSegment_of_le`: every arc length beyond a corner lies on a
  segment.
* `CoreLean.WilsonLoop.Loop.IsCornerAt.exists_isSegment_before`: a corner which is not the first
  one ends a segment.
* `CoreLean.WilsonLoop.Loop.IsSegment.sub_eq_of_mod_eq`,
  `CoreLean.WilsonLoop.Loop.IsSegment.sub_eq_of_mod_eq'`: two segments which begin, or end, over
  the same corner have the same number of bonds.
* `CoreLean.WilsonLoop.Loop.point_eq_point_add_of_mod_eq`: two lifts of the loop which agree at
  one site, up to a period, agree everywhere.
* `CoreLean.WilsonLoop.Loop.IsSegment.exists_nat_of_point_eq`: the points of a segment with
  integer coordinates are sites.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n}

/-- The corners are periodic in the index. -/
theorem IsCornerAt.of_mod_eq {c m : ℕ} (hc : C.IsCornerAt c) (hm : 1 ≤ m)
    (hmod : m % C.perimeter = c % C.perimeter) : C.IsCornerAt m := by
  rcases le_total c m with hle | hle
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    have : m = c + k * C.perimeter := by rw [mul_comm]; omega
    rw [this]
    exact hc.add_mul_perimeter k
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    have : c = m + k * C.perimeter := by rw [mul_comm]; omega
    exact IsCornerAt.of_add_mul_perimeter hm (this ▸ hc)

/-- Every arc length beyond a corner lies on a segment. -/
theorem exists_isSegment_of_le {c : ℕ} (hc : C.IsCornerAt c) {τ : ℝ} (hτ : (c : ℝ) ≤ τ) :
    ∃ i j, C.IsSegment i j ∧ c ≤ i ∧ (i : ℝ) ≤ τ ∧ τ ≤ j := by
  classical
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg c).trans hτ
  have hcf : c ≤ ⌊τ⌋₊ := Nat.le_floor hτ
  set i := Nat.findGreatest (fun x ↦ C.IsCornerAt x) ⌊τ⌋₊ with hi
  have hic : C.IsCornerAt i := Nat.findGreatest_spec (P := fun x ↦ C.IsCornerAt x) hcf hc
  have hile : i ≤ ⌊τ⌋₊ := Nat.findGreatest_le _
  have hci : c ≤ i := Nat.le_findGreatest hcf hc
  obtain ⟨j, hseg⟩ := hic.exists_isSegment
  have hj : ⌊τ⌋₊ < j := by
    by_contra hcon
    exact Nat.findGreatest_is_greatest (P := fun x ↦ C.IsCornerAt x) hseg.lt (not_lt.1 hcon)
      hseg.isCornerAt_right
  refine ⟨i, j, hseg, hci, (Nat.cast_le.2 hile).trans (Nat.floor_le hτ0), ?_⟩
  have h1 : τ < ⌊τ⌋₊ + 1 := Nat.lt_floor_add_one τ
  have h2 : (⌊τ⌋₊ : ℝ) + 1 ≤ j := by exact_mod_cast hj
  linarith

/-- A corner which is not the first corner of the lift ends a segment. -/
theorem IsCornerAt.exists_isSegment_before {c i : ℕ} (hc : C.IsCornerAt c)
    (hi : C.IsCornerAt i) (hci : c < i) : ∃ h, C.IsSegment h i ∧ c ≤ h := by
  classical
  have hci' : c ≤ i - 1 := by omega
  set h := Nat.findGreatest (fun x ↦ C.IsCornerAt x) (i - 1) with hh
  have hhc : C.IsCornerAt h := Nat.findGreatest_spec (P := fun x ↦ C.IsCornerAt x) hci' hc
  have hhle : h ≤ i - 1 := Nat.findGreatest_le _
  refine ⟨h, ⟨by omega, hhc, hi, fun m hm hmi ↦ ?_⟩, Nat.le_findGreatest hci' hc⟩
  exact Nat.findGreatest_is_greatest (P := fun x ↦ C.IsCornerAt x) hm (by omega)

/-- Two segments which begin over the same corner, one a number of turns after the other, end
over the same corner. -/
theorem IsSegment.eq_add_of_eq_add {i j i' j' c : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j') (hi : i' = i + c * C.perimeter) : j' = j + c * C.perimeter := by
  have hi1 : 1 ≤ i := s.one_le
  rcases lt_trichotomy j' (j + c * C.perimeter) with hlt | he | hgt
  · have hc : C.IsCornerAt (j' - c * C.perimeter) :=
      IsCornerAt.of_add_mul_perimeter (c := c) (by have := s'.lt; omega)
        (by rw [Nat.sub_add_cancel (by have := s'.lt; omega)]; exact s'.isCornerAt_right)
    exact (s.not_isCornerAt (by have := s'.lt; omega) (by have := s.lt; omega) hc).elim
  · exact he
  · exact (s'.not_isCornerAt (by have := s.lt; omega) hgt
      (s.isCornerAt_right.add_mul_perimeter c)).elim

/-- Two segments which end over the same corner, one a number of turns after the other, begin
over the same corner. -/
theorem IsSegment.eq_add_of_eq_add' {i j i' j' c : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j') (hj : j' = j + c * C.perimeter) : i' = i + c * C.perimeter := by
  have hi1 : 1 ≤ i := s.one_le
  rcases lt_trichotomy i' (i + c * C.perimeter) with hlt | he | hgt
  · exact (s'.not_isCornerAt hlt (by have := s.lt; omega) (s.2.1.add_mul_perimeter c)).elim
  · exact he
  · have hc : C.IsCornerAt (i' - c * C.perimeter) :=
      IsCornerAt.of_add_mul_perimeter (c := c) (by omega)
        (by rw [Nat.sub_add_cancel (by omega)]; exact s'.isCornerAt_left)
    exact (s.not_isCornerAt (by omega) (by have := s'.lt; omega) hc).elim

/-- Two segments which begin over the same corner of the loop have the same number of bonds. -/
theorem IsSegment.sub_eq_of_mod_eq {i j i' j' : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j') (hmod : i % C.perimeter = i' % C.perimeter) :
    j - i = j' - i' := by
  rcases le_total i i' with hle | hle
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    have hi : i' = i + k * C.perimeter := by rw [mul_comm]; omega
    have := s.eq_add_of_eq_add s' hi
    have := s.lt
    omega
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    have hi : i = i' + k * C.perimeter := by rw [mul_comm]; omega
    have := s'.eq_add_of_eq_add s hi
    have := s'.lt
    omega

/-- Two segments which end over the same corner of the loop have the same number of bonds. -/
theorem IsSegment.sub_eq_of_mod_eq' {i j i' j' : ℕ} (s : C.IsSegment i j)
    (s' : C.IsSegment i' j') (hmod : j % C.perimeter = j' % C.perimeter) :
    j - i = j' - i' := by
  rcases le_total j j' with hle | hle
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    have hj : j' = j + k * C.perimeter := by rw [mul_comm]; omega
    have := s.eq_add_of_eq_add' s' hj
    have := s.lt
    omega
  · obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    have hj : j = j' + k * C.perimeter := by rw [mul_comm]; omega
    have := s'.eq_add_of_eq_add' s hj
    have := s'.lt
    omega

/-- A segment recurs after one turn. -/
theorem IsSegment.add_perimeter {i j : ℕ} (s : C.IsSegment i j) :
    C.IsSegment (i + C.perimeter) (j + C.perimeter) := by
  refine ⟨Nat.add_lt_add_right s.lt _, s.isCornerAt_left.add_perimeter,
    s.isCornerAt_right.add_perimeter, fun m him hmj hm ↦ ?_⟩
  have h1 := s.one_le
  have hc : C.IsCornerAt (m - C.perimeter) :=
    IsCornerAt.of_add_mul_perimeter (c := 1) (by omega)
      (by rw [one_mul, Nat.sub_add_cancel (by omega)]; exact hm)
  exact s.not_isCornerAt (by omega) (by omega) hc

/-- The segment of the unfolding one turn later is the segment translated by the period
`n w(C)`. -/
theorem add_periodShift_winding_mem_segSet_iff [NeZero n] {i j : ℕ} {k : Fin 4 → ℤ}
    {x : Fin 4 → ℝ} :
    x + periodShift n C.winding ∈ C.segSet (i + C.perimeter) (j + C.perimeter) k ↔
      x ∈ C.segSet i j k := by
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  constructor
  · rintro ⟨t, hit, htj, e⟩
    rw [Nat.cast_add] at hit htj
    refine ⟨t - C.perimeter, by linarith, by linarith, ?_⟩
    have hp := C.point_add_perimeter (t := t - C.perimeter) (by linarith)
    rw [sub_add_cancel] at hp
    rw [hp, add_right_comm] at e
    exact add_right_cancel e
  · rintro ⟨t, hit, htj, rfl⟩
    refine ⟨t + C.perimeter, by rw [Nat.cast_add]; linarith, by rw [Nat.cast_add]; linarith, ?_⟩
    rw [C.point_add_perimeter (hi0.trans hit), add_right_comm]

/-- After `c` turns the lift of a loop is translated by `c` periods. -/
theorem point_add_mul_perimeter [NeZero n] (C : Loop n) {u : ℝ} (hu : 0 ≤ u) (c : ℕ)
    (μ : Fin 4) :
    C.point (u + (c * C.perimeter : ℕ)) μ = C.point u μ + n * (c * C.winding μ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : u + ((c + 1) * C.perimeter : ℕ) = u + (c * C.perimeter : ℕ) + C.perimeter := by
      push_cast
      ring
    have h2 := congrFun (C.point_add_perimeter (t := u + (c * C.perimeter : ℕ))
      (by positivity)) μ
    rw [h1, h2, Pi.add_apply, ih]
    simp only [periodShift]
    push_cast
    ring

/-- Two lifts of the loop which agree at one site, up to a period of the torus, agree
everywhere: if `x̃_a = x̃_{a'} + n k` with `a ≡ a'` modulo the perimeter, then the point at the
arc length `u` is the point at `u + (a' - a)` translated by `n k`. -/
theorem point_eq_point_add_of_mod_eq [NeZero n] {a a' : ℕ} {k : Fin 4 → ℤ}
    (hmod : a % C.perimeter = a' % C.perimeter)
    (hx : ∀ μ, C.liftSite a μ = C.liftSite a' μ + n * k μ) {u u' : ℝ} (hu : 0 ≤ u)
    (hu' : 0 ≤ u') (huu' : u' - u = (a' : ℝ) - a) : C.point u = C.point u' + periodShift n k := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  funext μ
  simp only [Pi.add_apply, periodShift]
  rcases le_total a a' with hle | hle
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    have ha : a' = a + c * C.perimeter := by rw [mul_comm]; omega
    have haR : (a' : ℝ) = a + (c * C.perimeter : ℕ) := by exact_mod_cast ha
    have h1 := C.point_add_mul_perimeter hu c μ
    have h2 := C.point_add_mul_perimeter (Nat.cast_nonneg a) c μ
    rw [← haR, C.point_natCast, C.point_natCast] at h2
    have h3 : (C.liftSite a μ : ℝ) = C.liftSite a' μ + n * k μ := by exact_mod_cast hx μ
    have hu'eq : u' = u + (c * C.perimeter : ℕ) := by linarith
    rw [hu'eq, h1]
    linarith
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    have ha : a = a' + c * C.perimeter := by rw [mul_comm]; omega
    have haR : (a : ℝ) = a' + (c * C.perimeter : ℕ) := by exact_mod_cast ha
    have h1 := C.point_add_mul_perimeter hu' c μ
    have h2 := C.point_add_mul_perimeter (Nat.cast_nonneg a') c μ
    rw [← haR, C.point_natCast, C.point_natCast] at h2
    have h3 : (C.liftSite a μ : ℝ) = C.liftSite a' μ + n * k μ := by exact_mod_cast hx μ
    have hueq : u = u' + (c * C.perimeter : ℕ) := by linarith
    rw [hueq, h1]
    linarith

/-- The points of a segment with integer coordinates are sites of the lift. -/
theorem IsSegment.exists_nat_of_point_eq {i j : ℕ} (s : C.IsSegment i j) {σ : ℝ}
    (hσ : (i : ℝ) ≤ σ) (hσj : σ ≤ j) {z : Fin 4 → ℤ} (hz : ∀ μ, C.point σ μ = z μ) :
    ∃ m : ℕ, i ≤ m ∧ m ≤ j ∧ σ = m := by
  have h := s.point_eq hσ hσj (C.orientAt i).1
  rw [hz] at h
  obtain ⟨d, hd⟩ : ∃ d : ℤ, σ - i = d := by
    rcases orientVec_apply_self (C.orientAt i) with hσ' | hσ'
    · exact ⟨z (C.orientAt i).1 - C.liftSite i (C.orientAt i).1, by
        rw [hσ'] at h
        push_cast at h ⊢
        linarith⟩
    · exact ⟨C.liftSite i (C.orientAt i).1 - z (C.orientAt i).1, by
        rw [hσ'] at h
        push_cast at h ⊢
        linarith⟩
  have hd0 : 0 ≤ d := by
    have : (0 : ℝ) ≤ d := by rw [← hd]; linarith
    exact_mod_cast this
  refine ⟨i + d.toNat, Nat.le_add_right _ _, ?_, ?_⟩
  · have h1 : (d : ℝ) ≤ (j : ℝ) - i := by rw [← hd]; linarith
    have h2 : ((d.toNat : ℤ) : ℝ) = d := by rw [Int.toNat_of_nonneg hd0]
    have h3 : ((i + d.toNat : ℕ) : ℝ) ≤ j := by
      push_cast
      have : ((d.toNat : ℕ) : ℝ) = d := by exact_mod_cast h2
      linarith
    exact_mod_cast h3
  · have h2 : ((d.toNat : ℕ) : ℝ) = d := by
      have : ((d.toNat : ℤ) : ℝ) = d := by rw [Int.toNat_of_nonneg hd0]
      exact_mod_cast this
    push_cast
    linarith

end Loop

end WilsonLoop

end CoreLean
