import CoreLean.WilsonLoop.Proof.LoopsOnTorus

/-!
# Loops of small diameter: the lengths of the loop in `ℤ⁴`

A loop on the torus `(ℤ / n ℤ)⁴` whose lift `C₀` to `ℤ⁴` is closed is the image of the loop `C₀`
of `ℤ⁴`, and [WL] `prop:loops-on-torus`(vii) says that, if `3 diam(C₀) < N`, the lengths of
the loop on the torus ([WL] `def:torus-lengths`) are those of `C₀` ([WL] `def:lengths`,
`def:chord-arc`): the separation, the corner isolation, the chord–arc constant, the distance
along the loop, and the periodic distance of two points is the `ℓ^∞`-distance of the
corresponding points of `C₀`.

This file defines the lengths of [WL] Sections 2.1–2.2 for the loop `C₀` of `ℤ⁴` and proves
[WL] `prop:loops-on-torus`(vii).

## Main definitions

The loop `C₀` of `ℤ⁴` is the lift `CoreLean.WilsonLoop.Loop.point` of a loop `C` on the torus
whose lift is closed, parametrised by arc length.  Any loop of `ℤ⁴` whose image on the torus is
`C` is a translate of `C₀` by a period, up to a cyclic shift of the indices, and the lengths
below do not depend on these choices.

* `CoreLean.WilsonLoop.Loop.liftSegments`: the segments of `C₀`, as closed subsets of `ℝ⁴`.
* `CoreLean.WilsonLoop.Loop.liftCorners`: the corners of `C₀`, as points of `ℝ⁴`.
* `CoreLean.WilsonLoop.Loop.liftSeparation`: the separation `δ(C₀)`, the least
  `ℓ^∞`-distance between two distinct non-adjacent segments of `C₀` ([WL] `def:lengths`).
* `CoreLean.WilsonLoop.Loop.liftCornerIsolation`: `r(C₀) = min(s(C₀)/2, δ(C₀), P(C₀)/8)`
  ([WL] `eq:corner-isolation`).  The shortest segment `s(C₀)` and the perimeter `P(C₀)` are
  `C.shortestSegment` and `C.perimeter`: the segments of `C₀` are the runs of bonds of one
  orientation, as for `C`.
* `CoreLean.WilsonLoop.Loop.LiftChordArcLE`: the bound `Λ(C₀) ≤ Λ` on the chord–arc constant
  `Λ(C₀) = sup d_C(x, y) / |x - y|_∞` ([WL] `def:chord-arc`).  The distance `d_C` along the
  loop is `CoreLean.WilsonLoop.Loop.arcDist` for `C` and for `C₀`.
* `CoreLean.WilsonLoop.Loop.liftDiam`: the `ℓ^∞`-diameter of `C₀`.

## Main results

* `CoreLean.WilsonLoop.torusDist_eq_dist`: the periodic distance of two points less than
  `N / 2` apart is their `ℓ^∞`-distance.
* `CoreLean.WilsonLoop.Loop.LiftChordArcLE.two_le`: `Λ(C₀) ≥ 2`, the lower bound of
  [WL] `lem:chord-arc`.
* `CoreLean.WilsonLoop.Loop.torusDist_point_eq_dist`,
  `CoreLean.WilsonLoop.Loop.chordArcLE_iff_liftChordArcLE`,
  `CoreLean.WilsonLoop.Loop.separation_eq_liftSeparation`,
  `CoreLean.WilsonLoop.Loop.cornerIsolation_eq_liftCornerIsolation`:
  [WL] `prop:loops-on-torus`(vii).

## Implementation notes

As for `CoreLean.WilsonLoop.Loop.ChordArcLE`, the bound `Λ(C₀) ≤ Λ` is stated for all pairs of
arc lengths in `[0, P(C))`, including those of a pair of equal points.  Since the lift of a
loop of small diameter is injective on `[0, P(C))`, these pairs have `d_C = 0`; this follows
from `CoreLean.WilsonLoop.Loop.chordArcLE_max` and
`CoreLean.WilsonLoop.Loop.chordArcLE_iff_liftChordArcLE`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- A number of absolute value at most `N / 2` is a representative of least absolute value of
its class modulo `N`. -/
theorem abs_le_abs_sub_mul_of_abs_le_half {N d : ℝ} (hd : |d| ≤ N / 2) (z : ℤ) :
    |d| ≤ |d - N * z| := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    have hN : 0 ≤ N := by linarith [abs_nonneg d]
    have h2 : |N * z| - |d| ≤ |d - N * z| := by
      have := abs_sub_abs_le_abs_sub (N * z) d
      rwa [abs_sub_comm (N * z) d] at this
    rw [abs_mul, abs_of_nonneg hN] at h2
    nlinarith

/-- The periodic distance of two points at `ℓ^∞`-distance at most `N / 2` is their
`ℓ^∞`-distance. -/
theorem torusDist_eq_dist {N : ℕ} {x y : Fin 4 → ℝ} (h : dist x y ≤ N / 2) :
    torusDist N x y = dist x y := by
  refine le_antisymm (torusDist_le_dist N x y)
    ((dist_pi_le_iff (torusDist_nonneg N x y)).2 fun μ ↦ ?_)
  rw [Real.dist_eq]
  have hμ := dist_le_pi_dist x y μ
  rw [Real.dist_eq] at hμ
  exact (abs_le_abs_sub_mul_of_abs_le_half (hμ.trans h) _).trans
    (Finset.le_sup' (fun μ ↦ |(x μ - y μ) - N * round ((x μ - y μ) / N)|) (Finset.mem_univ μ))

/-- The translate by the zero period. -/
@[simp]
theorem periodShift_zero (n : ℕ) : periodShift n 0 = 0 := by
  funext μ
  simp [periodShift]

namespace Loop

variable {C : Loop n}

/-! ### The lift of a loop whose lift is closed -/

/-- The `ℓ^∞`-diameter `diam(C₀)` of the lift of a loop. -/
def liftDiam (C : Loop n) : ℝ := Metric.diam (C.point '' Set.Icc (0 : ℝ) (C.perimeter : ℝ))

/-- A loop has small diameter if its lift is closed and `3 diam(C₀) < N`. -/
theorem smallDiameter_iff :
    C.SmallDiameter ↔ C.liftSite C.perimeter = C.liftSite 0 ∧ 3 * C.liftDiam < n :=
  Iff.rfl

/-- On a loop whose lift is closed, every point of the lift is a point of its first turn. -/
theorem point_mem_image_of_closed [NeZero n] (h : C.liftSite C.perimeter = C.liftSite 0)
    {t : ℝ} (ht : 0 ≤ t) : C.point t ∈ C.point '' Set.Icc (0 : ℝ) C.perimeter := by
  have hP : (0 : ℝ) < C.perimeter := by exact_mod_cast C.perimeter_pos
  have hq : (⌊t / C.perimeter⌋₊ : ℝ) * C.perimeter ≤ t := by
    have := Nat.floor_le (div_nonneg ht hP.le)
    rwa [le_div_iff₀ hP] at this
  have hq' : t < ((⌊t / C.perimeter⌋₊ : ℝ) + 1) * C.perimeter := by
    have := Nat.lt_floor_add_one (t / C.perimeter)
    rwa [div_lt_iff₀ hP] at this
  refine ⟨t - ⌊t / C.perimeter⌋₊ * C.perimeter, ⟨by linarith, by linarith⟩, ?_⟩
  have hw : C.winding = 0 := (winding_eq_zero_iff (C := C)).2 h
  funext μ
  have := C.point_add_mul_perimeter (u := t - ⌊t / C.perimeter⌋₊ * C.perimeter) (by linarith)
    ⌊t / C.perimeter⌋₊ μ
  simp only [hw, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero] at this
  rw [← this]
  congr 1
  push_cast
  ring

/-- Two points of the lift of a loop whose lift is closed are at most `diam(C₀)` apart. -/
theorem dist_point_le_liftDiam [NeZero n] (h : C.liftSite C.perimeter = C.liftSite 0)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    dist (C.point t) (C.point t') ≤ C.liftDiam := by
  refine Metric.dist_le_diam_of_mem ?_ (C.point_mem_image_of_closed h ht)
    (C.point_mem_image_of_closed h ht')
  refine Metric.isBounded_iff.2 ⟨C.perimeter, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  have hP : (0 : ℝ) ≤ C.perimeter := Nat.cast_nonneg _
  exact (C.dist_point_le_arcDist_of_closed h hs.1 hs.2 hs'.1 hs'.2).trans
    ((C.arcDist_le_half s s').trans (by linarith))

/-- A loop whose lift is closed has a corner: a loop without corners is a straight line around
the torus. -/
theorem exists_isCornerAt_of_closed (h : C.liftSite C.perimeter = C.liftSite 0) :
    ∃ i, C.IsCornerAt i := by
  by_contra hno
  have h1 := congrFun (C.liftSite_of_no_corner hno C.perimeter) (C.orientAt 0).1
  rw [h] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, left_eq_add, mul_eq_zero,
    Nat.cast_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact C.perimeter_pos.ne' h1
  · rcases orientVec_apply_self (C.orientAt 0) with hσ | hσ <;> simp [hσ] at h1

/-! ### The periodic distance ([WL] `prop:loops-on-torus`(vii)) -/

/-- **[WL] `prop:loops-on-torus`(vii)**, the periodic distance: for a loop of small diameter,
the periodic distance `|x - y|_N` of two points of the loop is the `ℓ^∞`-distance of the
corresponding points of the loop `C₀` of `ℤ⁴`. -/
theorem torusDist_point_eq_dist [NeZero n] (hs : C.SmallDiameter) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') : torusDist n (C.point t) (C.point t') = dist (C.point t) (C.point t') := by
  have hD : 0 ≤ C.liftDiam := Metric.diam_nonneg
  have h3 : 3 * C.liftDiam < n := hs.2
  exact torusDist_eq_dist ((C.dist_point_le_liftDiam hs.1 ht ht').trans (by linarith))

/-! ### The chord–arc constant ([WL] `def:chord-arc`, `prop:loops-on-torus`(vii)) -/

/-- The bound `Λ(C₀) ≤ Λ` on the chord–arc constant
`Λ(C₀) = sup { d_C(x, y) / |x - y|_∞ : x ≠ y ∈ |C₀| }` of the loop `C₀` of `ℤ⁴`, the lift of
`C` ([WL] `def:chord-arc`). -/
def LiftChordArcLE (C : Loop n) (Λ : ℝ) : Prop :=
  ∀ t t' : ℝ, 0 ≤ t → t < C.perimeter → 0 ≤ t' → t' < C.perimeter →
    C.arcDist t t' ≤ Λ * dist (C.point t) (C.point t')

/-- The two sites next to a corner `x̃_c` of the lift are at `ℓ^∞`-distance at most `1`, since
the two bonds at the corner are perpendicular. -/
theorem IsCornerAt.dist_liftSite_le {c : ℕ} (hc : C.IsCornerAt c) :
    dist (C.point ((c - 1 : ℕ) : ℝ)) (C.point ((c + 1 : ℕ) : ℝ)) ≤ 1 := by
  have hc1 := hc.one_le
  have hdir := hc.dir_ne
  refine (dist_pi_le_iff zero_le_one).2 fun μ ↦ ?_
  have e1 := congrFun (C.liftSite_succ (c - 1)) μ
  have e2 := congrFun (C.liftSite_succ c) μ
  rw [Nat.sub_add_cancel hc1] at e1
  simp only [Pi.add_apply] at e1 e2
  rw [Real.dist_eq, C.point_natCast, C.point_natCast, e2, e1]
  have hσ1 := abs_le.1 (abs_orientVec_le (C.orientAt (c - 1)) μ)
  have hσ2 := abs_le.1 (abs_orientVec_le (C.orientAt c) μ)
  push_cast
  by_cases hμ : μ = (C.orientAt (c - 1)).1
  · have : orientVec (C.orientAt c) μ = 0 := orientVec_apply_ne _ (hμ ▸ hdir)
    rw [this, abs_le]
    push_cast
    constructor <;> linarith
  · have : orientVec (C.orientAt (c - 1)) μ = 0 := orientVec_apply_ne _ hμ
    rw [this, abs_le]
    push_cast
    constructor <;> linarith

/-- **[WL] `lem:chord-arc`**, the lower bound `Λ(C₀) ≥ 2`: at a corner `c` the sites before and
after `c` are at `ℓ^∞`-distance `1` and at the distance `2` along the loop, the other arc having
`P(C) - 2 ≥ 2` bonds. -/
theorem LiftChordArcLE.two_le [NeZero n] (h : C.liftSite C.perimeter = C.liftSite 0) {Λ : ℝ}
    (hΛ : C.LiftChordArcLE Λ) : 2 ≤ Λ := by
  classical
  obtain ⟨c₀, hc₀⟩ := C.exists_isCornerAt_of_closed h
  have hcm := mem_cornerIndices.1 hc₀.mod
  set c := (c₀ - 1) % C.perimeter + 1
  have hc : C.IsCornerAt c := hcm.2
  have hcP : c ≤ C.perimeter := hcm.1
  have hc1 : 1 ≤ c := hc.one_le
  have hP4 : 4 ≤ C.perimeter := by
    have := four_mul_shortestSegment_le ⟨c, hc⟩
    have := C.shortestSegment_pos
    omega
  have hP : (4 : ℝ) ≤ C.perimeter := by exact_mod_cast hP4
  have hd := hc.dist_liftSite_le
  have hc1R : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by push_cast [Nat.cast_sub hc1]; ring
  have hcPR : (c : ℝ) ≤ C.perimeter := by exact_mod_cast hcP
  have hc1R' : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  -- the arc distance of the two sites is `2`
  have key : ∀ t' : ℝ, 0 ≤ t' → t' < C.perimeter →
      C.point t' = C.point ((c + 1 : ℕ) : ℝ) → C.arcDist ((c - 1 : ℕ) : ℝ) t' = 2 → 2 ≤ Λ := by
    intro t' ht' htP' hpt harc
    have := hΛ _ t' (Nat.cast_nonneg _) (by rw [hc1R]; linarith) ht' htP'
    rw [harc, hpt] at this
    have hd0 := dist_nonneg (x := C.point ((c - 1 : ℕ) : ℝ)) (y := C.point ((c + 1 : ℕ) : ℝ))
    by_contra hlt
    push Not at hlt
    rcases le_total Λ 0 with hΛ0 | hΛ0
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hΛ0 hd0]
    · nlinarith [mul_le_mul_of_nonneg_left hd hΛ0]
  by_cases hlt : c + 1 < C.perimeter
  · refine key _ (Nat.cast_nonneg _) (by exact_mod_cast hlt) rfl ?_
    unfold arcDist
    rw [hc1R]
    push_cast
    rw [show (c : ℝ) - 1 - (c + 1) = -2 by ring, abs_neg, abs_two]
    exact min_eq_left (by linarith)
  · have hle : C.perimeter ≤ c + 1 := not_lt.1 hlt
    have hR : ((c + 1 : ℕ) : ℝ) - C.perimeter ≥ 0 := by
      have : (C.perimeter : ℝ) ≤ ((c + 1 : ℕ) : ℝ) := by exact_mod_cast hle
      linarith
    refine key (((c + 1 : ℕ) : ℝ) - C.perimeter) hR (by push_cast; linarith) ?_ ?_
    · have := C.point_add_perimeter_of_closed h hR
      rw [sub_add_cancel] at this
      exact this.symm
    · unfold arcDist
      rw [hc1R]
      push_cast
      rw [show (c : ℝ) - 1 - (c + 1 - C.perimeter) = C.perimeter - 2 by ring,
        abs_of_nonneg (by linarith), show (C.perimeter : ℝ) - (C.perimeter - 2) = 2 by ring]
      exact min_eq_right (by linarith)

/-- **[WL] `prop:loops-on-torus`(vii)**, the chord–arc constant: for a loop of small diameter,
`Λ(C) = Λ(C₀)`, that is, `Λ(C) ≤ Λ` if and only if `Λ(C₀) ≤ Λ`. -/
theorem chordArcLE_iff_liftChordArcLE [NeZero n] (hs : C.SmallDiameter) {Λ : ℝ} :
    C.ChordArcLE Λ ↔ C.LiftChordArcLE Λ := by
  constructor
  · rintro ⟨-, hΛ⟩ t t' ht htP ht' htP'
    rw [← C.torusDist_point_eq_dist hs ht ht']
    exact hΛ t t' ht htP ht' htP'
  · intro hΛ
    refine ⟨hΛ.two_le hs.1, fun t t' ht htP ht' htP' ↦ ?_⟩
    rw [C.torusDist_point_eq_dist hs ht ht']
    exact hΛ t t' ht htP ht' htP'

/-! ### The separation ([WL] `def:lengths`, `prop:loops-on-torus`(vii)) -/

/-- The segments of the loop `C₀` of `ℤ⁴`, the lift of `C`, as closed subsets of `ℝ⁴`: the
closed intervals between two consecutive corners ([WL] l.262). -/
def liftSegments (C : Loop n) : Set (Set (Fin 4 → ℝ)) :=
  {S | ∃ i j, C.IsSegment i j ∧ S = C.segSet i j 0}

/-- The corners of the loop `C₀` of `ℤ⁴`, as points of `ℝ⁴` ([WL] l.262). -/
def liftCorners (C : Loop n) : Set (Fin 4 → ℝ) := {x | ∃ i, C.IsCornerAt i ∧ x = C.point i}

/-- The `ℓ^∞`-distances between the points of two distinct non-adjacent segments of the loop
`C₀` of `ℤ⁴`, two segments being adjacent if they share a corner ([WL] l.288). -/
def liftSeparationDists (C : Loop n) : Set ℝ :=
  {d | ∃ S ∈ C.liftSegments, ∃ S' ∈ C.liftSegments, S ≠ S' ∧
    (¬ ∃ x ∈ C.liftCorners, x ∈ S ∧ x ∈ S') ∧ ∃ x ∈ S, ∃ y ∈ S', d = dist x y}

/-- The separation `δ(C₀)` of the loop `C₀` of `ℤ⁴`: the least `ℓ^∞`-distance between two
distinct non-adjacent segments of `C₀`, as closed subsets of `ℝ⁴` ([WL] `def:lengths`). -/
def liftSeparation (C : Loop n) : ℝ := sInf C.liftSeparationDists

/-- The corner isolation `r(C₀) = min(s(C₀)/2, δ(C₀), P(C₀)/8)` of the loop `C₀` of `ℤ⁴`
([WL] `eq:corner-isolation`). -/
def liftCornerIsolation (C : Loop n) : ℝ :=
  min ((C.shortestSegment : ℝ) / 2) (min C.liftSeparation ((C.perimeter : ℝ) / 8))

/-- A point lies on a segment of the unfolding if and only if its translate by the opposite
period lies on the corresponding segment of the lift. -/
theorem mem_segSet_iff {i j : ℕ} {k : Fin 4 → ℤ} {x : Fin 4 → ℝ} :
    x ∈ C.segSet i j k ↔ x - periodShift n k ∈ C.segSet i j 0 := by
  constructor
  · rintro ⟨t, h1, h2, rfl⟩
    exact ⟨t, h1, h2, by simp⟩
  · rintro ⟨t, h1, h2, e⟩
    rw [periodShift_zero, add_zero] at e
    exact ⟨t, h1, h2, sub_eq_iff_eq_add.1 e⟩

/-- For a loop of small diameter, two points of the lift do not differ by a nonzero period. -/
theorem eq_zero_of_point_eq [NeZero n] (hs : C.SmallDiameter) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') {k : Fin 4 → ℤ} (h : C.point t = C.point t' + periodShift n k) : k = 0 := by
  funext μ
  by_contra hk
  have h1 : (1 : ℝ) ≤ |(k μ : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hd := (dist_le_pi_dist (C.point t) (C.point t') μ).trans
    (C.dist_point_le_liftDiam hs.1 ht ht')
  rw [Real.dist_eq, h] at hd
  simp only [Pi.add_apply, periodShift, add_sub_cancel_left, abs_mul, Nat.abs_cast] at hd
  have hD : 0 ≤ C.liftDiam := Metric.diam_nonneg
  have h3 : 3 * C.liftDiam < n := hs.2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- For a loop whose lift is closed, two points of two different translates of the lift are at
distance at least `N - diam(C₀)`. -/
theorem sub_liftDiam_le_dist [NeZero n] (h : C.liftSite C.perimeter = C.liftSite 0) {t t' : ℝ}
    (ht : 0 ≤ t) (ht' : 0 ≤ t') {k k' : Fin 4 → ℤ} (hk : k ≠ k') :
    (n : ℝ) - C.liftDiam ≤ dist (C.point t + periodShift n k) (C.point t' + periodShift n k') := by
  obtain ⟨μ, hμ⟩ : ∃ μ, k μ ≠ k' μ := Function.ne_iff.1 hk
  have h1 : (1 : ℝ) ≤ |((k μ - k' μ : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hμ)
  have hd := (dist_le_pi_dist (C.point t) (C.point t') μ).trans
    (C.dist_point_le_liftDiam h ht ht')
  refine le_trans ?_ (dist_le_pi_dist _ _ μ)
  rw [Real.dist_eq] at hd ⊢
  simp only [Pi.add_apply, periodShift]
  have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * ((k μ - k' μ : ℤ) : ℝ))
    (-(C.point t μ - C.point t' μ))
  rw [abs_neg, show (n : ℝ) * ((k μ - k' μ : ℤ) : ℝ) - -(C.point t μ - C.point t' μ) =
    C.point t μ + n * k μ - (C.point t' μ + n * k' μ) by push_cast; ring, abs_mul,
    Nat.abs_cast] at h2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

/-- The loop `C₀` of `ℤ⁴` has two distinct non-adjacent segments at distance at most
`diam(C₀)`: of three consecutive segments, the first and the third have no corner in common,
because a loop with corners has at least four corners in each turn. -/
theorem exists_mem_liftSeparationDists_le [NeZero n]
    (h : C.liftSite C.perimeter = C.liftSite 0) :
    ∃ d ∈ C.liftSeparationDists, d ≤ C.liftDiam := by
  obtain ⟨c₁, hc₁⟩ := C.exists_isCornerAt_of_closed h
  obtain ⟨c₂, c₃, c₄, h12, h23, h34, h4, h₂, h₃, h₄⟩ := exists_four_corners hc₁
  obtain ⟨j₁, s₁⟩ := hc₁.exists_isSegment
  obtain ⟨j₂, s₂⟩ := s₁.isCornerAt_right.exists_isSegment
  obtain ⟨j₃, s₃⟩ := s₂.isCornerAt_right.exists_isSegment
  have hj₁ : j₁ ≤ c₂ := by
    by_contra hc
    exact s₁.not_isCornerAt h12 (not_le.1 hc) h₂
  have hj₂ : j₂ ≤ c₃ := by
    by_contra hc
    exact s₂.not_isCornerAt (by omega) (not_le.1 hc) h₃
  have hj₃ : j₃ ≤ c₄ := by
    by_contra hc
    have := s₂.lt
    exact s₃.not_isCornerAt (by omega) (not_le.1 hc) h₄
  have hlt₁ := s₁.lt
  have hlt₂ := s₂.lt
  have hlt₃ := s₃.lt
  -- the first and the third segment have no corner in common
  have hnadj : ¬ ∃ x ∈ C.liftCorners, x ∈ C.segSet c₁ j₁ 0 ∧ x ∈ C.segSet j₂ j₃ 0 := by
    rintro ⟨x, ⟨m, -, rfl⟩, ⟨τ, hτ1, hτ2, e1⟩, ⟨τ', hτ1', hτ2', e2⟩⟩
    rw [periodShift_zero, add_zero] at e1 e2
    obtain ⟨m₁, hm11, hm12, rfl⟩ := s₁.exists_nat_of_point_eq hτ1 hτ2 (z := C.liftSite m)
      fun μ ↦ by rw [← e1, C.point_natCast]
    obtain ⟨m₂, hm21, hm22, rfl⟩ := s₃.exists_nat_of_point_eq hτ1' hτ2' (z := C.liftSite m)
      fun μ ↦ by rw [← e2, C.point_natCast]
    have hmod := C.mod_eq_of_liftSite_add_eq (m := m₁) (m' := m₂) (k := 0) (k' := 0)
      fun μ ↦ by
        have a1 := congrFun e1 μ
        have a2 := congrFun e2 μ
        rw [C.point_natCast, C.point_natCast] at a1 a2
        have : (C.liftSite m₁ μ : ℝ) = C.liftSite m₂ μ := by rw [← a1, ← a2]
        simp only [Pi.zero_apply, mul_zero, add_zero]
        exact_mod_cast this
    have hPl : C.perimeter = C.bonds.length := rfl
    exact mod_ne_of_lt_of_lt (P := C.bonds.length) (by omega) (by omega) hmod
  have hx : C.point (c₁ : ℝ) ∈ C.segSet c₁ j₁ 0 :=
    ⟨c₁, le_rfl, by exact_mod_cast hlt₁.le, by rw [periodShift_zero, add_zero]⟩
  have hy : C.point (j₂ : ℝ) ∈ C.segSet j₂ j₃ 0 :=
    ⟨j₂, le_rfl, by exact_mod_cast hlt₃.le, by rw [periodShift_zero, add_zero]⟩
  refine ⟨_, ⟨_, ⟨c₁, j₁, s₁, rfl⟩, _, ⟨j₂, j₃, s₃, rfl⟩,
    fun e ↦ hnadj ⟨_, ⟨c₁, hc₁, rfl⟩, hx, e ▸ hx⟩, hnadj, _, hx, _, hy, rfl⟩,
    C.dist_point_le_liftDiam h (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-- The distances between the segments of the lift are bounded below. -/
theorem bddBelow_liftSeparationDists (C : Loop n) : BddBelow C.liftSeparationDists :=
  ⟨0, by
    rintro _ ⟨-, -, -, -, -, -, x, -, y, -, rfl⟩
    exact dist_nonneg⟩

/-- **[WL] `prop:loops-on-torus`(vii)**, the separation: for a loop of small diameter,
`δ(C) = δ(C₀)`.  Two segments of the same translate of `C₀` are at the distance of the
corresponding segments of `C₀`, and two segments of different translates are at distance at
least `N - diam(C₀) > 2 diam(C₀)`, while `C₀` has two non-adjacent segments at distance at most
`diam(C₀)`. -/
theorem separation_eq_liftSeparation [NeZero n] (hs : C.SmallDiameter) :
    C.separation = C.liftSeparation := by
  obtain ⟨d₀, hd₀, hd₀D⟩ := C.exists_mem_liftSeparationDists_le hs.1
  have hD : 0 ≤ C.liftDiam := Metric.diam_nonneg
  have h3 : 3 * C.liftDiam < n := hs.2
  -- every distance between two segments of the lift is one of the unfolding
  have hsub : C.liftSeparationDists ⊆ C.separationDists := by
    rintro d ⟨S, ⟨i, j, hseg, rfl⟩, S', ⟨i', j', hseg', rfl⟩, hne, hnadj, x, hx, y, hy, rfl⟩
    refine ⟨_, Or.inl ⟨i, j, 0, hseg, rfl⟩, _, Or.inl ⟨i', j', 0, hseg', rfl⟩, hne, ?_, x, hx,
      y, hy, rfl⟩
    rintro ⟨z, ⟨c, κ, hc, rfl⟩, ⟨τ, hτ1, hτ2, e1⟩, hz'⟩
    rw [periodShift_zero, add_zero] at e1
    have hκ : κ = 0 := C.eq_zero_of_point_eq hs ((Nat.cast_nonneg i).trans hτ1)
      (Nat.cast_nonneg c) e1.symm
    subst hκ
    obtain ⟨τ', hτ1', hτ2', e2⟩ := hz'
    exact hnadj ⟨_, ⟨c, hc, rfl⟩, ⟨τ, hτ1, hτ2, by simpa using e1⟩,
      ⟨τ', hτ1', hτ2', by simpa using e2⟩⟩
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨d₀, hd₀⟩ fun d hd ↦ csInf_le C.bddBelow_separationDists (hsub hd)
  · refine le_csInf ⟨_, C.natCast_mem_separationDists⟩ ?_
    rintro d ⟨S, hS, S', hS', hne, hnadj, x, hx, y, hy, rfl⟩
    rcases hS with ⟨i, j, k, hseg, rfl⟩ | ⟨hno, -⟩
    swap
    · exact (hno (C.exists_isCornerAt_of_closed hs.1)).elim
    rcases hS' with ⟨i', j', k', hseg', rfl⟩ | ⟨hno, -⟩
    swap
    · exact (hno (C.exists_isCornerAt_of_closed hs.1)).elim
    by_cases hk : k = k'
    · subst hk
      refine csInf_le C.bddBelow_liftSeparationDists ?_
      refine ⟨_, ⟨i, j, hseg, rfl⟩, _, ⟨i', j', hseg', rfl⟩, fun e ↦ hne ?_, ?_,
        x - periodShift n k, mem_segSet_iff.1 hx, y - periodShift n k, mem_segSet_iff.1 hy,
        (dist_sub_right x y _).symm⟩
      · ext z
        change z ∈ C.segSet i j k ↔ z ∈ C.segSet i' j' k
        rw [mem_segSet_iff (i := i) (k := k), mem_segSet_iff (i := i') (k := k), e]
      · rintro ⟨z, ⟨c, hc, rfl⟩, hz, hz'⟩
        refine hnadj ⟨C.point c + periodShift n k, ⟨c, k, hc, rfl⟩, ?_, ?_⟩
        · exact mem_segSet_iff.2 (by rw [add_sub_cancel_right]; exact hz)
        · exact mem_segSet_iff.2 (by rw [add_sub_cancel_right]; exact hz')
    · obtain ⟨τ, hτ1, -, rfl⟩ := hx
      obtain ⟨τ', hτ1', -, rfl⟩ := hy
      have := C.sub_liftDiam_le_dist hs.1 ((Nat.cast_nonneg i).trans hτ1)
        ((Nat.cast_nonneg i').trans hτ1') hk
      have := csInf_le C.bddBelow_liftSeparationDists hd₀
      unfold liftSeparation
      linarith

/-- **[WL] `prop:loops-on-torus`(vii)**, the corner isolation: for a loop of small diameter,
`r(C) = r(C₀)`. -/
theorem cornerIsolation_eq_liftCornerIsolation [NeZero n] (hs : C.SmallDiameter) :
    C.cornerIsolation = C.liftCornerIsolation := by
  unfold cornerIsolation liftCornerIsolation
  rw [C.separation_eq_liftSeparation hs]

end Loop

end WilsonLoop

end CoreLean
