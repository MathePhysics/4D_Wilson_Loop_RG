module

public import Mathlib.Algebra.Order.Floor.Semifield
public import CoreLean.WilsonLoop.Proof.ChordBelowArc
public import CoreLean.WilsonLoop.Proof.Refine
public import CoreLean.WilsonLoop.Proof.Separation

/-!
# The lengths of a loop read on a finer lattice

A loop at level `q`, read on the lattice of a step of the construction, consists of bonds of
which each is `a` bonds of that lattice, and its corners lie in a coset of `a ℤ⁴`
([WL] `lem:stopping-index`).  This file proves, for `CoreLean.WilsonLoop.Loop.refine` and with
`a = r`, that the refined loop is the loop in the units of the finer lattice.  All its lengths
are `r` times as large ([WL] `eq:lengths-at-step`),

`P(C_r) = r P(C)`, `s(C_r) = r s(C)`, `δ(C_r) = r δ(C)`, `r(C_r) = r r(C)`,

so that the chord–arc constant `Λ(C)` and the ratio `P(C)/r(C)`, on which the constants of
[WL] Theorem 1.5 depend, are those of the loop ([WL], before `rem:chord-arc`).

## Main results

* `CoreLean.WilsonLoop.Loop.orientAt_refine`: the orientations of the refined loop.
* `CoreLean.WilsonLoop.Loop.liftSite_refine_mul`: the lift of the refined loop at the sites of the
  coarse lattice is `r` times the lift of the loop.
* `CoreLean.WilsonLoop.Loop.point_refine_eq`: the point at the arc length `t` of the refined loop
  is `r` times the point at the arc length `t / r` of the loop.
* `CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff`: `Λ(C_r) ≤ Λ ↔ Λ(C) ≤ Λ`.
* `CoreLean.WilsonLoop.Loop.isCornerAt_refine_iff`, `CoreLean.WilsonLoop.Loop.isSegment_refine_iff`:
  the corners and the segments of the refined loop are those of the loop, at the multiples of
  `r`.
* `CoreLean.WilsonLoop.Loop.shortestSegment_refine`, `CoreLean.WilsonLoop.Loop.separation_refine`,
  `CoreLean.WilsonLoop.Loop.cornerIsolation_refine`: [WL] `eq:lengths-at-step`, as equalities.
* `CoreLean.WilsonLoop.Loop.isolationRatio_refine`: `P(C_r)/r(C_r) = P(C)/r(C)`.
* `CoreLean.WilsonLoop.Loop.le_shortestSegment_refine`,
  `CoreLean.WilsonLoop.Loop.le_separation_refine`,
  `CoreLean.WilsonLoop.Loop.min_le_cornerIsolation_refine`: the lower bounds
  `s(C_r) ≥ r`, `δ(C_r) ≥ r` of [WL] `eq:lengths-at-step`.
* `CoreLean.WilsonLoop.Loop.isolationRatio_refine_le`: `P(C)/r(C) ≤ max(2 P_q(C), 8)` on every
  finer lattice.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The entries of a list in which every entry of `l` is repeated `r` times. -/
theorem getElem?_flatMap_replicate {α β : Type*} (l : List α) (f : α → β) {r : ℕ} (hr : 0 < r)
    (I : ℕ) : (l.flatMap fun x ↦ List.replicate r (f x))[I]? = (l[I / r]?).map f := by
  induction l generalizing I with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons]
    by_cases h : I < r
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [h, Nat.div_eq_of_lt h]
    · have hle : r ≤ I := not_lt.1 h
      rw [List.getElem?_append_right (by simpa using hle), List.length_replicate, ih,
        Nat.div_eq_sub_div hr hle, List.getElem?_cons_succ]

/-- The orientations of the bonds of a bond read on the finer lattice. -/
theorem map_orient_refineBond (r : ℕ) (b : Bond n) :
    (refineBond r b).map Bond.orient = List.replicate r b.orient := by
  simp [refineBond, Bond.orient, Function.comp_def]

namespace Loop

variable [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r)

/-- The orientation of the bond `I` of the refined loop is that of the bond `I / r` of the
loop. -/
theorem orientAt_refine (I : ℕ) : (C.refine r hr).orientAt I = C.orientAt (I / r) := by
  have h1 : (C.refine r hr).orients = C.bonds.flatMap fun b ↦ List.replicate r b.orient := by
    simp only [orients, refine, refinePath, List.map_flatMap, map_orient_refineBond]
  unfold orientAt
  rw [h1, C.perimeter_refine r hr, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    getElem?_flatMap_replicate _ _ hr, Nat.mod_mul_right_div_self]
  simp [orients, perimeter]

/-- The base site of the refined loop is the image of the base site of the loop. -/
theorem base_refine : (C.refine r hr).base = scaleSite r C.base := by
  have hpath := C.isPathFromTo_refinePath r
  have hlen : 0 < (refinePath r C.bonds).length := by
    rw [length_refinePath]
    exact Nat.mul_pos hr C.perimeter_pos
  change ((refinePath r C.bonds).map Bond.site).headD 0 = _
  cases h : refinePath r C.bonds with
  | nil => simp [h] at hlen
  | cons b γ =>
    rw [h] at hpath
    simpa using hpath.1

/-- The lift of the refined loop starts at `r` times the first site of the lift of the loop. -/
theorem liftSite_refine_zero (μ : Fin 4) :
    (C.refine r hr).liftSite 0 μ = r * C.liftSite 0 μ := by
  have hlt : r * (C.base μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  simp only [liftSite, Finset.range_zero, Finset.sum_empty, add_zero, C.base_refine r hr,
    scaleSite, ZMod.val_natCast_of_lt hlt]
  push_cast
  ring

/-- The lift of the refined loop along a bond of the loop. -/
theorem liftSite_refine_add (i j : ℕ) (hj : j ≤ r) :
    (C.refine r hr).liftSite (r * i + j) =
      (C.refine r hr).liftSite (r * i) + (j : ℤ) • orientVec (C.orientAt i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjr : j < r := hj
    have hdiv : (r * i + j) / r = i := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hjr, add_zero]
    rw [← Nat.add_assoc, liftSite_succ, ih hjr.le, C.orientAt_refine r hr, hdiv, Nat.cast_succ,
      add_smul, one_smul, add_assoc]

/-- The lift of the refined loop at the sites of the coarse lattice is `r` times the lift of the
loop. -/
theorem liftSite_refine_mul (i : ℕ) (μ : Fin 4) :
    (C.refine r hr).liftSite (r * i) μ = r * C.liftSite i μ := by
  induction i with
  | zero => simpa using C.liftSite_refine_zero r hr μ
  | succ i ih =>
    have h := congrFun (C.liftSite_refine_add r hr i r le_rfl) μ
    rw [Nat.mul_succ, h, Pi.add_apply, ih, C.liftSite_succ]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The corners of the refined loop are sites of the coarse lattice. -/
theorem dvd_of_isCornerAt_refine {I : ℕ} (h : (C.refine r hr).IsCornerAt I) : r ∣ I := by
  obtain ⟨h1, h2⟩ := h
  rw [C.orientAt_refine r hr, C.orientAt_refine r hr] at h2
  obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
  by_contra hdvd
  apply h2
  rw [Nat.add_sub_cancel, Nat.succ_div_of_not_dvd hdvd]

/-- The corners of the refined loop lie in `r ℤ⁴`. -/
theorem dvd_liftSite_of_isCornerAt_refine {I : ℕ} (h : (C.refine r hr).IsCornerAt I)
    (μ : Fin 4) : (r : ℤ) ∣ (C.refine r hr).liftSite I μ - (0 : Fin 4 → ℤ) μ := by
  obtain ⟨i, rfl⟩ := C.dvd_of_isCornerAt_refine r hr h
  rw [C.liftSite_refine_mul r hr i μ, Pi.zero_apply, sub_zero]
  exact dvd_mul_right _ _

/-! ### The points of the refined loop -/

/-- The points of a loop read on the finer lattice: the point at the arc length `t` lies on the
bond `i = ⌊t⌋ / r` of the loop, at `r x̃_i` displaced by `t - r i` times the orientation of the
bond. -/
theorem point_refine {t : ℝ} (ht : 0 ≤ t) (μ : Fin 4) :
    (C.refine r hr).point t μ = r * C.liftSite (⌊t⌋₊ / r) μ +
      (t - r * (⌊t⌋₊ / r : ℕ)) * orientVec (C.orientAt (⌊t⌋₊ / r)) μ := by
  have hm : ⌊t⌋₊ = r * (⌊t⌋₊ / r) + ⌊t⌋₊ % r := (Nat.div_add_mod _ _).symm
  have hl := congrFun (C.liftSite_refine_add r hr (⌊t⌋₊ / r) (⌊t⌋₊ % r)
    (Nat.mod_lt _ hr).le) μ
  rw [← hm, Pi.add_apply, C.liftSite_refine_mul r hr] at hl
  simp only [Pi.smul_apply, smul_eq_mul] at hl
  have hfr : (⌊t⌋₊ : ℝ) + Int.fract t = t := by
    have := Int.floor_add_fract t
    rwa [← natCast_floor_eq_intCast_floor ht] at this
  have hmR : (⌊t⌋₊ : ℝ) = r * (⌊t⌋₊ / r : ℕ) + (⌊t⌋₊ % r : ℕ) := by exact_mod_cast hm
  unfold point
  rw [hl, C.orientAt_refine r hr]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  linear_combination (orientVec (C.orientAt (⌊t⌋₊ / r)) μ : ℝ) * (hfr - hmR)

/-- **The refined loop is the loop, in the units of the finer lattice**: the point at the arc
length `t` of the loop read on the lattice with `r` times as many sites per side is `r` times
the point at the arc length `t / r` of the loop. -/
theorem point_refine_eq {t : ℝ} (ht : 0 ≤ t) :
    (C.refine r hr).point t = (r : ℝ) • C.point (t / r) := by
  funext μ
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hfl : ⌊t / r⌋₊ = ⌊t⌋₊ / r := Nat.floor_div_natCast t r
  have hfr : Int.fract (t / r) = t / r - (⌊t⌋₊ / r : ℕ) := by
    rw [← hfl, ← Int.self_sub_floor, natCast_floor_eq_intCast_floor (div_nonneg ht hrR.le)]
  rw [C.point_refine r hr ht μ]
  simp only [point, Pi.smul_apply, smul_eq_mul, hfl, hfr]
  field_simp

/-- The point at the arc length `r s` of the refined loop is `r` times the point at the arc
length `s` of the loop. -/
theorem point_refine_mul {s : ℝ} (hs : 0 ≤ s) :
    (C.refine r hr).point (r * s) = (r : ℝ) • C.point s := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  rw [C.point_refine_eq r hr (mul_nonneg hrR.le hs), mul_div_cancel_left₀ _ hrR.ne']

/-- The distance along the refined loop is `r` times the distance along the loop. -/
theorem arcDist_refine (t t' : ℝ) :
    (C.refine r hr).arcDist t t' = r * C.arcDist (t / r) (t' / r) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  unfold arcDist
  rw [C.perimeter_refine r hr, Nat.cast_mul, mul_min_of_nonneg _ _ hrR.le, mul_sub, ← sub_div,
    abs_div, abs_of_pos hrR, mul_div_cancel₀ _ hrR.ne']

/-- **The chord–arc constant does not depend on the lattice on which the loop is read**
([WL], before `rem:chord-arc`): a loop read on the lattice with `r` times as many sites per side
satisfies `Λ(C) ≤ Λ` if and only if the loop does. -/
theorem chordArcLE_refine_iff {Λ : ℝ} : (C.refine r hr).ChordArcLE Λ ↔ C.ChordArcLE Λ := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have key : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
      ((C.refine r hr).arcDist (r * s) (r * s') ≤ Λ * torusDist (r * n)
          ((C.refine r hr).point (r * s)) ((C.refine r hr).point (r * s')) ↔
        C.arcDist s s' ≤ Λ * torusDist n (C.point s) (C.point s')) := by
    intro s s' hs hs'
    rw [C.arcDist_refine r hr, C.point_refine_mul r hr hs, C.point_refine_mul r hr hs',
      torusDist_smul hr, mul_div_cancel_left₀ _ hrR.ne', mul_div_cancel_left₀ _ hrR.ne',
      mul_left_comm, mul_le_mul_iff_right₀ hrR]
  have hP : ((C.refine r hr).perimeter : ℝ) = r * C.perimeter := by
    rw [C.perimeter_refine r hr, Nat.cast_mul]
  refine and_congr_right fun _ ↦ ⟨fun h t t' ht htP ht' htP' ↦ ?_, fun h t t' ht htP ht' htP' ↦ ?_⟩
  · refine (key t t' ht ht').1 (h _ _ (mul_nonneg hrR.le ht) ?_ (mul_nonneg hrR.le ht') ?_)
    · rw [hP]
      exact mul_lt_mul_of_pos_left htP hrR
    · rw [hP]
      exact mul_lt_mul_of_pos_left htP' hrR
  · rw [hP] at htP htP'
    have h' := (key (t / r) (t' / r) (div_nonneg ht hrR.le) (div_nonneg ht' hrR.le)).2
      (h _ _ (div_nonneg ht hrR.le) ((div_lt_iff₀' hrR).2 htP) (div_nonneg ht' hrR.le)
        ((div_lt_iff₀' hrR).2 htP'))
    rwa [mul_div_cancel₀ _ hrR.ne', mul_div_cancel₀ _ hrR.ne'] at h'

/-! ### The corners and the segments of the refined loop -/

/-- The site `r i` of the refined loop is a corner if and only if the site `i` of the loop
is. -/
theorem isCornerAt_refine_mul_iff (i : ℕ) :
    (C.refine r hr).IsCornerAt (r * i) ↔ C.IsCornerAt i := by
  unfold IsCornerAt
  rw [C.orientAt_refine r hr, C.orientAt_refine r hr, Nat.mul_div_cancel_left i hr]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have h1 : (r * i - 1) / r = i - 1 := by
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 : r * (i + 1) - 1 = r * i + (r - 1) := by
        rw [Nat.mul_succ]
        omega
      rw [h2, Nat.mul_add_div hr, Nat.div_eq_of_lt (Nat.sub_lt hr one_pos), Nat.add_zero,
        Nat.add_sub_cancel]
    rw [h1]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ hi, fun _ ↦ Nat.mul_pos hr hi⟩

/-- **The corners of the refined loop are the corners of the loop**: they sit at the multiples
of `r`. -/
theorem isCornerAt_refine_iff {I : ℕ} :
    (C.refine r hr).IsCornerAt I ↔ ∃ i, I = r * i ∧ C.IsCornerAt i := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := C.dvd_of_isCornerAt_refine r hr h
    exact ⟨i, rfl, (C.isCornerAt_refine_mul_iff r hr i).1 h⟩
  · rintro ⟨i, rfl, h⟩
    exact (C.isCornerAt_refine_mul_iff r hr i).2 h

/-- The refined loop has a corner if and only if the loop has one. -/
theorem exists_isCornerAt_refine_iff :
    (∃ I, (C.refine r hr).IsCornerAt I) ↔ ∃ i, C.IsCornerAt i := by
  constructor
  · rintro ⟨I, hI⟩
    obtain ⟨i, -, hi⟩ := (C.isCornerAt_refine_iff r hr).1 hI
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨r * i, (C.isCornerAt_refine_mul_iff r hr i).2 hi⟩

/-- The bonds `r i, …, r j - 1` of the refined loop form a segment if and only if the bonds
`i, …, j - 1` of the loop do. -/
theorem isSegment_refine_mul_iff (i j : ℕ) :
    (C.refine r hr).IsSegment (r * i) (r * j) ↔ C.IsSegment i j := by
  unfold IsSegment
  rw [C.isCornerAt_refine_mul_iff r hr, C.isCornerAt_refine_mul_iff r hr, Nat.mul_lt_mul_left hr]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h m him hmj hm ↦ ?_, fun h M hiM hMj hM ↦ ?_⟩
  · exact h (r * m) ((Nat.mul_lt_mul_left hr).2 him) ((Nat.mul_lt_mul_left hr).2 hmj)
      ((C.isCornerAt_refine_mul_iff r hr m).2 hm)
  · obtain ⟨m, rfl, hm⟩ := (C.isCornerAt_refine_iff r hr).1 hM
    exact h m ((Nat.mul_lt_mul_left hr).1 hiM) ((Nat.mul_lt_mul_left hr).1 hMj) hm

/-- **The segments of the refined loop are the segments of the loop**, each consisting of `r`
times as many bonds. -/
theorem isSegment_refine_iff {I J : ℕ} :
    (C.refine r hr).IsSegment I J ↔ ∃ i j, I = r * i ∧ J = r * j ∧ C.IsSegment i j := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := C.dvd_of_isCornerAt_refine r hr h.isCornerAt_left
    obtain ⟨j, rfl⟩ := C.dvd_of_isCornerAt_refine r hr h.isCornerAt_right
    exact ⟨i, j, rfl, rfl, (C.isSegment_refine_mul_iff r hr i j).1 h⟩
  · rintro ⟨i, j, rfl, rfl, h⟩
    exact (C.isSegment_refine_mul_iff r hr i j).2 h

/-- The numbers of bonds of the segments of the refined loop are `r` times those of the loop. -/
theorem segmentLengths_refine :
    (C.refine r hr).segmentLengths = (fun l ↦ r * l) '' C.segmentLengths := by
  ext l
  constructor
  · rintro (⟨I, J, hseg, rfl⟩ | ⟨hno, rfl⟩)
    · obtain ⟨i, j, rfl, rfl, h⟩ := (C.isSegment_refine_iff r hr).1 hseg
      exact ⟨j - i, Or.inl ⟨i, j, h, rfl⟩, Nat.mul_sub r j i⟩
    · exact ⟨C.perimeter, Or.inr ⟨fun h ↦ hno ((C.exists_isCornerAt_refine_iff r hr).2 h), rfl⟩,
        (C.perimeter_refine r hr).symm⟩
  · rintro ⟨l, (⟨i, j, hseg, rfl⟩ | ⟨hno, rfl⟩), rfl⟩
    · exact Or.inl ⟨r * i, r * j, (C.isSegment_refine_mul_iff r hr i j).2 hseg,
        Nat.mul_sub r j i⟩
    · exact Or.inr ⟨fun h ↦ hno ((C.exists_isCornerAt_refine_iff r hr).1 h),
        (C.perimeter_refine r hr).symm⟩

/-- **[WL] `eq:lengths-at-step`**, `s_k(C) = a_k s_q(C)`: the shortest segment of a loop read on
the lattice with `r` times as many sites per side has `r` times as many bonds. -/
theorem shortestSegment_refine : (C.refine r hr).shortestSegment = r * C.shortestSegment := by
  refine le_antisymm ?_ ?_
  · refine (C.refine r hr).shortestSegment_le ?_
    rw [C.segmentLengths_refine r hr]
    exact Set.mem_image_of_mem _ C.shortestSegment_mem
  · have h := (C.refine r hr).shortestSegment_mem
    rw [C.segmentLengths_refine r hr] at h
    obtain ⟨l, hl, hl'⟩ := h
    rw [← hl']
    exact Nat.mul_le_mul_left r (C.shortestSegment_le hl)

/-! ### The unfolding of the refined loop -/

/-- The preimages of the corners of the refined loop are `r` times those of the loop. -/
theorem cornerLifts_refine :
    (C.refine r hr).cornerLifts = (fun x ↦ (r : ℝ) • x) '' C.cornerLifts := by
  ext x
  constructor
  · rintro ⟨I, k, hI, rfl⟩
    obtain ⟨i, rfl, hi⟩ := (C.isCornerAt_refine_iff r hr).1 hI
    refine ⟨C.point i + periodShift n k, ⟨i, k, hi, rfl⟩, ?_⟩
    change (r : ℝ) • (C.point i + periodShift n k) = _
    rw [smul_add, ← periodShift_mul, Nat.cast_mul, C.point_refine_mul r hr (Nat.cast_nonneg i)]
  · rintro ⟨_, ⟨i, k, hi, rfl⟩, rfl⟩
    refine ⟨r * i, k, (C.isCornerAt_refine_mul_iff r hr i).2 hi, ?_⟩
    change (r : ℝ) • (C.point i + periodShift n k) = _
    rw [smul_add, ← periodShift_mul, Nat.cast_mul, C.point_refine_mul r hr (Nat.cast_nonneg i)]

/-- A segment of the unfolding of the refined loop is `r` times one of the loop. -/
theorem segSet_refine (i j : ℕ) (k : Fin 4 → ℤ) :
    (C.refine r hr).segSet (r * i) (r * j) k = (fun x ↦ (r : ℝ) • x) '' C.segSet i j k := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  ext x
  constructor
  · rintro ⟨t, hit, htj, rfl⟩
    rw [Nat.cast_mul] at hit htj
    have ht : 0 ≤ t := (mul_nonneg hrR.le (Nat.cast_nonneg i)).trans hit
    refine ⟨C.point (t / r) + periodShift n k,
      ⟨t / r, (le_div_iff₀' hrR).2 hit, (div_le_iff₀' hrR).2 htj, rfl⟩, ?_⟩
    change (r : ℝ) • (C.point (t / r) + periodShift n k) = _
    rw [smul_add, ← periodShift_mul, C.point_refine_eq r hr ht]
  · rintro ⟨_, ⟨s, his, hsj, rfl⟩, rfl⟩
    have hs : 0 ≤ s := (Nat.cast_nonneg i).trans his
    refine ⟨r * s, ?_, ?_, ?_⟩
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left his hrR.le
    · rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hsj hrR.le
    · change (r : ℝ) • (C.point s + periodShift n k) = _
      rw [smul_add, ← periodShift_mul, C.point_refine_mul r hr hs]

/-- A line of the unfolding of the refined loop is `r` times one of the loop. -/
theorem lineSet_refine (k : Fin 4 → ℤ) :
    (C.refine r hr).lineSet k = (fun x ↦ (r : ℝ) • x) '' C.lineSet k := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h0 : (C.refine r hr).point 0 = (r : ℝ) • C.point 0 := by
    have h := C.point_refine_mul r hr (le_refl (0 : ℝ))
    rwa [mul_zero] at h
  have ho : (C.refine r hr).orientAt 0 = C.orientAt 0 := by
    rw [C.orientAt_refine r hr, Nat.zero_div]
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨_, ⟨s / r, rfl⟩, ?_⟩
    change (r : ℝ) • (C.point 0 + (s / r) • _ + periodShift n k) = _
    rw [smul_add, smul_add, smul_smul, mul_div_cancel₀ _ hrR.ne', ← periodShift_mul, h0, ho]
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨r * s, ?_⟩
    change (r : ℝ) • (C.point 0 + s • _ + periodShift n k) = _
    rw [smul_add, smul_add, smul_smul, ← periodShift_mul, h0, ho]

/-- **The unfolding of the refined loop is that of the loop, in the units of the finer
lattice**: its segments are `r` times the segments of the unfolding of the loop. -/
theorem unfoldingSegments_refine :
    (C.refine r hr).unfoldingSegments =
      Set.image (fun x ↦ (r : ℝ) • x) '' C.unfoldingSegments := by
  ext S
  constructor
  · rintro (⟨I, J, k, hseg, rfl⟩ | ⟨hno, k, rfl⟩)
    · obtain ⟨i, j, rfl, rfl, h⟩ := (C.isSegment_refine_iff r hr).1 hseg
      exact ⟨C.segSet i j k, Or.inl ⟨i, j, k, h, rfl⟩, (C.segSet_refine r hr i j k).symm⟩
    · exact ⟨C.lineSet k,
        Or.inr ⟨fun h ↦ hno ((C.exists_isCornerAt_refine_iff r hr).2 h), k, rfl⟩,
        (C.lineSet_refine r hr k).symm⟩
  · rintro ⟨_, (⟨i, j, k, hseg, rfl⟩ | ⟨hno, k, rfl⟩), rfl⟩
    · exact Or.inl ⟨r * i, r * j, k, (C.isSegment_refine_mul_iff r hr i j).2 hseg,
        (C.segSet_refine r hr i j k).symm⟩
    · exact Or.inr ⟨fun h ↦ hno ((C.exists_isCornerAt_refine_iff r hr).1 h), k,
        (C.lineSet_refine r hr k).symm⟩

/-- The distances between two distinct non-adjacent segments of the unfolding of the refined
loop are `r` times those of the loop. -/
theorem separationDists_refine :
    (C.refine r hr).separationDists = (fun d ↦ (r : ℝ) * d) '' C.separationDists := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hinj : Function.Injective fun x : Fin 4 → ℝ ↦ (r : ℝ) • x :=
    smul_right_injective _ hrR.ne'
  have hdist : ∀ x y : Fin 4 → ℝ, dist ((r : ℝ) • x) ((r : ℝ) • y) = r * dist x y :=
    fun x y ↦ by rw [dist_smul₀, Real.norm_of_nonneg hrR.le]
  ext d
  constructor
  · rintro ⟨S, hS, S', hS', hne, hnadj, x, hx, y, hy, rfl⟩
    rw [C.unfoldingSegments_refine r hr] at hS hS'
    obtain ⟨S₀, hS₀, rfl⟩ := hS
    obtain ⟨S₀', hS₀', rfl⟩ := hS'
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    refine ⟨dist x₀ y₀, ⟨S₀, hS₀, S₀', hS₀', fun e ↦ hne (e ▸ rfl), ?_, x₀, hx₀, y₀, hy₀, rfl⟩,
      (hdist x₀ y₀).symm⟩
    rintro ⟨z, hz, hzS, hzS'⟩
    refine hnadj ⟨(r : ℝ) • z, ?_, Set.mem_image_of_mem _ hzS, Set.mem_image_of_mem _ hzS'⟩
    rw [C.cornerLifts_refine r hr]
    exact Set.mem_image_of_mem _ hz
  · rintro ⟨_, ⟨S₀, hS₀, S₀', hS₀', hne, hnadj, x₀, hx₀, y₀, hy₀, rfl⟩, rfl⟩
    refine ⟨_, ?_, _, ?_, fun e ↦ hne (hinj.image_injective e), ?_,
      _, Set.mem_image_of_mem _ hx₀, _, Set.mem_image_of_mem _ hy₀, (hdist x₀ y₀).symm⟩
    · rw [C.unfoldingSegments_refine r hr]
      exact Set.mem_image_of_mem _ hS₀
    · rw [C.unfoldingSegments_refine r hr]
      exact Set.mem_image_of_mem _ hS₀'
    · rintro ⟨z, hz, hzS, hzS'⟩
      rw [C.cornerLifts_refine r hr] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      exact hnadj ⟨z₀, hz₀, hinj.mem_set_image.1 hzS, hinj.mem_set_image.1 hzS'⟩

open scoped Pointwise in
/-- **[WL] `eq:lengths-at-step`**, `δ_k(C) = a_k δ_q(C)`: the separation of a loop read on the
lattice with `r` times as many sites per side is `r` times as large. -/
theorem separation_refine : (C.refine r hr).separation = r * C.separation := by
  have h : (fun d : ℝ ↦ (r : ℝ) * d) '' C.separationDists = (r : ℝ) • C.separationDists := by
    simpa only [smul_eq_mul] using Set.image_smul (a := (r : ℝ)) (t := C.separationDists)
  rw [separation_eq_sInf, separation_eq_sInf, C.separationDists_refine r hr, h,
    Real.sInf_smul_of_nonneg (Nat.cast_nonneg r), smul_eq_mul]

/-- The corner isolation of a loop read on the lattice with `r` times as many sites per side is
`r` times as large: `r_k(C) = a_k r_q(C)`. -/
theorem cornerIsolation_refine : (C.refine r hr).cornerIsolation = r * C.cornerIsolation := by
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold cornerIsolation
  rw [C.shortestSegment_refine r hr, C.separation_refine r hr, C.perimeter_refine r hr,
    mul_min_of_nonneg _ _ hrR, mul_min_of_nonneg _ _ hrR, Nat.cast_mul, Nat.cast_mul,
    mul_div_assoc, mul_div_assoc]

/-- **The ratio `P(C)/r(C)` does not depend on the lattice on which the loop is read**
([WL], before `rem:chord-arc`). -/
theorem isolationRatio_refine : (C.refine r hr).isolationRatio = C.isolationRatio := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  unfold isolationRatio
  rw [C.cornerIsolation_refine r hr, C.perimeter_refine r hr, Nat.cast_mul,
    mul_div_mul_left _ _ hrR]

/-! ### The lower bounds of [WL] `eq:lengths-at-step` -/

/-- **[WL] `eq:lengths-at-step`**, `s_k(C) ≥ a_k`: the shortest segment of a loop read on the
lattice with `r` times as many sites per side has at least `r` bonds. -/
theorem le_shortestSegment_refine : r ≤ (C.refine r hr).shortestSegment := by
  rw [C.shortestSegment_refine r hr]
  exact Nat.le_mul_of_pos_right r C.shortestSegment_pos

/-- **[WL] `eq:lengths-at-step`**, `δ_k(C) ≥ a_k`: the separation of a loop read on the lattice
with `r` times as many sites per side is at least `r`. -/
theorem le_separation_refine : (r : ℝ) ≤ (C.refine r hr).separation := by
  rw [C.separation_refine r hr]
  exact le_mul_of_one_le_right (Nat.cast_nonneg r) C.one_le_separation

/-- The corner isolation of a loop read on the lattice with `r` times as many sites per side is
at least `min(r/2, r P(C)/8)`. -/
theorem min_le_cornerIsolation_refine :
    min ((r : ℝ) / 2) (r * C.perimeter / 8) ≤ (C.refine r hr).cornerIsolation := by
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (r : ℝ) * 1 ≤ r * C.shortestSegment :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast C.shortestSegment_pos) hrR
  have h2 : (r : ℝ) * 1 ≤ r * C.separation :=
    mul_le_mul_of_nonneg_left C.one_le_separation hrR
  rw [C.cornerIsolation_refine r hr]
  unfold cornerIsolation
  rw [mul_min_of_nonneg _ _ hrR, mul_min_of_nonneg _ _ hrR]
  exact le_min ((min_le_left _ _).trans (by linarith))
    (le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans_eq (by ring)))

/-- The ratio `P/r` of a loop read on a finer lattice is bounded by the number of its bonds on
the lattice on which it is given: `P(C)/r(C) ≤ max(2 P_q(C), 8)`, whatever the finer lattice
([WL], the proof of `cor:remainder-sum`: "every loop of an ensemble at level `q` has
`r(C) ≥ u L^{-q} / 2`, and `P(C)/r(C) ≤ 2 P_q(C)`"). -/
theorem isolationRatio_refine_le :
    (C.refine r hr).isolationRatio ≤ max (2 * (C.perimeter : ℝ)) 8 := by
  rw [C.isolationRatio_refine r hr]
  exact C.isolationRatio_le

end Loop

end WilsonLoop

end CoreLean
