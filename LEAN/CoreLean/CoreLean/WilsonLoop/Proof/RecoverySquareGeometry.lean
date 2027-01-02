module

public import CoreLean.WilsonLoop.Proof.RecoveryRefinement
public import CoreLean.WilsonLoop.Proof.SmallLoops
import CoreLean.WilsonLoop.Proof.ChordArcBound
import CoreLean.WilsonLoop.Proof.FourCorners
import CoreLean.WilsonLoop.Proof.LoopLiftComparison
import CoreLean.WilsonLoop.Proof.SmallLoopHolonomy

/-!
# The chord–arc constant and the corner isolation of the squares — [WL] `lem:chord-arc`

The recovery of the step factor ([WL] `eq:recover-step`) evaluates the ratios of conditional words
on squares and on straight circuits.  The bounds for one loop ask for a bound on the chord–arc
constant `Λ(C)` and use the corner isolation `r(C)` of `eq:corner-isolation`.  This file computes
both for the squares: a square of side `s` on a torus with more than `3 s` sites per side has
`Λ(C) ≤ 2`, `r(C) = s / 2` and `P(C) / r(C) = 8`, as in [WL] `lem:chord-arc`.

The square need not be a refinement of a unit square, as `s` need not divide the period `n`.  It has
the orientations of the unit square of the torus of period `4`, read on the lattice `s` times finer,
and the lengths of two loops of small diameter with the same orientations agree
([WL] `prop:loops-on-torus`(vii)).  For a square nearly as wide as the torus the segments of two
translates are closer than `s / 2`, so that some clearance is needed.

## Main statements

* `CoreLean.WilsonLoop.Loop.liftDiam_square_le`: the diameter of the square of side `s` is at most
  `s`.
* `CoreLean.WilsonLoop.Loop.smallDiameter_square`: the square has small diameter if `3 s < n`.
* `CoreLean.WilsonLoop.Loop.square_geometry`: `Λ(C) ≤ 2` and `r(C) = s / 2` if `3 s < n`.
* `CoreLean.WilsonLoop.Loop.eventually_square_geometry`: the same on the covers `L^c T` with `c`
  large, for a fixed side.

## References

* [WL] `def:loop-ensemble`, `eq:corner-isolation`, `lem:separation`, `lem:chord-arc`,
  `prop:loops-on-torus`, `eq:recover-step`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop.Loop

variable {n : ℕ}

/-! ### The unit square -/

variable {μ ν : Fin 4} (h : μ ≠ ν)

/-- The lift of the square begins at the origin. -/
theorem liftSite_square_zero {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).liftSite 0 = 0 := by
  funext κ
  simp [liftSite, base_square]

/-- The orientations of the bonds of the unit square. -/
theorem orientAt_square_one (hn : 1 < n) (i : ℕ) :
    (square μ ν h 1 one_pos hn).orientAt i =
      [(μ, true), (ν, true), (μ, false), (ν, false)].getD (i % 4) (0, true) := by
  simp [orientAt, perimeter_square, orients_square]

/-- The lifted sites of the unit square: `0`, `e_μ`, `e_μ + e_ν`, `e_ν` and `0`. -/
theorem liftSite_square_one (hn : 1 < n) :
    (square μ ν h 1 one_pos hn).liftSite 1 = Pi.single μ 1 ∧
      (square μ ν h 1 one_pos hn).liftSite 2 = Pi.single μ 1 + Pi.single ν 1 ∧
      (square μ ν h 1 one_pos hn).liftSite 3 = Pi.single ν 1 ∧
      (square μ ν h 1 one_pos hn).liftSite 4 = 0 := by
  have h1 : (square μ ν h 1 one_pos hn).liftSite 1 = Pi.single μ 1 := by
    rw [liftSite_succ, liftSite_square_zero, orientAt_square_one]
    simp [orientVec]
  have h2 : (square μ ν h 1 one_pos hn).liftSite 2 = Pi.single μ 1 + Pi.single ν 1 := by
    rw [liftSite_succ, h1, orientAt_square_one]
    simp [orientVec]
  have h3 : (square μ ν h 1 one_pos hn).liftSite 3 = Pi.single ν 1 := by
    rw [liftSite_succ, h2, orientAt_square_one]
    simp [orientVec]
  refine ⟨h1, h2, h3, ?_⟩
  rw [liftSite_succ, h3, orientAt_square_one]
  simp [orientVec]

/-- The lift of the unit square lies in the unit cube. -/
theorem point_square_one_mem_Icc (hn : 1 < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) (κ : Fin 4) :
    (square μ ν h 1 one_pos hn).point t κ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, -⟩ := liftSite_square_one h hn
  have h0 := liftSite_square_zero h one_pos hn
  -- the bond on which the point lies, the end point `t = 4` being on the last one
  obtain ⟨i, hi, hit, hti⟩ : ∃ i : ℕ, i < 4 ∧ (i : ℝ) ≤ t ∧ t ≤ i + 1 := by
    rcases ht.2.eq_or_lt with rfl | ht4
    · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 (by exact_mod_cast ht4), Nat.floor_le ht.1,
        (Nat.lt_floor_add_one t).le⟩
  rw [point_of_mem_Icc _ i hit hti, orientAt_square_one]
  have hνμ := h.symm
  constructor <;> interval_cases i <;> by_cases hμ : κ = μ <;> by_cases hν : κ = ν <;>
    simp_all [orientVec] <;> linarith

/-- The diameter of the unit square is at most `1`. -/
theorem liftDiam_square_one_le (hn : 1 < n) : (square μ ν h 1 one_pos hn).liftDiam ≤ 1 := by
  refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
  rw [perimeter_square]
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  refine (dist_pi_le_iff zero_le_one).2 fun κ ↦ Real.dist_le_of_mem_Icc_01 ?_ ?_
  · exact point_square_one_mem_Icc h hn (by simpa using ht) κ
  · exact point_square_one_mem_Icc h hn (by simpa using ht') κ

/-- The unit square has small diameter on a torus with at least `4` sites per side. -/
theorem smallDiameter_square_one (hn : 3 < n) :
    (square μ ν h 1 one_pos (by omega : 1 < n)).SmallDiameter := by
  refine smallDiameter_iff.2 ⟨?_, ?_⟩
  · rw [perimeter_square, liftSite_square_zero]
    exact (liftSite_square_one h _).2.2.2
  · have h1 := liftDiam_square_one_le h (by omega : 1 < n)
    have h3 : (3 : ℝ) < n := by exact_mod_cast hn
    linarith

/-! ### The square of side `s` -/

/-- The square of side `s` has the orientations of the unit square of the torus of period `4`, read
on the lattice `s` times finer; `s` need not divide the period `n`. -/
theorem orients_refine_square_one {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    ((square (n := 4) μ ν h 1 one_pos (by norm_num)).refine s hs).orients =
      (square μ ν h s hs hsn).orients := by
  rw [refine_square, orients_square, orients_square, mul_one]

/-- **The diameter of the square of side `s`** is at most `s` ([WL] `def:loop-ensemble`(ii)). -/
theorem liftDiam_square_le {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).liftDiam ≤ s := by
  rw [← liftDiam_eq_of_orients_eq (orients_refine_square_one h hs hsn), liftDiam_refine]
  exact mul_le_of_le_one_right s.cast_nonneg (liftDiam_square_one_le h _)

/-- **The square of side `s` has small diameter** on a torus with more than `3 s` sites per side
([WL] `def:loop-ensemble`(ii)). -/
theorem smallDiameter_square {s : ℕ} (hs : 0 < s) (hsn : s < n) (hclear : 3 * s < n) :
    (square μ ν h s hs hsn).SmallDiameter := by
  have ho := orients_refine_square_one h hs hsn
  refine smallDiameter_of_orients_eq ho
    ((smallDiameter_refine_iff _ s hs).2 (smallDiameter_square_one h (by norm_num))) ?_
  rw [liftDiam_eq_of_orients_eq ho]
  have h1 := liftDiam_square_le h hs hsn
  have h3 : (3 : ℝ) * s < n := by exact_mod_cast hclear
  linarith

/-- The separation of the square of side `s` is at least `s` ([WL] `lem:separation`(i)), on a torus
with more than `3 s` sites per side. -/
theorem le_separation_square {s : ℕ} (hs : 0 < s) (hsn : s < n) (hclear : 3 * s < n) :
    (s : ℝ) ≤ (square μ ν h s hs hsn).separation := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (s * 4) := ⟨by omega⟩
  have ho := orients_refine_square_one h hs hsn
  rw [← separation_eq_of_orients_eq
    ((smallDiameter_refine_iff _ s hs).2 (smallDiameter_square_one h (by norm_num)))
    (smallDiameter_square h hs hsn hclear) ho]
  exact le_separation_refine _ s hs

/-- The shortest segment of the square of side `s` has `s` bonds ([WL] `def:lengths`). -/
theorem shortestSegment_square {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).shortestSegment = s := by
  rw [← shortestSegment_eq_of_orients_eq (orients_refine_square_one h hs hsn),
    shortestSegment_refine]
  have hcorner := exists_isCornerAt_of_closed
    (smallDiameter_square_one (n := 4) h (by norm_num)).1
  have h4 := four_mul_shortestSegment_le hcorner
  have h0 := shortestSegment_pos (square (n := 4) μ ν h 1 one_pos (by norm_num))
  rw [perimeter_square] at h4
  rw [show (square (n := 4) μ ν h 1 one_pos (by norm_num)).shortestSegment = 1 by omega, mul_one]

/-- **The square of side `s`** on a torus with more than `3 s` sites per side: its chord–arc
constant is at most `2`, and its corner isolation is exactly `s / 2` ([WL] `lem:chord-arc`,
`eq:corner-isolation`).  The second part is `Loop.cornerIsolation_square`. -/
theorem square_geometry {s : ℕ} (hs : 0 < s) (hsn : s < n) (hclear : 3 * s < n) :
    (square μ ν h s hs hsn).ChordArcLE 2 ∧
      (square μ ν h s hs hsn).cornerIsolation = (s : ℝ) / 2 := by
  refine ⟨?_, cornerIsolation_square h hs hsn hclear⟩
  have : NeZero n := ⟨by omega⟩
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have hδ := le_separation_square h hs hsn hclear
  refine (chordArcLE_max _).mono (max_le le_rfl ?_)
  rw [perimeter_square, div_le_iff₀ (by linarith)]
  push_cast
  linarith

/-- The ratio of the perimeter to the corner isolation of a square is `8`
([WL] `lem:chord-arc`), on a torus with more than `3 s` sites per side. -/
theorem isolationRatio_square {s : ℕ} (hs : 0 < s) (hsn : s < n) (hclear : 3 * s < n) :
    (square μ ν h s hs hsn).isolationRatio = 8 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.ne'
  rw [isolationRatio, (square_geometry h hs hsn hclear).2, perimeter_square]
  push_cast
  field_simp
  norm_num

/-- **The squares of a fixed side on the covers** ([WL], the paragraph before `eq:recover-step`:
"let `m` and the clearance tend to infinity"): on the cover `L^c T` of a torus with `p` sites per
side, for `c` large, the square of side `s` has chord–arc constant at most `2` and corner isolation
`s / 2`. -/
theorem eventually_square_geometry {L p : ℕ} (hL : 1 < L) (hp : 0 < p) {s : ℕ} (hs : 0 < s) :
    ∀ᶠ c in atTop, ∀ hsn : s < L ^ c * p,
      (square μ ν h s hs hsn).ChordArcLE 2 ∧
        (square μ ν h s hs hsn).cornerIsolation = (s : ℝ) / 2 := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hL).eventually_gt_atTop (3 * s)]
    with c hc hsn
  exact square_geometry h hs hsn (hc.trans_le (Nat.le_mul_of_pos_right _ hp))

end CoreLean.WilsonLoop.Loop
