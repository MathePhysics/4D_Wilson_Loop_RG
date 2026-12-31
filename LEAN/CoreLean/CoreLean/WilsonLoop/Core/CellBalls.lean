module

public import CoreLean.GridCellBase
public import CoreLean.LAConn2
public import CoreLean.WalkLift
public import CoreLean.WilsonLoop.Core.TwoLocalSequences

/-!
# Unions of cells of the finest lattice, seen from a finer lattice

The cubes of the walks and the cubes `Δ` of the grids `π_n` are unions of cells of the finest
lattice `T^{(0)}`: none of their faces passes through a site.  So a cube which contains a point of
the open cell of a site contains the site.  This is why the two runs of the supplement, whose finest
lattices differ, see the same incidences of cubes.

## Main definitions

* `SeqDom.IsCellBall`: a ball, in the distance `|·|_∞` of the torus, which is a union of cells of
  `T^{(0)}`.

## Main statements

* `SeqDom.IsCellBall.dist_le`: such a ball contains each site in the open cell of which it has a
  point.
* `SeqDom.isCellBall_cell`, `SeqDom.isCellBall_enl`: the cubes of `π_n` and the cubes `□̃^r`.
* `SeqDom.IsLocalShift.exists_dist_ef_lt`: each site of run B lies in the open cell of a site of
  run A.

## References

* Supplement `def:two-local-sequences`, `def:two-run-families`.
* Core `def:walk-cubes`(i), `def:parameter-operators`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

/-- A point of the grid `aℤ` on the circle, whose distance to a point is less than `ρ + a/2`, has
the distance at most `ρ`, when the interval of the radius `ρ` ends midway between points of the
grid. -/
theorem AddCircle.norm_coe_le_of_lt_add_half {p a ρ t : ℝ} (ha : 0 < a) {M : ℕ} (hp : p = M * a)
    (h₁ : ∃ w : ℤ, 2 * ρ = w * a) (h₂ : ∃ z : ℤ, t = ρ + a / 2 + z * a)
    (h : ‖(t : AddCircle p)‖ < ρ + a / 2) : ‖(t : AddCircle p)‖ ≤ ρ := by
  obtain ⟨w, hw⟩ := h₁
  obtain ⟨z, hz⟩ := h₂
  rw [AddCircle.norm_eq] at h ⊢
  set r : ℤ := round (p⁻¹ * t)
  have e : t - r * p = ρ + a / 2 + ((z - r * M : ℤ) : ℝ) * a := by rw [hz, hp]; push_cast; ring
  rw [e] at h ⊢
  set k : ℤ := z - r * M
  obtain ⟨h₃, h₄⟩ := abs_lt.1 h
  have hk : k ≤ -1 := by
    have : (k : ℝ) < 0 := by by_contra hk; push Not at hk; nlinarith
    exact Int.le_sub_one_of_lt (by exact_mod_cast this)
  have hk' : 0 ≤ w + k := by
    have : (0 : ℝ) < (w + k + 1 : ℤ) := by
      push_cast
      by_contra hc
      push Not at hc
      nlinarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have hk₁ : (k : ℝ) ≤ -1 := by exact_mod_cast hk
  have hk₂ : (0 : ℝ) ≤ w + k := by exact_mod_cast hk'
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

namespace Lattices.SeqDom

variable (A : SeqDom)

/-- **A union of cells of the finest lattice**: the ball of the centre `c` and the radius `ρ` in the
distance `|·|_∞` has a side in `a₀ℤ`, and its faces lie midway between sites. -/
structure IsCellBall (c : Tor (ellT A.L A.mT)) (ρ : ℝ) : Prop where
  /-- The radius is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- The side is a multiple of `a₀`. -/
  side : ∃ w : ℤ, 2 * ρ = w * a0 A
  /-- The faces lie midway between sites. -/
  face : ∀ i, ∃ u : ℝ, c i = (u : AddCircle (ellT A.L A.mT)) ∧
    ∃ z : ℤ, -u = ρ + a0 A / 2 + z * a0 A

variable {A}

/-- **A union of cells contains each site in the open cell of which it has a point.** -/
theorem IsCellBall.dist_le {c z : Tor (ellT A.L A.mT)} {ρ : ℝ} (h : A.IsCellBall c ρ)
    {x : Site (SequenceAverages.N0 A)} (hx : dist (A.ef x) z < a0 A / 2) (hz : dist z c ≤ ρ) :
    dist (A.ef x) c ≤ ρ := by
  have hlt : dist (A.ef x) c < ρ + a0 A / 2 := (dist_triangle _ z _).trans_lt (by linarith)
  rw [dist_eq_norm] at hlt ⊢
  refine (pi_norm_le_iff_of_nonneg h.nonneg).2 fun i ↦ ?_
  have hi : ‖(A.ef x - c) i‖ < ρ + a0 A / 2 := (norm_le_pi_norm (A.ef x - c) i).trans_lt hlt
  obtain ⟨u, hu, k, hk⟩ := h.face i
  have e : (A.ef x - c) i = (((x i).val * a0 A - u : ℝ) : AddCircle (ellT A.L A.mT)) := by
    rw [Pi.sub_apply, hu, AddCircle.coe_sub]
    rfl
  rw [e] at hi ⊢
  exact AddCircle.norm_coe_le_of_lt_add_half (a0_pos A) (ellT_eq_eta (S := A)) h.side
    ⟨(x i).val + k, by push_cast; linear_combination hk⟩ hi

/-- **The cubes of `π_n`** are unions of cells. -/
theorem isCellBall_cell {m n : ℕ} {c : Tor (ellT A.L A.mT)}
    (hc : c ∈ Lat (ellT A.L A.mT) (piSide (S := A) m n)) :
    A.IsCellBall c (piSide (S := A) m n / 2) := by
  have hw : piSide (S := A) m n = ((A.L ^ (m + n) : ℕ) : ℝ) * a0 A := piSide_eq m n
  have hh : (2 * (Blocks.half A.L (m + n) : ℝ) + 1) = ((A.L ^ (m + n) : ℕ) : ℝ) := by
    exact_mod_cast Blocks.two_half_add_one A.L_odd _
  refine ⟨(half_pos (piSide_pos (S := A) m n)).le, ⟨(A.L ^ (m + n) : ℕ), by
    rw [hw]; push_cast; ring⟩, fun i ↦ ?_⟩
  obtain ⟨r, hr⟩ := hc i
  refine ⟨_, hr, -(r * (A.L ^ (m + n) : ℕ)) - Blocks.half A.L (m + n) - 1, ?_⟩
  rw [hw]
  push_cast at hh ⊢
  linear_combination (a0 A / 2) * hh

/-- **The cubes `□̃^r`** are unions of cells. -/
theorem isCellBall_enl {hM : 12 ≤ A.L ^ A.mM} {hR : 12 * A.L ≤ A.R} (q : Cube A hM hR) (r : ℕ) :
    A.IsCellBall (cubeC hM hR (q := q)) (((r : ℝ) + 1) * sM A q.1) := by
  have hs : sM A q.1 = ((A.L ^ (A.mM + (q.1 : ℕ)) : ℕ) : ℝ) * a0 A := by
    simp only [sM, sp]; push_cast; ring
  have ha := a0_pos A
  refine ⟨by rw [hs]; positivity, ⟨2 * (r + 1) * (A.L ^ (A.mM + (q.1 : ℕ)) : ℕ), by
    rw [hs]; push_cast; ring⟩, fun i ↦ ⟨_, cubeC_eq hM hR q i,
    -(cubeCI hM hR q i) - 1 - (r + 1) * (A.L ^ (A.mM + (q.1 : ℕ)) : ℕ), ?_⟩⟩
  rw [hs]
  push_cast
  ring

namespace IsLocalShift

variable (sh : A.IsLocalShift)

/-- **The sites of run A are sites of run B.** -/
theorem exists_fine_ef_eq (x : Site (SequenceAverages.N0 A)) :
    ∃ y : Site (SequenceAverages.N0 sh.fine), sh.fine.ef y = A.ef x := by
  refine exists_ef_of_lat sh.fine (lat_subset (a := sp A.L A.k 0) (q := A.L) ?_ (ef_lat A x))
  rw [← A.sp_shift 0]
  simp only [sp, pow_zero, pow_succ, one_mul]

/-- **Each site of run B lies in the open cell of a site of run A**, `L` being odd. -/
theorem exists_dist_ef_lt (y : Site (SequenceAverages.N0 sh.fine)) :
    ∃ x : Site (SequenceAverages.N0 A), dist (A.ef x) (sh.fine.ef y) < a0 A / 2 := by
  obtain ⟨x, hx⟩ := GridMaps.exists_fine_near A (sh.fine.ef y)
  refine ⟨x, ?_⟩
  obtain ⟨x', hx'⟩ := sh.exists_fine_ef_eq x
  have ha := a0_pos sh.fine
  have h0 : a0 A = A.L * a0 sh.fine := by
    have h := A.sp_shift 0
    simp only [sp, pow_zero, one_mul, pow_one, zero_add] at h
    exact h.symm
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_ne hx fun he ↦ ?_
  rw [← hx', GridMaps.norm_ef_sub (S := sh.fine), h0, mul_div_right_comm] at he
  have h2 : 2 * (Blocks.dinf y x' : ℝ) = A.L := by
    have := mul_right_cancel₀ ha.ne' he
    linarith
  have h3 : 2 * Blocks.dinf y x' = A.L := by exact_mod_cast h2
  have := A.L_odd
  rw [← h3] at this
  exact (Nat.not_odd_iff_even.2 (even_two_mul _)) this

end IsLocalShift

end Lattices.SeqDom
end CoreLean
