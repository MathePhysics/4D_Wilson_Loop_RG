module

public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Core.Grid

/-!
# The index of the arc of an integer, and the lift of the sites near a point

The torus `ℤ⁴ / n ℤ⁴` of the lattices is covered by `ℤ⁴`, and the grids of cubes of the torus
lift to grids of cubes of `ℤ⁴` (the boxes of `def:pair-space`(i), Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, are unions of such cubes).  This file provides the
arithmetic of the two directions:

* the **index** `arcIdx s t = ⌊(t + (s - 1)/2) / s⌋` of the arc of side `s` of an integer `t`, the
  arc centred at a multiple of `s` which contains `t`; the projection carries it to the index
  `blockIdx` of the arcs of the torus (`blockIdx_intCast`);
* the **lift** `liftNear y x` of the sites `x` of the torus near a site `y`: the point
  `y + (x - y)` of `ℤ⁴`, `y` read in `[0, n)` and `x - y` by its smallest representative.  It
  projects to `x`, lies within `|x - y|_∞` of the lift of `y`, and carries the bonds near `y` to
  bonds.

## Main definitions

* `CoreLean.WilsonLoop.arcIdx s t`: the index of the arc of side `s` of the integer `t`.
* `CoreLean.WilsonLoop.liftNear y x`: the lift to `ℤ⁴` of a site `x` near the site `y`.

## Main statements

* `CoreLean.WilsonLoop.arcIdx_eq_iff`: an integer lies in the arc `u` iff it lies within
  `(s - 1)/2` of `s u`, for an odd side `s`.
* `CoreLean.WilsonLoop.blockIdx_intCast`: the arc of the torus of the projection of an integer is
  the projection of its index.
* `CoreLean.WilsonLoop.CubeGrid.cubeOf_ofs_centre`,
  `CoreLean.WilsonLoop.CubeGrid.exists_ofs_centre_eq`: the cube of the site at an offset from the
  centre of a given cube, and every site as such an offset.
* `CoreLean.WilsonLoop.ofs_zero_liftNear`, `CoreLean.WilsonLoop.abs_liftNear_sub`,
  `CoreLean.WilsonLoop.liftNear_add_unit`: the lift projects to the site, lies near the lift of
  `y`, and carries the bonds near `y` to bonds.

## References

* Core, `def:pair-space`(i), `def:grids`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Blocks LatticePaths

/-! ### The index of the arc of an integer -/

/-- **The index of the arc of side `s` of an integer** `t`: `⌊(t + (s - 1)/2) / s⌋`, the arc of
side `s` centred at a multiple `s u` of `s` which contains `t` (the preimage in `ℤ` of
`blockIdx`). -/
def arcIdx (s : ℕ) (t : ℤ) : ℤ := (t + ((s : ℤ) - 1) / 2) / s

section ArcIdx

variable {s : ℕ}

/-- **An integer lies in the arc `u` iff it lies within `(s - 1)/2` of its centre `s u`**, for an
odd side `s`. -/
theorem arcIdx_eq_iff (hs : Odd s) {t u : ℤ} :
    arcIdx s t = u ↔ |t - s * u| ≤ ((s : ℤ) - 1) / 2 := by
  obtain ⟨a, rfl⟩ := hs
  have ha : (((2 * a + 1 : ℕ) : ℤ) - 1) / 2 = a := by push_cast; omega
  have hs0 : (0 : ℤ) < ((2 * a + 1 : ℕ) : ℤ) := by positivity
  rw [arcIdx, ha, abs_le]
  constructor
  · rintro rfl
    have h1 := Int.emod_add_mul_ediv (t + a) ((2 * a + 1 : ℕ) : ℤ)
    have h2 := Int.emod_nonneg (t + a) hs0.ne'
    have h3 := Int.emod_lt_of_pos (t + a) hs0
    push_cast at h1 h2 h3 ⊢
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ ?_
    · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hs0]
      push_cast at h2 ⊢
      linarith
    · rw [Int.le_ediv_iff_mul_le hs0]
      push_cast at h1 ⊢
      linarith

/-- Every integer lies within `(s - 1)/2` of the centre of its arc. -/
theorem abs_sub_mul_arcIdx_le (hs : Odd s) (t : ℤ) :
    |t - s * arcIdx s t| ≤ ((s : ℤ) - 1) / 2 :=
  (arcIdx_eq_iff hs).1 rfl

/-- The index of the arc is monotone. -/
theorem arcIdx_mono : Monotone (arcIdx s) := fun _ _ h ↦ by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [arcIdx]
  · exact Int.ediv_le_ediv (by exact_mod_cast hs) (by omega)

/-- `u ≤ arcIdx s t` iff `t` is at least the first point `s u - (s - 1)/2` of the arc `u`. -/
theorem le_arcIdx_iff (hs : 0 < s) {t u : ℤ} :
    u ≤ arcIdx s t ↔ s * u - ((s : ℤ) - 1) / 2 ≤ t := by
  rw [arcIdx, Int.le_ediv_iff_mul_le (by exact_mod_cast hs)]
  constructor <;> intro h <;> linarith

/-- `arcIdx s t ≤ u` iff `t` lies before the first point of the arc `u + 1`. -/
theorem arcIdx_le_iff (hs : 0 < s) {t u : ℤ} :
    arcIdx s t ≤ u ↔ t < s * (u + 1) - ((s : ℤ) - 1) / 2 := by
  rw [← not_lt, ← Int.add_one_le_iff, le_arcIdx_iff hs, not_le]

/-- Two integers at a distance less than `s` have indices which differ by at most `1`. -/
theorem arcIdx_le_arcIdx_add_one (hs : 0 < s) {t t' : ℤ} (h : t' < t + s) :
    arcIdx s t' ≤ arcIdx s t + 1 := by
  calc arcIdx s t' ≤ arcIdx s (t + s) := arcIdx_mono h.le
    _ = arcIdx s t + 1 := by
      rw [arcIdx, arcIdx, show t + s + ((s : ℤ) - 1) / 2 = t + ((s : ℤ) - 1) / 2 + 1 * s by ring,
        Int.add_mul_ediv_right _ _ (by exact_mod_cast hs.ne')]

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- **The arc of the torus of the projection of an integer is the projection of its index**: for
`n = s m` with `s` odd, `blockIdx s m t = arcIdx s t (mod m)`. -/
theorem blockIdx_intCast (h : s * m = n) (hs : Odd s) (t : ℤ) :
    blockIdx s m (t : ZMod n) = (arcIdx s t : ZMod m) := by
  have key : (t : ZMod n) =
      blockCtr s (arcIdx s t : ZMod m) + ((t - s * arcIdx s t : ℤ) : ZMod n) := by
    rw [blockCtr_eq_intCast h rfl]
    push_cast
    ring
  refine (congrArg (blockIdx s m) key).trans (blockIdx_blockCtr_add_intCast h hs _ ?_)
  have := abs_sub_mul_arcIdx_le hs t
  obtain ⟨a, rfl⟩ := hs
  rw [show (2 * a + 1 - 1) / 2 = a by omega]
  rw [show (((2 * a + 1 : ℕ) : ℤ) - 1) / 2 = a by push_cast; omega] at this
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  exact this

end ArcIdx

/-! ### The cubes of a grid near a given cube -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **The cube of the site at the offset `x ∈ ℤ⁴` from the centre of the cube `y`** is `y` plus the
indices of the arcs of the coordinates of `x`. -/
theorem cubeOf_ofs_centre (y : g.Idx) (x : Fin 4 → ℤ) :
    g.cubeOf (ofs (g.centre y) x) = fun σ ↦ y σ + (arcIdx g.side (x σ) : ZMod g.num) := by
  have e : ofs (g.centre y) x = (fun σ ↦ ((x σ : ℤ) : ZMod n)) + g.centre y := add_comm _ _
  rw [e, cubeOf_add_centre, add_comm]
  exact funext fun σ ↦ congrArg (y σ + ·) (blockIdx_intCast g.side_mul_num g.odd_side (x σ))

/-- **Every site is an offset from the centre of a given cube**: if the cube of `z` is `y + δ` with
`δ ∈ ℤ⁴`, then `z` is the site at an offset from the centre of the cube `y` whose coordinates lie in
the arcs `δ`. -/
theorem exists_ofs_centre_eq {y : g.Idx} {z : Site n} {δ : Fin 4 → ℤ}
    (hz : g.cubeOf z = fun σ ↦ y σ + (δ σ : ZMod g.num)) :
    ∃ x : Fin 4 → ℤ, (∀ σ, arcIdx g.side (x σ) = δ σ) ∧ ofs (g.centre y) x = z := by
  -- the offsets of the coordinates of `z` from the centre of its cube
  let v : Fin 4 → ℤ := fun σ ↦ (z σ - blockCtr g.side (blockIdx g.side g.num (z σ))).valMinAbs
  refine ⟨fun σ ↦ (g.side : ℤ) * δ σ + v σ, fun σ ↦ ?_, funext fun σ ↦ ?_⟩
  · rw [arcIdx_eq_iff g.odd_side, add_sub_cancel_left, Int.abs_eq_natAbs]
    have h : (v σ).natAbs ≤ (g.side - 1) / 2 :=
      cd_sub_blockCtr_blockIdx_le g.side_mul_num g.odd_side (z σ)
    have := g.odd_side.pos
    omega
  · have hc := blockCtr_eq_intCast g.side_mul_num (t := ((y σ).val : ℤ) + δ σ)
      (u := blockIdx g.side g.num (z σ))
      (by rw [show blockIdx g.side g.num (z σ) = _ from congrFun hz σ]; simp)
    have hv : ((v σ : ℤ) : ZMod n) = z σ - blockCtr g.side (blockIdx g.side g.num (z σ)) :=
      ZMod.coe_valMinAbs _
    rw [hc] at hv
    rw [← sub_add_cancel (z σ), ← hv]
    simp only [ofs, centre, blockCtr, Pi.add_apply]
    push_cast
    ring

end CubeGrid

/-! ### The lift of the sites near a point -/

section LiftNear

variable {n : ℕ} [NeZero n]

/-- **The lift to `ℤ⁴` of a site `x` near the site `y`**: the coordinates of `y` read in `[0, n)`
plus the smallest representatives of the coordinates of `x - y`. -/
def liftNear (y x : Site n) : Fin 4 → ℤ := fun ν ↦ (y ν).val + (x ν - y ν).valMinAbs

variable (y x : Site n)

/-- **The lift projects to the site.** -/
@[simp]
theorem ofs_zero_liftNear : ofs 0 (liftNear y x) = x := by
  funext ν
  simp [ofs, liftNear]

/-- **The lift lies within `|x - y|_∞` of the lift of `y`**, coordinate by coordinate. -/
theorem abs_liftNear_sub (ν : Fin 4) :
    |liftNear y x ν - (y ν).val| = cd (x ν - y ν) := by
  simp [liftNear, cd]

/-- **The lift carries the bonds near `y` to bonds**: if the coordinate `μ` of `x - y` is at most
`n/2 - 1` in absolute value (`cd`), the lift of `x + e_μ` is the lift of `x` plus `e_μ`. -/
theorem liftNear_add_unit {μ : Fin 4} (h : 2 * cd (x μ - y μ) + 2 ≤ n) :
    liftNear y (x + unit n μ) = liftNear y x + Pi.single μ 1 := by
  funext ν
  by_cases hν : ν = μ
  · subst hν
    have hI := ZMod.valMinAbs_mem_Ioc (x ν - y ν)
    have hv : (x ν - y ν).valMinAbs.natAbs = cd (x ν - y ν) := rfl
    have e : (x ν + 1 - y ν).valMinAbs = (x ν - y ν).valMinAbs + 1 := by
      rw [ZMod.valMinAbs_spec]
      refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_one]; ring, ?_, ?_⟩ <;> omega
    simp only [liftNear, ZMod.natCast_val, unit, Pi.add_apply, Pi.single_eq_same, e]
    ring
  · simp only [liftNear, ZMod.natCast_val, unit, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero]

/-- **The lift carries the bonds near `y` to bonds**: if `x` lies within `|x - y|_∞ ≤ n/2 - 1` of
`y`, the lift of `x + e_μ` is the lift of `x` plus `e_μ`. -/
theorem liftNear_add_unit_of_dinf {μ : Fin 4} (h : 2 * dinf x y + 2 ≤ n) :
    liftNear y (x + unit n μ) = liftNear y x + Pi.single μ 1 :=
  liftNear_add_unit y x (by have := cd_le_dinf x y μ; omega)

end LiftNear

end WilsonLoop

end CoreLean
