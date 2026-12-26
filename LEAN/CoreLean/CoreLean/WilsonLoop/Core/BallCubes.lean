module

public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# The cubes of a grid which meet a small ball — `lem:pair-terms`, the sets `X_c`

The Core's `lem:pair-terms` (`Continuum Limit Drafts/BALABAN_CORE.tex`) attaches to a bond `c`
the union `X_c` of the cubes of `π_{n+1}` which contain a point within the `ℓ^∞`-distance `M a_n`
of `c_-`, and the first step of its proof shows that it is a polymer of at most `2⁴` cubes with
`d_{n+1}(X_c) ≤ 15`: "in each coordinate the points within the distance `M a_n` of `c_-` form a
closed interval of the length `2 M a_n`, which is less than the side `L M a_n` of the cubes of
`π_{n+1}`.  Such an interval meets at most two of the closed intervals of the grid, and these are
consecutive [...].  So `X_c` is the product of one or two consecutive intervals of the grid in each
coordinate, at most `2⁴` cubes, any two of which are joined by a chain of cubes of `X_c` which
share walls, one coordinate being changed at a time."

This file proves this for the cubes of any grid which meet the ball of any radius `ρ`: they form a
polymer for every `ρ` (the ball is connected), of at most `2⁴` cubes and with `d ≤ 15` for
`2ρ < s`, `s` the side of the cubes.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.ballCubes g x ρ`: the cubes of the grid `g` which contain a site
  within the `ℓ^∞`-distance `ρ` of the site `x`.

## Main statements

* `CoreLean.WilsonLoop.blockIdx_eq_or_eq_add_one`: an interval of at most `s` consecutive points
  meets at most two consecutive arcs of `s` points.
* `CoreLean.WilsonLoop.CubeGrid.isConn_ballCubes`: the cubes meeting a ball form a polymer.
* `CoreLean.WilsonLoop.CubeGrid.ballCubes_subset_piFinset`, `card_ballCubes_le`,
  `linSize_ballCubes_le`: for `2ρ < s` they lie in a box of side two, so that they are at most
  `2⁴` cubes with `d ≤ 15` (`lem:pair-terms`(i)).
* `CoreLean.WilsonLoop.CubeGrid.card_filter_subset_le_of_centre_mem`: the points of a finer
  lattice whose unions of cubes lie in `Y` are at most `#(Y) (S/s)⁴`.

## Implementation notes

* **The points of the ball.**  The Core's `X_c` is formed with the real points within `M a_n` of
  `c_-`.  On the lattice of the cubes, with `c_-` a site and the cubes of odd side `s` centred at
  sites, a closed cube `|z - y|_∞ ≤ s/2` contains a real point within `ρ ∈ ℕ` of `x` iff
  `|x - y|_∞ ≤ ρ + s/2`, iff (the left side being an integer and `s` odd)
  `|x - y|_∞ ≤ ρ + (s - 1)/2`, iff it contains a site within `ρ` of `x`; so `ballCubes` is the
  Core's union.

## References

* Core, `lem:pair-terms` (the first step of its proof), `def:grids`, `def:localisation`(i), (iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

/-! ### An interval of at most `s` points meets at most two arcs of `s` points -/

section Block

variable {n m : ℕ} [NeZero n] [NeZero m]

/-- **An interval of at most `s` consecutive points meets at most two consecutive arcs** (Core, the
first step of the proof of `lem:pair-terms`): on the circle `ℤ / n ℤ` divided into the arcs of `s`
points, `n = s m`, the points within `ρ` of `x`, `2ρ < s`, lie in the arc of `x - ρ` or in the next
one. -/
theorem blockIdx_eq_or_eq_add_one {s : ℕ} (h : s * m = n) (hs : Odd s) {x v : ZMod n} {ρ : ℕ}
    (hρ : 2 * ρ < s) (hv : cd (v - x) ≤ ρ) :
    blockIdx s m v = blockIdx s m (x - (ρ : ZMod n)) ∨
      blockIdx s m v = blockIdx s m (x - (ρ : ZMod n)) + 1 := by
  set a := blockIdx s m (x - (ρ : ZMod n))
  set k := (s - 1) / 2
  have hsk : s = 2 * k + 1 := by obtain ⟨b, rfl⟩ := hs; omega
  -- `x - ρ = s a + ε` with `|ε| ≤ k`, and `v = x - ρ + t` with `0 ≤ t ≤ 2ρ`
  set ε := (x - (ρ : ZMod n) - blockCtr s a).valMinAbs
  have hε : ε.natAbs ≤ k := cd_sub_blockCtr_blockIdx_le h hs (x - (ρ : ZMod n))
  set t := (v - x).valMinAbs + ρ
  have ht : (v - x).valMinAbs.natAbs ≤ ρ := hv
  have hv' : v = (blockCtr s a : ZMod n) + ((ε + t : ℤ) : ZMod n) := by
    simp only [ε, t, Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast]
    ring
  rcases le_or_gt (ε + t) k with hle | hlt
  · refine Or.inl ?_
    rw [hv']
    exact blockIdx_blockCtr_add_intCast h hs a (by omega)
  · refine Or.inr ?_
    have h1 : (blockCtr s (a + 1) : ZMod n) = blockCtr s a + ((s : ℤ) : ZMod n) := by
      rw [blockCtr_add h, blockCtr_eq_intCast h (u := (1 : ZMod m)) (t := 1) (by simp)]
      simp
    have hv'' : v = (blockCtr s (a + 1) : ZMod n) + ((ε + t - s : ℤ) : ZMod n) := by
      rw [hv', h1]
      push_cast
      ring
    rw [hv'']
    exact blockIdx_blockCtr_add_intCast h hs (a + 1) (by omega)

end Block

/-! ### The cubes which meet a ball -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

/-- **The cubes of a grid which meet a ball** (Core, `lem:pair-terms`: the union `X_c` of the
cubes of `π_{n+1}` which contain a point at an `ℓ^∞`-distance of at most `M a_n` from `c_-`): the
cubes of `g` which contain a site within the `ℓ^∞`-distance `ρ` of the site `x` (see the module
docstring for the real points). -/
def ballCubes (x : Site n) (ρ : ℕ) : Finset g.Idx :=
  g.meeting (siteBox x ρ)

variable {g} {x y : Site n} {ρ : ℕ} {c : g.Idx}

theorem mem_ballCubes_iff_exists_site :
    c ∈ g.ballCubes x ρ ↔ ∃ y, dinf y x ≤ ρ ∧ g.cubeOf y = c := by
  rw [ballCubes, mem_meeting_iff_exists_cubeOf_eq]
  simp only [mem_siteBox]

/-- **The cubes which meet a ball, coordinate by coordinate**: in each direction the index of the
cube is that of the arc of a point within `ρ` of the coordinate of `x`. -/
theorem mem_ballCubes :
    c ∈ g.ballCubes x ρ ↔ ∀ μ, ∃ v : ZMod n, cd (v - x μ) ≤ ρ ∧ blockIdx g.side g.num v = c μ := by
  rw [mem_ballCubes_iff_exists_site]
  constructor
  · rintro ⟨y, hy, rfl⟩ μ
    exact ⟨y μ, dinf_le_iff.1 hy μ, rfl⟩
  · intro h
    choose v hv hc using h
    exact ⟨v, dinf_le_iff.2 hv, funext hc⟩

/-- The cube of a site of the ball meets the ball. -/
theorem cubeOf_mem_ballCubes (h : dinf y x ≤ ρ) : g.cubeOf y ∈ g.ballCubes x ρ :=
  mem_ballCubes_iff_exists_site.2 ⟨y, h, rfl⟩

/-- The cube of the centre of the ball meets the ball. -/
theorem cubeOf_self_mem_ballCubes : g.cubeOf x ∈ g.ballCubes x ρ :=
  cubeOf_mem_ballCubes (by simp)

/-- The ball lies in the union of the cubes which meet it. -/
theorem siteBox_subset_unionSites_ballCubes : siteBox x ρ ⊆ g.unionSites (g.ballCubes x ρ) :=
  subset_unionSites_meeting _

/-- A site of the ball is a site of the union of the cubes which meet it. -/
theorem mem_unionSites_ballCubes (h : dinf y x ≤ ρ) : y ∈ g.unionSites (g.ballCubes x ρ) :=
  siteBox_subset_unionSites_ballCubes (mem_siteBox.2 h)

theorem ballCubes_mono {ρ' : ℕ} (h : ρ ≤ ρ') : g.ballCubes x ρ ⊆ g.ballCubes x ρ' :=
  meeting_mono (siteBox_mono x h)

/-- **For `2ρ < s`, the box has at most two cubes in each direction**: in the direction `μ` the
index is that of the arc of `x_μ - ρ` or the next one (`blockIdx_eq_or_eq_add_one`). -/
theorem ballCubes_subset_piFinset (hρ : 2 * ρ < g.side) :
    g.ballCubes x ρ ⊆ Fintype.piFinset fun μ ↦
      {blockIdx g.side g.num (x μ - (ρ : ZMod n)),
        blockIdx g.side g.num (x μ - (ρ : ZMod n)) + 1} := by
  intro c hc
  refine Fintype.mem_piFinset.2 fun μ ↦ ?_
  obtain ⟨v, hv, hvc⟩ := mem_ballCubes.1 hc μ
  rw [← hvc]
  rcases blockIdx_eq_or_eq_add_one g.side_mul_num g.odd_side hρ hv with h | h <;> simp [h]

/-- **`X_c` has at most `2⁴` cubes** (Core, `lem:pair-terms`(i)): for `2ρ < s`. -/
theorem card_ballCubes_le (hρ : 2 * ρ < g.side) : #(g.ballCubes x ρ) ≤ 2 ^ 4 := by
  refine (card_le_card (ballCubes_subset_piFinset hρ)).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun _ _ ↦ card_le_two).trans ?_
  simp

/-- **`X_c` is a polymer** (Core, `lem:pair-terms`(i)): the cubes which meet a ball form a
connected union, the ball being connected (`isConn_siteBox`, `CubeGrid.isConn_meeting`); this needs
no bound on the radius. -/
theorem isConn_ballCubes : Cubes.IsConn (g.ballCubes x ρ) :=
  g.isConn_meeting (isConn_siteBox x ρ)

/-- **`d(X_c) ≤ 15`** (Core, `lem:pair-terms`(i)): for `2ρ < s`, the cubes which meet the ball
form a connected union of at most `2⁴` cubes, and `d(X) ≤ #(X) - 1`
(`linSize_le_card_sub_one`). -/
theorem linSize_ballCubes_le (hρ : 2 * ρ < g.side) : g.linSize (g.ballCubes x ρ) ≤ 15 := by
  refine (linSize_le_card_sub_one isConn_ballCubes).trans ?_
  have := card_ballCubes_le (x := x) hρ
  have : (#(g.ballCubes x ρ) : ℝ) ≤ 16 := by exact_mod_cast this
  linarith

/-! ### The points of a finer lattice with their unions inside a set of cubes -/

/-- **At most `#(Y) (S/s)⁴` points have their unions inside `Y`**: for grids `c`, `G` of sides
`s ∣ S` and unions `f(y)` of cubes of `G` containing the centres of the cubes `y` of `c`, the
points `y ∈ P` with `f(y) ⊆ Y` are centres in the union of `Y`, which has `#(Y) (S/s)⁴` of them
(`card_pointsIn_unionSites`).  In the proof of the Core's `lem:remainder-local` it bounds the
number of the points `y ∈ Γ_{n+1}` with the same union `Y_y` of the cubes of `π_n` near `y`. -/
theorem card_filter_subset_le_of_centre_mem {c G : CubeGrid n} (h : c.side ∣ G.side)
    {P : Finset c.Idx} {f : c.Idx → Finset G.Idx} (hf : ∀ y ∈ P, c.centre y ∈ G.unionSites (f y))
    (Y : Finset G.Idx) : #{y ∈ P | f y ⊆ Y} ≤ #Y * (G.side / c.side) ^ 4 := by
  rw [← card_pointsIn_unionSites h]
  refine card_le_card fun y hy ↦ mem_pointsIn.2 ?_
  obtain ⟨hyP, hyY⟩ := mem_filter.1 hy
  exact G.unionSites_mono hyY (hf y hyP)

end CubeGrid

end CoreLean.WilsonLoop
