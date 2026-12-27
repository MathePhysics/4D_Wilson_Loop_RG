module

public import CoreLean.LevelsBridge
public import CoreLean.RelativeAverageOrder
public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# Regions of bonds and plaquettes at intermediate lattice orders

For `l ≤ n` the block of a point of `T^{(n)}` on `T^{(l)}` is its cell intersected with
`T^{(l)}` (Core, `def:lattices`). Its side in units of `a_l` is `L^(n-l)`. Upstream takes the
first corner as origin and records offsets `x` in fine units, so their coordinates are multiples
of `L^l` (`BoxGeometry.Lat`). The coordinates in units of `a_l` are `qt h l x`.

## Main definitions

* `Scales.plaqCells` is the union of the cells of the four corners of a plaquette.

## Main statements

* `RegularAverages.inR_iff_arcIdx` describes `InR` by the arc indices of these coordinates.
  `RegularAverages.isCorner_iff` enumerates the possible offsets.
* `CubeGrid.exists_ofs_iff_exists_img` lifts a site whose cube index satisfies a predicate
  to a lattice point whose arc indices satisfy that predicate.
* `Scales.Lz_blockRadius` identifies the integer block side with `S.L`.
* `Scales.img_baseOf_eq_cast_img` identifies the image from the base point with the image
  from the block centre after transport to the upstream lattice.
* `Scales.plaqCells_subset_iff` tests containment in a union of cells at the corner centres.
* `Scales.mem_pointsIn_bondCells_iff_exists_img` and
  `Scales.mem_pointsIn_plaqCells_iff_exists_img` identify the points in the endpoint and
  corner cells with the images of upstream's regions.

## Implementation notes

`RegularAverages.inR_iff_blocks` in `RegularAveragesII` describes the same four blocks for
`μ ≠ ν` by distance from their centres in fine units. Using the endpoints of the arcs gives
the unique block index directly and covers `μ = ν` as well. In that case `InR` is `Rg`,
with two endpoint cells. The displacement `2e_μ` is never a corner of this region.
Upstream's `IsCorner 1 μ ν` covers both cases. The plaquette image theorem assumes
`μ ≠ ν` as in `def:bonds`, since `plaqCorners` always includes the sum of the two steps.

The natural home of `Scales.Lz_blockRadius` is `MultiscaleBridge.lean`.

## References

* Core, `def:lattices`, `eq:block`, `def:bonds`, `prop:regular-averages`(ii),
  `cor:axial-straight`, `lem:central-bond`.
-/

@[expose] public section

namespace CoreLean

open AxialStraightLattice BoxGeometry LatticePaths RelativeAverage

namespace RegularAverages

open WilsonLoop

/-- The offsets of the corners of a square of side `L` (Core, `def:bonds`,
`prop:regular-averages`). For coincident directions these are the two endpoints of a bond. -/
theorem isCorner_iff {L : ℕ} {δ : Fin 4 → ℤ} {μ ν : Fin 4} :
    IsCorner L μ ν δ ↔
      δ = 0 ∨ δ = Pi.single μ (L : ℤ) ∨ δ = Pi.single ν (L : ℤ) ∨
        μ ≠ ν ∧ δ = Pi.single μ (L : ℤ) + Pi.single ν (L : ℤ) := by
  constructor
  · rintro ⟨hm, hn, h⟩
    have he : δ = Pi.single μ (δ μ) + Pi.single ν (if μ = ν then 0 else δ ν) := by
      funext σ
      rcases eq_or_ne σ μ with rfl | hμ
      · by_cases hν : σ = ν <;> simp [hν]
      rcases eq_or_ne σ ν with rfl | hν
      · simp [hμ, hμ.symm]
      simp [hμ, hν, h σ hμ hν]
    rw [he]
    rcases hm with hm | hm <;> rcases hn with hn | hn <;>
      by_cases hne : μ = ν <;> simp [hm, hn, hne]
  · rintro (rfl | rfl | rfl | ⟨hne, rfl⟩) <;> simp [IsCorner, Pi.single_apply] <;> grind

/-- The integer points of the unit box are its corners (Core, `prop:regular-averages`(ii)).
The box is a segment when the two directions coincide. -/
theorem isCorner_one_iff_bounds {δ : Fin 4 → ℤ} {μ ν : Fin 4} :
    IsCorner 1 μ ν δ ↔ ∀ σ, 0 ≤ δ σ ∧ δ σ ≤ if σ = μ ∨ σ = ν then 1 else 0 := by
  constructor
  · rintro ⟨hm, hn, h⟩ σ
    split_ifs with hσ
    · rcases hσ with rfl | rfl <;> omega
    · rw [h σ (not_or.mp hσ).1 (not_or.mp hσ).2]
      exact ⟨le_rfl, le_rfl⟩
  · intro h
    have bit (σ) : δ σ = 0 ∨ δ σ = 1 := by
      have := h σ
      split_ifs at this <;> omega
    refine ⟨bit μ, bit ν, fun σ hμ hν ↦ ?_⟩
    exact le_antisymm (by simpa [hμ, hν] using (h σ).2) (h σ).1

/-- The blocks of the corners of `p_{μν}` on `T^{(l)}` (Core, `prop:regular-averages`(ii)).
In units of `a_l` the arc indices of `x` form a corner of the unit square, or an endpoint of
the unit bond when `μ = ν` (`cor:axial-straight`). -/
theorem inR_iff_arcIdx {h n l : ℕ} (hl : l ≤ n) {μ ν : Fin 4} {x : Fin 4 → ℤ}
    (hx : Lat (Lz h) l x) :
    InR h n μ ν l x ↔
      IsCorner 1 μ ν (fun σ ↦ arcIdx ((2 * h + 1) ^ (n - l)) (qt h l x σ)) := by
  let s := (2 * h + 1) ^ (n - l)
  have hs : Odd s := (odd_two_mul_add_one h).pow
  have hL : Lz h ^ n = Lz h ^ l * (s : ℤ) := by
    unfold s
    rw [Lz_nat, Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hl]
  have hd : 2 ∣ (s : ℤ) - 1 := ((show Odd (s : ℤ) by exact_mod_cast hs).sub_odd odd_one).two_dvd
  have h2 := Int.mul_ediv_cancel' hd
  have hH : Hw h n l = Lz h ^ l * (((s : ℤ) - 1) / 2) := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    rw [two_Hw, hL, mul_left_comm, h2, mul_sub, mul_one]
  have hp := pow_pos (Lz_pos h) l
  rw [isCorner_one_iff_bounds]
  apply forall_congr'
  intro σ
  have hσ : x σ = Lz h ^ l * qt h l x σ := congrFun (qt_spec hx) σ
  rw [hσ, hH, hL, ← mul_neg, mul_le_mul_iff_right₀ hp,
    le_arcIdx_iff hs.pos, arcIdx_le_iff hs.pos]
  split_ifs
  · rw [← mul_add, mul_le_mul_iff_right₀ hp, mul_zero, one_add_one_eq_two, mul_two]
    omega
  · rw [zero_add, mul_le_mul_iff_right₀ hp, mul_zero, zero_add, mul_one]
    omega

end RegularAverages

namespace WilsonLoop

open Blocks LevelsBridge MultiscaleAverages RegularAverages

/-- On a grid of cubes, lifting a site from any prescribed set of cube indices is
equivalent to lifting it to `Lat` with the corresponding arc indices (Core, `eq:block`).
The offsets `δ` count cubes from `y` and `x` counts fine lattice steps. -/
theorem CubeGrid.exists_ofs_iff_exists_img {m : ℕ} [NeZero m] (g : CubeGrid m)
    (h l : ℕ) (y : g.Idx) (z : Site m) (P : (Fin 4 → ℤ) → Prop) :
    (∃ δ, P δ ∧ g.cubeOf z = ofs y δ) ↔
      ∃ x, Lat (Lz h) l x ∧ P (fun σ ↦ arcIdx g.side (qt h l x σ)) ∧
        img h (g.centre y) l x = z := by
  constructor
  · rintro ⟨δ, hδ, hz⟩
    obtain ⟨v, hv, rfl⟩ := g.exists_ofs_centre_eq (y := y) (δ := δ) hz
    refine ⟨_, lat_smul v, ?_⟩
    rw [img, qt_eq rfl, funext hv]
    exact ⟨hδ, rfl⟩
  · rintro ⟨x, _, hx, rfl⟩
    exact ⟨_, hx, g.cubeOf_ofs_centre y _⟩

namespace Scales

variable (S : Scales) {n l : ℕ}

/-- Upstream's integer `Lz h = 2h + 1` is `L` for the half-width `h` of the blocks. -/
theorem Lz_blockRadius : Lz S.blockRadius = (S.L : ℤ) := by
  rw [Lz_nat, ← S.L_eq_two_mul_blockRadius_add_one]

/-- The fine sites in the cells of the corners of a plaquette of `T^{(n)}`
(Core, `def:lattices`, `def:bonds`, `prop:regular-averages`(ii)). -/
def plaqCells (hn : n ≤ S.k) (p : Site (S.cellNum n) × Fin 4 × Fin 4) : Finset (Site S.size) :=
  (S.cells n hn).unionSites (plaqCorners p.1 p.2.1 p.2.2)

/-- A fine site belongs to the corner cells iff its cell index is a corner
(Core, `def:lattices`, `def:bonds`). -/
theorem mem_plaqCells {S : Scales} {hn : n ≤ S.k} {p : Site (S.cellNum n) × Fin 4 × Fin 4}
    {x : Site S.size} :
    x ∈ S.plaqCells hn p ↔ (S.cells n hn).cubeOf x ∈ plaqCorners p.1 p.2.1 p.2.2 :=
  CubeGrid.mem_unionSites

/-- The blocks of the four corners form a union of cells (Core, `def:lattices`(iv)). -/
theorem isUnion_plaqCells (hn : n ≤ S.k) (p : Site (S.cellNum n) × Fin 4 × Fin 4) :
    (S.cells n hn).IsUnion (S.plaqCells hn p) :=
  CubeGrid.isUnion_unionSites _

/-- The corner sites of `def:bonds` are centres in the union of the corner cells. -/
theorem plaqCornerSites_subset_plaqCells (hn : n ≤ S.k) (p : Site (S.cellNum n) × Fin 4 × Fin 4) :
    DomainSeq.plaqCornerSites n hn p ⊆ S.plaqCells hn p := by
  let centre : Site (S.cellNum n) → Site S.size := (S.cells n hn).centre
  have h : DomainSeq.plaqCornerSites n hn p = (plaqCorners p.1 p.2.1 p.2.2).image centre := by
    simp only [plaqCorners, DomainSeq.plaqCornerSites, Finset.image_insert, Finset.image_singleton]
    rfl
  rw [h, Finset.image_subset_iff]
  intro c hc
  rw [mem_plaqCells]
  exact (CubeGrid.cubeOf_centre (g := S.cells n hn) c).symm ▸ hc

/-- A union of cells contains the blocks of the four corners iff it contains their centres
(Core, `def:lattices`, `prop:regular-averages`(ii)). -/
theorem plaqCells_subset_iff {S : Scales} {hn : n ≤ S.k} {p : Site (S.cellNum n) × Fin 4 × Fin 4}
    {W : Finset (Site S.size)} (hW : (S.cells n hn).IsUnion W) :
    S.plaqCells hn p ⊆ W ↔ DomainSeq.plaqCornerSites n hn p ⊆ W := by
  refine ⟨(S.plaqCornerSites_subset_plaqCells hn p).trans, fun hp x hx ↦ ?_⟩
  exact (hW.mem_iff_centre x).2
    (hp (DomainSeq.centre_mem_plaqCornerSites_of_mem hn (mem_plaqCells.1 hx)))

variable (hl : l ≤ n) (hn : n ≤ S.k)

/-- The image from upstream's base point on `T^{(l)}` is the image from the centre of
the corresponding block of order `n - l`, transported along `cellNum_eq_nn`
(Core, `def:lattices`, `prop:regular-averages`(ii)). -/
theorem img_baseOf_eq_cast_img (y : Site (S.cellNum n)) (x : Fin 4 → ℤ) :
    img S.blockRadius (baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n l) l x =
      (img S.blockRadius ((S.cellsOn hl hn).centre y) l x).cast
        (cellNum_eq_nn (hl.trans hn)) := by
  have hc : (S.cellsOn hl hn).centre y =
      fun σ ↦ ((Lz S.blockRadius ^ (n - l) * ((y σ).val : ℤ) : ℤ) : ZMod (S.cellNum l)) := by
    funext σ
    simp only [CubeGrid.centre, blockCtr, cellsOn, CubeGrid.coarsen, S.Lz_blockRadius,
      Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rfl
  rw [img, img, ofs, ofs, hc, Site.cast_add, Site.cast_intCast, Site.cast_intCast]
  rfl

private theorem mem_pointsIn_unionSites_iff_exists_img {μ ν : Fin 4} {y : Site (S.cellNum n)}
    {z : Site (S.cellNum l)} {X : Finset (Site (S.cellNum n))}
    (hX : X = if μ = ν then {y, y + unit _ μ} else plaqCorners y μ ν) :
    z ∈ (S.cells l (hl.trans hn)).pointsIn ((S.cells n hn).unionSites X) ↔
      ∃ x, Lat (Lz S.blockRadius) l x ∧ InR S.blockRadius n μ ν l x ∧
        img S.blockRadius (baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n l) l x =
          z.cast (cellNum_eq_nn (hl.trans hn)) := by
  have hu (ρ : Fin 4) : ofs y (Pi.single ρ 1) = y + unit _ ρ := by
    simpa only [zero_add, ofs_zero] using ofs1 y 0 ρ
  have hP (c : Site (S.cellNum n)) : c ∈ X ↔ ∃ δ, IsCorner 1 μ ν δ ∧ c = ofs y δ := by
    by_cases h : μ = ν <;>
      simp [hX, h, plaqCorners, isCorner_iff, or_and_right, exists_or, ofs_zero, ofs1, hu]
  rw [pointsIn_unionSites_cells hl hn]
  refine CubeGrid.mem_unionSites.trans ((hP _).trans ?_)
  refine ((S.cellsOn hl hn).exists_ofs_iff_exists_img S.blockRadius l y z (IsCorner 1 μ ν)).trans ?_
  refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  rw [inR_iff_arcIdx hl hx, ← S.L_eq_two_mul_blockRadius_add_one,
    S.img_baseOf_eq_cast_img hl hn, Site.cast_inj]
  rfl

/-- A site of `T^{(l)}` lies in the two blocks of a bond of `T^{(n)}` iff it is the image
of a level-`l` lattice point in `Rg` (Core, `def:bonds`, `cor:axial-straight`,
`lem:central-bond`). -/
theorem mem_pointsIn_bondCells_iff_exists_img {μ : Fin 4} {y : Site (S.cellNum n)}
    {z : Site (S.cellNum l)} :
    z ∈ (S.cells l (hl.trans hn)).pointsIn (S.bondCells hn (μ, y)) ↔
      ∃ x, Lat (Lz S.blockRadius) l x ∧ Rg S.blockRadius n μ l x ∧
        img S.blockRadius (baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n l) l x =
          z.cast (cellNum_eq_nn (hl.trans hn)) := by
  apply S.mem_pointsIn_unionSites_iff_exists_img hl hn
  exact (ite_eq_left rfl).symm

/-- The points of `T^{(l)}` in the four corner cells of a plaquette of `T^{(n)}` are
precisely the image of `InR` on `Lat` (Core, `prop:regular-averages`(ii)). -/
theorem mem_pointsIn_plaqCells_iff_exists_img {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y : Site (S.cellNum n)} {z : Site (S.cellNum l)} :
    z ∈ (S.cells l (hl.trans hn)).pointsIn (S.plaqCells hn (y, μ, ν)) ↔
      ∃ x, Lat (Lz S.blockRadius) l x ∧ InR S.blockRadius n μ ν l x ∧
        img S.blockRadius (baseOf S.blockRadius S.mT S.k (fun σ ↦ ((y σ).val : ℤ)) n l) l x =
          z.cast (cellNum_eq_nn (hl.trans hn)) := by
  apply S.mem_pointsIn_unionSites_iff_exists_img hl hn
  exact (ite_eq_right hμν).symm

end Scales

end WilsonLoop

end CoreLean
