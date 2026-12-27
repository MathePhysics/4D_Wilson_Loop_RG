module

public import CoreLean.WilsonLoop.Core.BoxEntryGauge
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.FreeDataRegion

/-!
# The lines of entry bonds of a box in the coordinates of a symmetry of the lattice

The entry bonds `𝗀_Λ` of a box (`Scales.entryBonds`) are the bonds of the direction `0` which end in
the box.  They form lines which enter the box from outside, and so a forest which spans the points
of the box and is rooted outside it.  The Core forms the trees of a box, the set `𝗀_Λ`, the field
`F` and the recursion for `d` of `def:chain-fields` in the coordinates of a signed permutation `r`
chosen for the component (`eq:cascade`, the paragraph before it).  Here are the lines in the
coordinates of a symmetry `h` of the lattice, as `gaugeTree` is the tree `G_r` in them.

## Main definitions

* `entryLines h Q`: the bonds whose images under `h` are the entry bonds of `h(Q)`.
* `entryLinesForestOfEqBox`: for a box `Q` shorter than the torus they form a forest which spans `Q`
  and is rooted outside it.

## Main statements

* `CubeSystem.IsFreeDataRegion.nonempty_entryLinesForest`: the same for the box of a region of
  `prop:free-data`.
* `Scales.entryLines_pointsIn_subset_bondsMeeting`: they are bonds with an end in the box.
* `Scales.entryLines_one`: in the given coordinates they are the set `𝗀_Λ` of `prop:free-data`.

## References

* Core `prop:free-data`, `lem:box-gauges`(ii), `def:chain-fields`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {m : ℕ} [NeZero m]

/-- **The entry bonds of a set `Q` of sites in the coordinates of a symmetry `h`** (Core
`prop:free-data`, the set `𝗀_Λ`): the positive bonds which `h` maps to a bond of the direction `0`
ending in `h(Q)`. -/
def entryLines (h : LatticeSymm m) (Q : Finset (Site m)) : Finset (Fin 4 × Site m) :=
  h.pullbackBonds (univ.filter fun b ↦ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q.image h.site)

theorem mem_entryLines {h : LatticeSymm m} {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ entryLines h Q ↔
      (h.imageBond b).1 = 0 ∧ (h.imageBond b).2 + unit m 0 ∈ Q.image h.site := by
  simp [entryLines]

/-- In the given coordinates the entry bonds are the bonds of the direction `0` ending in `Q`. -/
theorem mem_entryLines_one {Q : Finset (Site m)} {b : Fin 4 × Site m} :
    b ∈ entryLines 1 Q ↔ b.1 = 0 ∧ b.2 + unit m 0 ∈ Q := by
  have h : (1 : LatticeSymm m).imageBond b = b := by
    rw [← LatticeSymm.bondPerm_apply, ← LatticeSymm.bondPermHom_apply, map_one]
    rfl
  rw [mem_entryLines, h, show (1 : LatticeSymm m).site = id from funext fun _ ↦ by simp, image_id]

/-- An entry bond has an end in the box. -/
theorem exists_mem_bondEnds_of_mem_entryLines {h : LatticeSymm m} {Q : Finset (Site m)}
    {b : Fin 4 × Site m} (hb : b ∈ entryLines h Q) : ∃ y ∈ bondEnds b, y ∈ Q := by
  obtain ⟨h₀, hQ⟩ := mem_entryLines.1 hb
  exact h.exists_mem_bondEnds_of_mem_image (mem_bondEnds.2 (.inr (by rw [h₀]))) hQ

/-- **The entry bonds of a box form a forest** which spans it and is rooted outside it, for a box
which is shorter than the torus in the direction `0` (`boxEntryForest`, with the edges as positive
bonds). -/
def entryForest (x₀ : Site m) {ℓv : Fin 4 → ℕ} (hℓ : ℓv 0 < m) :
    RootedForest (Cubes.box x₀ ℓv : Set (Site m))
      {b | b.1 = 0 ∧ b.2 + unit m 0 ∈ Cubes.box x₀ ℓv} where
  parent := (boxEntryForest x₀ hℓ).parent
  parentEdge x := (0, x - unit m 0)
  height := (boxEntryForest x₀ hℓ).height
  parentEdge_mem x hx := ⟨rfl, (sub_add_cancel x (unit m 0)).symm ▸ mem_coe.1 hx⟩
  ends_parentEdge x _ := by
    rw [bondEnds_mk, sub_add_cancel]
    rfl
  height_lt := (boxEntryForest x₀ hℓ).height_lt
  exists_parentEdge_eq b hb :=
    ⟨b.2 + unit m 0, mem_coe.2 hb.2, Prod.ext hb.1.symm (add_sub_cancel_right _ _)⟩

/-- **The entry bonds of a box `Q` in the coordinates of a symmetry `h` form a forest** which spans
`Q` and is rooted outside it (Core `def:chain-fields`: "the lines enter from outside"): the
pull-back along `h` of `entryForest` for the box `h(Q)`. -/
def entryLinesForestOfEqBox (h : LatticeSymm m) {Q : Finset (Site m)} {x₀ : Site m}
    {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m) (hQ : Q = Cubes.box x₀ ℓv) :
    RootedForest (Q : Set (Site m)) (entryLines h Q : Set (Fin 4 × Site m)) :=
  ((entryForest
      (h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)))
      (ℓv := ℓv ∘ h.perm.symm) (hℓ _)).comap
    h.siteEquiv h.bondPerm h.bondEnds_imageBond).copy
    (by
      ext x
      rw [Set.mem_preimage, mem_coe, mem_coe, ← h.image_site_box, LatticeSymm.siteEquiv_apply,
        h.site_mem_image_site, hQ])
    (by ext b; simp [mem_entryLines, ← h.image_site_box, hQ])

/-- **The entry bonds of the box of a region of `prop:free-data`** form a forest which spans the
points of `T^{(n)}` in the box and is rooted outside them, in the coordinates of every symmetry of
the lattice. -/
theorem CubeSystem.IsFreeDataRegion.nonempty_entryLinesForest {C : CubeSystem} {n : ℕ}
    {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} (hR : C.IsFreeDataRegion n hn Z Λ)
    (h : LatticeSymm (C.cellNum n)) :
    Nonempty (RootedForest (n := C.cellNum n)
      (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
      (entryLines h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))) :=
  let ⟨_, _, hℓ, hbox⟩ := hR.exists_pointsIn_eq_box
  ⟨entryLinesForestOfEqBox h hℓ hbox⟩

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n ≤ S.k}

/-- The entry bonds are bonds of `T^{(n)}` with an end in `Λ`. -/
theorem entryLines_pointsIn_subset_bondsMeeting (h : LatticeSymm (S.cellNum n))
    (Λ : Finset (Site S.size)) :
    entryLines h ((S.cells n hn).pointsIn Λ) ⊆ S.bondsMeeting n hn Λ := fun b hb ↦ by
  obtain ⟨y, hy, hyΛ⟩ := exists_mem_bondEnds_of_mem_entryLines hb
  exact mem_bondsMeeting_of_mem_bondEnds hy (CubeGrid.mem_pointsIn.1 hyΛ)

/-- **In the given coordinates the entry bonds are the set `𝗀_Λ`** of `prop:free-data`. -/
theorem entryLines_one (Λ : Finset (Site S.size)) :
    entryLines (1 : LatticeSymm (S.cellNum n)) ((S.cells n hn).pointsIn Λ) =
      S.entryBonds n hn Λ :=
  Finset.ext fun b : Fin 4 × Site (S.cellNum n) ↦ (mem_entryLines_one (b := b)).trans <|
    (and_congr_right fun _ ↦ CubeGrid.mem_pointsIn).trans mem_entryBonds.symm

end Scales

end CoreLean.WilsonLoop
