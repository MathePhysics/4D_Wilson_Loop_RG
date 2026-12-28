module

public import CoreLean.WilsonLoop.Core.Sequence
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood

/-!
# The numbers of the points of a layer in a set and at a set

The bounds of the regular sums of a density (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:inductive`(iii), `eq:theorem-two`) count the points of the layers `Γ_i` of the sequence of
domains of a label (`eq:layers`) in two ways: the points in a set `S` of fine sites, `#(Γ_i ∩ S)`,
and the points whose cells `Δ_i(y)` meet `S`, the number `N_i(S)`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.layerCount`: `#(Γ_i ∩ S)`.
* `CoreLean.WilsonLoop.DomainSeq.layerCellCount`: `N_i(S)`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.layerCount_le_layerCellCount`: `#(Γ_i ∩ S) ≤ N_i(S)`.
* `CoreLean.WilsonLoop.DomainSeq.layerCount_union_le`,
  `CoreLean.WilsonLoop.DomainSeq.layerCellCount_union_le`: the two numbers are subadditive in `S`.
* `CoreLean.WilsonLoop.DomainSeq.layerCellCount_eq_layerCount`: the two numbers agree for a union of
  cells of the scale `i`.

## References

* Core, `eq:layers`, `thm:inductive`(iii), `cor:totals`.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  {i : ℕ} (hi : i ≤ S.k) {X Y : Finset (Site S.size)}

/-- **The number `#(Γ_i ∩ X)` of the points of the layer `Γ_i` in the set `X`** of fine sites (Core
`thm:inductive`(iii)): a point of `T^{(i)}` is the centre of its cell. -/
def layerCount (X : Finset (Site S.size)) : ℕ :=
  #(D.layer i hi ∩ (S.cells i hi).pointsIn X)

/-- **The number `N_i(X)` of the points of the layer `Γ_i` whose cells `Δ_i(y)` meet the set `X`**
of fine sites (Core `thm:inductive`(iii)). -/
def layerCellCount (X : Finset (Site S.size)) : ℕ :=
  #(D.layer i hi ∩ (S.cells i hi).meeting X)

@[gcongr]
theorem layerCount_mono (h : X ⊆ Y) : D.layerCount hi X ≤ D.layerCount hi Y :=
  card_le_card (inter_subset_inter_left (CubeGrid.pointsIn_mono h))

@[gcongr]
theorem layerCellCount_mono (h : X ⊆ Y) : D.layerCellCount hi X ≤ D.layerCellCount hi Y :=
  card_le_card (inter_subset_inter_left (CubeGrid.meeting_mono h))

/-- **`#(Γ_i ∩ X) ≤ N_i(X)`**: a point lies in its cell. -/
theorem layerCount_le_layerCellCount : D.layerCount hi X ≤ D.layerCellCount hi X := by
  refine card_le_card fun y hy ↦ ?_
  obtain ⟨hy, hyX⟩ := mem_inter.1 hy
  exact mem_inter.2 ⟨hy, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
    ⟨_, CubeGrid.mem_pointsIn.1 hyX, CubeGrid.cubeOf_centre y⟩⟩

/-- `N_i(X) ≤ #Γ_i`. -/
theorem layerCellCount_le_card : D.layerCellCount hi X ≤ #(D.layer i hi) :=
  card_le_card inter_subset_left

/-- **The number `#(Γ_i ∩ X)` is subadditive** in `X`. -/
theorem layerCount_union_le :
    D.layerCount hi (X ∪ Y) ≤ D.layerCount hi X + D.layerCount hi Y := by
  refine (card_le_card fun y hy ↦ ?_).trans (card_union_le _ _)
  simp only [mem_inter, mem_union, CubeGrid.mem_pointsIn] at hy ⊢
  tauto

/-- **The number `N_i` is subadditive.** -/
theorem layerCellCount_union_le :
    D.layerCellCount hi (X ∪ Y) ≤ D.layerCellCount hi X + D.layerCellCount hi Y := by
  refine (card_le_card fun y hy ↦ ?_).trans (card_union_le _ _)
  simp only [mem_inter, mem_union, CubeGrid.mem_meeting, disjoint_union_right] at hy ⊢
  tauto

/-- **The two numbers agree for a union of cells** of the scale `i`: a cell which meets it lies in
it. -/
theorem layerCellCount_eq_layerCount (hX : (S.cells i hi).IsUnion X) :
    D.layerCellCount hi X = D.layerCount hi X := by
  refine le_antisymm (card_le_card fun y hy ↦ ?_) (D.layerCount_le_layerCellCount hi)
  obtain ⟨hy, hyX⟩ := mem_inter.1 hy
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hyX
  exact mem_inter.2 ⟨hy, CubeGrid.mem_pointsIn.2 ((hX.mem_iff_centre x).1 hx)⟩

end DomainSeq

end WilsonLoop

end CoreLean
