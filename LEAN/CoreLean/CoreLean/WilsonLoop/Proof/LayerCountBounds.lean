module

public import CoreLean.WilsonLoop.Core.Label
public import CoreLean.WilsonLoop.Core.LayerCounts
public import CoreLean.WilsonLoop.Core.MinimalSequence

/-!
# Bounds of the numbers of the points of a layer

Elementary bounds of the numbers `#(Γ_i ∩ X)` and `N_i(X)` of the layers `Γ_i` of a sequence of
domains (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `eq:layers`, `thm:inductive`(iii)), used
to charge the layers of a term to the components of its region of large fields ([WL]
`prop:large-field-weight`).

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.card_idx`: a grid has `num ^ 4` cubes.
* `CoreLean.WilsonLoop.DomainSeq.layerCount_le_cellNum_pow`: `#(Γ_i ∩ X) ≤ #T^{(i)}`.
* `CoreLean.WilsonLoop.DomainSeq.layerCellCount_biUnion_le`: `N_i` is subadditive over finite
  unions.
* `CoreLean.WilsonLoop.DomainSeq.layerCount_eq_card_layer`: a set which contains
  `Ω_i ∖ Ω_{i+1}` contains all of `Γ_i`.
* `CoreLean.WilsonLoop.Label.sdiff_subset_Z`: `Ω_i ∖ Ω_{i+1} ⊂ Z_j` for `i < j`.

## References

* Core `eq:layers`, `thm:inductive`(iii), `def:relative-factor`; [WL] `prop:large-field-weight`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

/-- **A grid has `num ^ 4` cubes.** -/
theorem CubeGrid.card_idx {n : ℕ} [NeZero n] (g : CubeGrid n) :
    Fintype.card g.Idx = g.num ^ 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  {i : ℕ} (hi : i ≤ S.k)

/-- **`#(Γ_i ∩ X)` is at most the number `cellNum i ^ 4` of the points of `T^{(i)}`.** -/
theorem layerCount_le_cellNum_pow (X : Finset (Site S.size)) :
    D.layerCount hi X ≤ S.cellNum i ^ 4 := by
  rw [← S.cells_num i hi, ← CubeGrid.card_idx]
  exact card_le_univ _

/-- **The number `N_i` is subadditive over finite unions.** -/
theorem layerCellCount_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset (Site S.size)) :
    D.layerCellCount hi (s.biUnion f) ≤ ∑ a ∈ s, D.layerCellCount hi (f a) := by
  classical
  refine (card_le_card fun y hy ↦ ?_).trans card_biUnion_le
  obtain ⟨hy, hyX⟩ := mem_inter.1 hy
  obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 (CubeGrid.mem_meeting.1 hyX)
  obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hxs
  exact mem_biUnion.2 ⟨a, ha, mem_inter.2 ⟨hy,
    CubeGrid.mem_meeting.2 (not_disjoint_iff.2 ⟨x, hx, hxa⟩)⟩⟩

/-- **A set which contains `Ω_i ∖ Ω_{i+1}` contains the whole layer `Γ_i`.** -/
theorem layerCount_eq_card_layer {X : Finset (Site S.size)} (h : D.Ω i \ D.Ω (i + 1) ⊆ X) :
    D.layerCount hi X = #(D.layer i hi) := by
  refine congrArg card (inter_eq_left.2 fun y hy ↦ CubeGrid.mem_pointsIn.2 (h ?_))
  exact D.mem_layer.1 hy

end DomainSeq

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **`Ω_i ∖ Ω_{i+1} ⊂ Ω_{i+1}^c ⊂ Z_j` for `i < j`** ([WL] `prop:large-field-weight`, the upper
bound). -/
theorem sdiff_subset_Z {i j : ℕ} (h : i < j) : ℓ.Ω i \ ℓ.Ω (i + 1) ⊆ ℓ.Z j := fun _ hx ↦
  ℓ.Z_mono h (ℓ.compl_Ω_subset_Z _ (mem_compl.2 (mem_sdiff.1 hx).2))

end Label

end CoreLean.WilsonLoop
