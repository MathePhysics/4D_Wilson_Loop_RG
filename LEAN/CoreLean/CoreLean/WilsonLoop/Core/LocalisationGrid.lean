module

public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.WilsonLoop.Core.GridCentresTorus
public import CoreLean.WilsonLoop.Core.LayerBondBridge
public import CoreLean.WilsonLoop.Core.LocalisationChart
public import CoreLean.WilsonLoop.Core.WallGraph

/-!
# The grid of the old sequence

## Main definitions

With empty centre every point of the lattice of centres carries a parameter. The map
`Scales.gridIndex` reads its discrete index. It respects both site membership and wall steps,
including on the torus one cube across.

## Main statements

`StepLocalisationGrid.ofDomainSeq` gives the comparisons at order `n` for the old sequence of
any domain sequence. Truncation leaves no domain above the order `n`. Reblocking for the walks
changes neither the coordinates of its bonds nor the grid of parameters.
`StepLocalisationGrid.ofDomainSeq_reblock` identifies the grids obtained with and without
an intermediate reblocking.

## References

* Core `def:grids`, `def:sequence`, `eq:layers`, `def:step-setting`, `def:parameter-operators`.
* [WL] `sec:localisation-expansion`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal RetainedUnit
  WalkFamilies

namespace WilsonLoop.Scales

variable {S : Scales} {e : ℕ} (he : e ≤ S.mT + S.k)

/-- The index of a centre of the grid of side `a_e` of Core `def:grids`, extended
arbitrarily off its lattice. -/
def gridIndex : Tor (ellT S.L S.mT) → (S.grid e he).Idx :=
  Function.invFun fun i ↦ S.emb ((S.grid e he).centre i)

/-- On the centres, `gridIndex` is inverse to embedding the discrete centre. -/
@[simp] theorem gridIndex_emb_centre (i : (S.grid e he).Idx) :
    gridIndex he (S.emb ((S.grid e he).centre i)) = i :=
  Function.leftInverse_invFun (S.emb_injective.comp CubeGrid.centre_injective) i

variable {he} {c : Tor (ellT S.L S.mT)}

/-- A fine site in a closed torus cell has the index of its centre. -/
theorem gridIndex_eq_cubeOf (hc : c ∈ Lat _ (sp S.L S.k e)) {x : Site S.size}
    (hx : S.emb x ∈ cell (sp S.L S.k e) c) :
    gridIndex he c = (S.grid e he).cubeOf x := by
  obtain ⟨i, rfl⟩ := (S.mem_lat_iff_exists_centre he).1 hc
  rw [gridIndex_emb_centre]
  exact (CubeGrid.mem_sites.1 ((S.emb_mem_cell_centre_iff he).1 hx)).symm

/-- A step of length `a_e` in one direction adds a unit to the index of a centre. -/
theorem gridIndex_add_single (hc : c ∈ Lat _ (sp S.L S.k e)) (μ : Fin 4) :
    gridIndex he (c + Pi.single μ ((sp S.L S.k e : ℝ) : AddCircle (ellT S.L S.mT))) =
      gridIndex he c + unit _ μ := by
  obtain ⟨i, rfl⟩ := (S.mem_lat_iff_exists_centre he).1 hc
  rw [← emb_grid_centre_add_single he, gridIndex_emb_centre, gridIndex_emb_centre]
  rfl

/-- A step across a wall gives adjacency in the wall graph, or the same cube
when the grid has a single cube. -/
theorem gridIndex_stepIn {A : Set (Tor (ellT S.L S.mT))} (hA : A ⊆ Lat _ (sp S.L S.k e))
    {d : Tor (ellT S.L S.mT)} (h : StepIn _ (sp S.L S.k e) A c d) :
    gridIndex he c = gridIndex he d ∨
      (wallGraph (ZMod (S.grid e he).num)).Adj (gridIndex he c) (gridIndex he d) := by
  rcases h with ⟨hc, hd, μ, rfl | rfl⟩
  · rw [gridIndex_add_single (hA hc)]
    exact or_iff_not_imp_left.2 fun hne ↦ wallGraph_adj_add_unit (Ne.symm hne)
  · rw [gridIndex_add_single (hA hd)]
    exact or_iff_not_imp_left.2 fun hne ↦ (wallGraph_adj_add_unit hne).symm

end WilsonLoop.Scales

namespace WalkFamilies

variable {T : SeqDom}

/-- The physical side of the localisation cubes is the spacing at order `m + n`. -/
theorem piSide_eq_sp (m n : ℕ) : piSide (S := T) m n = sp T.L T.k (m + n) := by
  rw [piSide_eq, sp_eq_natCast_mul_eta]

/-- For empty centre the parameter cubes are all the centres of the lattice of
spacing `a_{m+n}` (Core `def:parameter-operators`). -/
theorem paramCubes_empty (m n : ℕ) :
    paramCubes (S := T) m n ∅ = Lat (ellT T.L T.mT) (sp T.L T.k (m + n)) := by
  have hs := piSide_eq_sp (T := T) m n
  ext c
  refine ⟨fun h ↦ hs ▸ h.1, fun h ↦ ⟨hs.symm ▸ h, fun he ↦ ?_⟩⟩
  exact he (show c ∈ cell (piSide (S := T) m n) c by
    rw [mem_cell, sub_self, norm_zero]
    exact half_pos (piSide_pos m n) |>.le)

end WalkFamilies

namespace WilsonLoop

/-- Truncating at the last full order leaves the single layer `Γ_n = T⁽ⁿ⁾`
(Core `eq:layers`). -/
theorem DomainSeq.isFull_oldSeq_of_forall_Ω_eq_univ {S : Scales} {e R n : ℕ} {he : e ≤ S.mT}
    [NeZero R] {D : DomainSeq S e he R} (h : ∀ i ≤ n, D.Ω i = Finset.univ) :
    (oldSeq D.toSeqDom n).IsFull n := by
  intro i
  change (if i ≤ n then S.toTorus (D.Ω i) else ∅) = _
  split_ifs with hi
  · rw [h i hi, Scales.toTorus_univ]
    rfl
  · rfl

/-- Reblocking at an intermediate exponent before truncation gives the same sequence
at the walk exponent (Core `def:sequence`, `def:parameter-operators`(i)). -/
theorem DomainSeq.walkSeq_reblock {S : Scales} {e R m w : ℕ} {he : e ≤ S.mT}
    [NeZero R] (D : DomainSeq S e he R) (n : ℕ) (hm : m ≤ e) (hw : w ≤ m) :
    walkSeq (D.reblock m hm).toSeqDom n w hw (retained_base_cells hw) =
      walkSeq D.toSeqDom n w (hw.trans hm) (retained_base_cells (hw.trans hm)) := by
  dsimp only [walkSeq, retainedBaseReblock]
  congr 1
  change R * S.L ^ (e - m) * S.L ^ (m - w) = R * S.L ^ (e - w)
  rw [mul_assoc, ← pow_add, show e - m + (m - w) = e - w by omega]

variable {S : Scales} {e R n w : ℕ} {he : e ≤ S.mT} [NeZero R]
  (D : DomainSeq S e he R) (hn : n ≤ S.k) (hw : w ≤ e) {p : ℕ} (hp : p + n ≤ S.mT + S.k)

local notation "Wseq" => walkSeq D.toSeqDom n w hw (retained_base_cells hw)

/-- The fine embedding on the walk sequence is the original embedding
(Core `def:grids`). -/
theorem DomainSeq.walkSeq_ef_eq_emb (x : Site (SequenceAverages.N0 Wseq)) :
    (Wseq).ef x = S.emb (x.cast D.size_eq_N0.symm) :=
  D.ef_eq_emb x

/-- The centre corresponding to the coarse site of a bond of order `n` is the first end of the
bond, also after reblocking for the walks (Core `def:grids`, `eq:layers`). -/
theorem DomainSeq.emb_centre_walkSeq_levelBond (b : LBond Wseq) (hb : b.scale = n) :
    S.emb ((S.cells n hn).centre (b.levelBond (T := Wseq) (Scales.cellNum_eq_nn hn).symm).2) =
      b.val.2.1 := by
  have hy : b.val.2.1 ∈ (Wseq).TL b.scale := b.property.2.1
  rw [hb] at hy
  exact D.emb_centre_crd hn hy

/-- The grid of the walks on the old sequence of Core `def:step-setting`, compared with the grid
`π_n` of side `L^p a_n`. The exponent `w` belongs to the walks, while the parameter cubes have
their own exponent `p`, in [WL] that of the block size `M`. Truncation at order `n` leaves no
domain of order `n + 1`. -/
def StepLocalisationGrid.ofDomainSeq : StepLocalisationGrid S p hn (S.grid (p + n) hp) where
  T := Wseq
  Ω_succ := ite_eq_right (Nat.not_succ_le_self n)
  L_eq := rfl
  size_eq := D.size_eq_N0
  layer_eq := (Scales.cellNum_eq_nn hn).symm
  hmn := hp
  cells := (finite_paramCubes (S := Wseq) p n ∅).toFinset
  centres := Set.Finite.coe_toFinset _
  index := Scales.gridIndex hp
  fine := by
    intro c hc x hx
    rw [Set.Finite.mem_toFinset, paramCubes_empty] at hc
    apply Scales.gridIndex_eq_cubeOf hc
    rw [piSide_eq_sp] at hx
    rw [D.walkSeq_ef_eq_emb hw] at hx
    exact hx
  coarse := by
    intro c hc b hb hbc
    rw [Set.Finite.mem_toFinset, paramCubes_empty] at hc
    change _ = (S.grid (p + n) hp).cubeOf _
    apply Scales.gridIndex_eq_cubeOf hc
    rw [piSide_eq_sp, ← D.emb_centre_walkSeq_levelBond hn hw b hb] at hbc
    exact hbc
  wall := by
    intro c d hstep
    rw [Set.Finite.coe_toFinset, paramCubes_empty, piSide_eq_sp] at hstep
    exact Scales.gridIndex_stepIn (Set.Subset.refl _) hstep

/-- Reblocking the old sequence for the walks preserves the separation product
of Core `def:parameter-operators`(i). -/
theorem StepLocalisationGrid.ofDomainSeq_separation :
    (StepLocalisationGrid.ofDomainSeq D hn hw hp).T.R * S.L ^ w = R * S.L ^ e :=
  retainedBaseReblock_R_mul_pow_mM (oldSeq D.toSeqDom n) hw (retained_base_cells hw)

/-- An intermediate reblocking does not change the grid of parameters
(Core `def:parameter-operators`(i)). -/
theorem StepLocalisationGrid.ofDomainSeq_reblock {m : ℕ} (hm : m ≤ e) (hw' : w ≤ m) :
    StepLocalisationGrid.ofDomainSeq (D.reblock m hm) hn hw' hp =
      StepLocalisationGrid.ofDomainSeq D hn (hw'.trans hm) hp := by
  unfold StepLocalisationGrid.ofDomainSeq
  congr 1
  exact D.walkSeq_reblock n hm hw'

end WilsonLoop

end CoreLean
