import CoreLean.LAReach
import CoreLean.LAStepEquiv
import CoreLean.RemCubeLift
import CoreLean.RemLocalIFinal
import CoreLean.GridCellsMeet

/-! # The parameter cells of the step cubes under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the parameters of a cube `□` of the step are the cubes of
`π_n` not in `Y_c(□)` (`stepSigma0`). A cell of the lattice lies in a union of cells of the lattice iff it is one of
them (`cell_sub_union_iff`, from `cell_unique`), so the cells of `Y \ Y_c(□)` are parameters (`sub_stepSigma0`). The lift
`liftF σ₀ σ` of a set `σ ⊆ σ₀` of parameters has the cells `σ` (`finT_liftF`), and a bijection `σ ≃ σ''` of the cells
gives one of the lifts (`liftEquiv`). For a cube `□` with `Y_c(□) ⊆ Y` and its image `□'` with
`Y_c(□') = cellMap '' Y_c(□)`, the reach predicates of the lifts of `Y \ Y_c(□)` and of its image correspond
(`step_reach_iff`, from `reach_map_iff`).
* `cell_sub_union_iff`, `sub_stepSigma0`, `finT_liftF`, `mem_liftF_iff`, `liftEquiv`, `forall_liftF`,
  `image_sdiff_good`, `goodCell_of_lat`, `step_reach_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RemainderLocal WalkLocal

/-- **A cell of the lattice lies in a union of cells of the lattice iff it is one of them.** -/
lemma cell_sub_union_iff {S : SeqDom} {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) {F : Finset (Tor (ellT S.L S.mT))}
    (hF : ∀ c' ∈ F, c' ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n)) :
    cell (piSide (S := S) m n) c ⊆ ⋃ c' ∈ F, cell (piSide (S := S) m n) c' ↔ c ∈ F := by
  constructor
  · intro h
    have hself : S.ef (crd S 0 c) ∈ cell (piSide (S := S) m n) c := by
      rw [latPt_spec S hc, mem_cell, sub_self, norm_zero]
      exact (div_pos (piSide_pos m n) two_pos).le
    obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 (h hself)
    obtain ⟨hc'F, hx⟩ := Set.mem_iUnion.1 hc'
    rw [cell_unique hmn hc (hF c' hc'F) hself hx]
    exact hc'F
  · intro h
    exact Set.subset_biUnion_of_mem (u := fun c' => cell (piSide (S := S) m n) c') h

/-- **The cells of `Y` outside `Y_c(□)` are parameters of `□`.** -/
lemma sub_stepSigma0 (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hmn : S.mM + n ≤ (walkSeq S n mw hmw' hC).mT + (walkSeq S n mw hmw' hC).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) {Y : Finset (Tor (ellT (walkSeq S n mw hmw' hC).L
      (walkSeq S n mw hmw' hC).mT))}
    (hYL : ∀ c ∈ Y, c ∈ Lat (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT)
      (piSide (S := walkSeq S n mw hmw' hC) S.mM n)) :
    Y \ stepCellsW S n mw hmw' hC k ⊆ stepSigma0 S n mw hmw' hC hmn k := by
  intro c hc
  obtain ⟨hcY, hcn⟩ := Finset.mem_sdiff.1 hc
  refine Finset.mem_filter.2 ⟨(lat_piSide_finite hmn).mem_toFinset.2 (hYL c hcY), ?_⟩
  rw [stepYc, cell_sub_union_iff hmn (hYL c hcY) (fun c' hc' => stepCells_lat S n mw hmw' hC k hc')]
  exact hcn

/-- **The lift of a set of parameters has its cells.** -/
lemma finT_liftF {T : SeqDom} {σ₀ σ : Finset (Tor (ellT T.L T.mT))} (hσ : σ ⊆ σ₀) :
    finT (liftF σ₀ σ) = σ := by
  ext c
  constructor
  · intro hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
    exact (Finset.mem_filter.1 ha).2
  · intro hc
    exact Finset.mem_map.2 ⟨⟨c, hσ hc⟩, Finset.mem_filter.2 ⟨Finset.mem_attach _ _, hc⟩, rfl⟩

lemma mem_liftF_iff {β : Type*} [DecidableEq β] {σ₀ σ : Finset β} (a : σ₀) : a ∈ liftF σ₀ σ ↔ a.val ∈ σ := by
  unfold liftF
  simp

/-- **The bijection of the lifts** induced by a bijection of the cells. -/
def liftEquiv {β β' : Type*} [DecidableEq β] [DecidableEq β'] {σ₀ σ : Finset β} {σ₀' σ'' : Finset β'}
    (hσ : σ ⊆ σ₀) (hσ' : σ'' ⊆ σ₀') (e : σ ≃ σ'') : liftF σ₀ σ ≃ liftF σ₀' σ'' where
  toFun a := ⟨⟨(e ⟨a.1.1, (mem_liftF_iff a.1).1 a.2⟩).1, hσ' (e _).2⟩, (mem_liftF_iff _).2 (e _).2⟩
  invFun a := ⟨⟨(e.symm ⟨a.1.1, (mem_liftF_iff a.1).1 a.2⟩).1, hσ (e.symm _).2⟩, (mem_liftF_iff _).2 (e.symm _).2⟩
  left_inv a := by
    apply Subtype.ext; apply Subtype.ext
    simp
  right_inv a := by
    apply Subtype.ext; apply Subtype.ext
    simp

/-- Membership in a lift, for a property of the cells. -/
lemma forall_liftF {β : Type*} [DecidableEq β] {σ₀ σ : Finset β} (hσ : σ ⊆ σ₀) (p : β → Prop) :
    (∀ c ∈ liftF σ₀ σ, p c.val) ↔ ∀ c ∈ σ, p c :=
  ⟨fun h c hc => h ⟨c, hσ hc⟩ ((mem_liftF_iff _).2 hc), fun h c hc => h c.val ((mem_liftF_iff c).1 hc)⟩

namespace WGrid

variable {G : WGrid}

/-- The image of the cells of `Y` outside a subset `F ⊆ Y` is the image of `Y` outside the image of `F`. -/
lemma image_sdiff_good {Y F : Finset (Tor (ellT G.T.L G.T.mT))} (hY : ∀ c ∈ Y, GoodCell c) (hF : F ⊆ Y) :
    Y.image G.cellMap \ F.image G.cellMap = (Y \ F).image G.cellMap := by
  ext c'
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc, rfl⟩, hn⟩
    exact ⟨c, ⟨hc, fun hcF => hn ⟨c, hcF, rfl⟩⟩, rfl⟩
  · rintro ⟨c, ⟨hc, hcF⟩, rfl⟩
    refine ⟨⟨c, hc, rfl⟩, ?_⟩
    rintro ⟨d, hd, e⟩
    exact hcF (cellMap_inj_good (hY d (hF hd)) (hY c hc) e ▸ hd)

/-- A cell of the lattice with its fine site in `X̂` is good. -/
lemma goodCell_of_lat {c : Tor (ellT G.T.L G.T.mT)}
    (hc : c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)) (hcX : crd G.T 0 c ∈ G.X) : GoodCell c :=
  ⟨latPt_spec G.T hc, hcX⟩

/-- **The reach predicates of the lifts of `Y \ Y_c(□)` and of its image correspond.** -/
theorem step_reach_iff (hmM : G.S'.mM = G.S.mM)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) ∧ crd G.T 0 c ∈ G.X)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S G.n) G.n)) (k' : Fin 4 → Fin (StepCubes.stepQ (oldSeq G.S' G.n) G.n))
    (hkY : stepCellsW G.S G.n G.mw G.hmw G.hC k ⊆ Y)
    (hk' : stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' = (stepCellsW G.S G.n G.mw G.hmw G.hC k).image G.cellMap) :
    (∀ c ∈ liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
        (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k'),
      c.val ∈ reachCells (S := G.T') G.S'.mM G.n (stepCellsW G.S' G.n G.mw G.hmw' G.hC' k' : Set _)
        (finT (liftF (stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k')
          (Y.image G.cellMap \ stepCellsW G.S' G.n G.mw G.hmw' G.hC' k')) : Set _)) ↔
    (∀ c ∈ liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k),
      c.val ∈ reachCells (S := G.T) G.S.mM G.n (stepCellsW G.S G.n G.mw G.hmw G.hC k : Set _)
        (finT (liftF (stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k) (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k)) : Set _)) := by
  have hgood : ∀ c ∈ Y, GoodCell c := fun c hc => goodCell_of_lat (hY c hc).1 (hY c hc).2
  have hYL : ∀ c ∈ Y, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n) := fun c hc => (hY c hc).1
  have hYL' : ∀ c ∈ Y.image G.cellMap, c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    rw [hmM]
    exact G.cellMap_lat hvd hdN hdN' (hY d hd).1 (hY d hd).2
  have hσ := sub_stepSigma0 G.S G.n G.mw G.hmw G.hC hmn k hYL
  have hσ' := sub_stepSigma0 G.S' G.n G.mw G.hmw' G.hC' hmn' k' hYL'
  rw [finT_liftF hσ, finT_liftF hσ', forall_liftF hσ, forall_liftF hσ', hk', image_sdiff_good hgood hkY,
    Finset.forall_mem_image]
  refine forall₂_congr fun c hc => ?_
  have hcY : c ∈ Y := (Finset.mem_sdiff.1 hc).1
  have hside : piSide (S := G.T) G.S.mM G.n = (((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ)) * SequenceAverages.a0 G.T :=
    piSide_eq_a0 G.T _ _
  have hside' : piSide (S := G.T') G.S'.mM G.n = (((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℝ)) * SequenceAverages.a0 G.T' := by
    rw [piSide_eq_a0 G.T' _ _, hmM, show G.T'.L = G.S.L from G.hL]
  show (∃ c₀ ∈ ((Finset.image G.cellMap (stepCellsW G.S G.n G.mw G.hmw G.hC k) : Finset _) : Set _),
      Relation.ReflTransGen (StepIn (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S'.mM G.n)
        (((Finset.image G.cellMap (stepCellsW G.S G.n G.mw G.hmw G.hC k) : Finset _) : Set _) ∪
          ((Finset.image G.cellMap (Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k) : Finset _) : Set _))) c₀ (G.cellMap c)) ↔
    (∃ c₀ ∈ ((stepCellsW G.S G.n G.mw G.hmw G.hC k : Finset _) : Set _),
      Relation.ReflTransGen (StepIn (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n)
        (((stepCellsW G.S G.n G.mw G.hmw G.hC k : Finset _) : Set _) ∪
          ((Y \ stepCellsW G.S G.n G.mw G.hmw G.hC k : Finset _) : Set _))) c₀ c)
  rw [hside, hside', Finset.coe_image, Finset.coe_image]
  refine reach_map_iff (fun d hd => ?_) (hgood c hcY) _ hP hP'
  rcases hd with hd | hd
  · exact hgood d (hkY hd)
  · exact hgood d (Finset.mem_sdiff.1 hd).1

end WGrid

end GridMaps
end CoreLean
