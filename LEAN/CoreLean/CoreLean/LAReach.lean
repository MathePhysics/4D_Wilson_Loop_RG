module

public import CoreLean.ParamLocalisationB
public import CoreLean.LAStepCells

@[expose] public section

/-! # Adjacency and reachability of the cells of `π_n` under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): "the operation `Y₀ ↦ Y₀^{∼2}` [is formed] from the cubes of
`π_n` and their adjacency", which `τ` carries. For sites `x, y` of `X̂` and a small offset `w`, `τx = τy + w` iff
`x = y + w` (`map_eq_ofs_iff`, from `τ.valMinAbs_sub`). So two cells of the lattice of side `Pa₀`, `P = L^{m+n}`, with
their fine sites in `X̂` are adjacent iff their images are (`cellMap_adj_iff`), a step inside a set `C` of such cells
corresponds to a step inside `cellMap '' C` (`stepIn_map_iff`), and the cells reached from `Y_c` inside `Y_c ∪ σ` are
carried onto those reached from the image of `Y_c` inside the image of `Y_c ∪ σ` (`reach_map_iff`).
* `map_eq_ofs_iff`, `ef_add_single`, `cell_adj_iff`, `GoodCell`, `cellMap_ef_crd`, `cellMap_inj_good`, `cellMap_adj_iff`,
  `stepIn_map_iff`, `reach_map_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A site is a small offset of another iff its image is that offset of the other image.** -/
lemma WGrid.map_eq_ofs_iff {G : WGrid} {x y : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (hy : y ∈ G.X)
    {w : Fin 4 → ℤ} (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ))
    (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) :
    G.τ.map x = ofs (G.τ.map y) (w ∘ G.τ.σ.symm) ↔ x = ofs y w := by
  constructor
  · intro h
    rw [ofs_vma y x]
    congr 1
    funext μ
    rw [← G.τ.valMinAbs_sub hx hy μ, h]
    exact (vma_ofs_sub _ (w ∘ G.τ.σ.symm) (fun i => hw' _) (G.τ.σ μ)).trans (congrArg w (G.τ.σ.symm_apply_apply μ))
  · intro h
    rw [h]
    exact G.τ.map_ofs hy (h ▸ hx) hw hw'

/-- The point of a fine site shifted by `P` in the direction `μ`. -/
lemma ef_add_single (T : SeqDom) (y : Site (SequenceAverages.N0 T)) (μ : Fin 4) (P : ℕ)
    (hP : 2 * (P : ℤ) < (SequenceAverages.N0 T : ℤ)) :
    T.ef (ofs y (Pi.single μ (P : ℤ))) =
      T.ef y + Pi.single μ (((P : ℝ) * SequenceAverages.a0 T : ℝ) : AddCircle (ellT T.L T.mT)) := by
  have hw : ∀ i, 2 * |(Pi.single μ (P : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 T : ℤ) := fun i => by
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]; exact hP
    · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith only [hP, Int.natCast_nonneg P]
  funext ν
  rw [ef_ofs T y _ hw ν, Pi.add_apply]
  by_cases hν : ν = μ
  · subst hν; rw [Pi.single_eq_same, Pi.single_eq_same]; push_cast; rfl
  · rw [Pi.single_eq_of_ne hν, Pi.single_eq_of_ne hν]; simp

/-- **Two cells are adjacent iff their fine sites differ by `P e_μ`.** -/
lemma cell_adj_iff (T : SeqDom) {u v : Tor (ellT T.L T.mT)} (hu : T.ef (crd T 0 u) = u) (hv : T.ef (crd T 0 v) = v)
    (μ : Fin 4) (P : ℕ) (hP : 2 * (P : ℤ) < (SequenceAverages.N0 T : ℤ)) :
    v = u + Pi.single μ (((P : ℝ) * SequenceAverages.a0 T : ℝ) : AddCircle (ellT T.L T.mT)) ↔
      crd T 0 v = ofs (crd T 0 u) (Pi.single μ (P : ℤ)) := by
  have e := ef_add_single T (crd T 0 u) μ P hP
  rw [hu] at e
  rw [← e]
  constructor
  · intro h
    apply ef_inj (S := T)
    rw [hv]; exact h
  · intro h
    rw [← hv, h]

namespace WGrid

variable {G : WGrid}

/-- **The cells of the lattice whose fine sites lie in `X̂`.** -/
def GoodCell (c : Tor (ellT G.T.L G.T.mT)) : Prop := G.T.ef (crd G.T 0 c) = c ∧ crd G.T 0 c ∈ G.X

lemma cellMap_ef_crd (c : Tor (ellT G.T.L G.T.mT)) : G.T'.ef (crd G.T' 0 (G.cellMap c)) = G.cellMap c := by
  unfold cellMap; rw [crd_ef0]

/-- **`cellMap` is injective on the good cells.** -/
lemma cellMap_inj_good {c₁ c₂ : Tor (ellT G.T.L G.T.mT)} (h₁ : GoodCell c₁) (h₂ : GoodCell c₂)
    (h : G.cellMap c₁ = G.cellMap c₂) : c₁ = c₂ := by
  have e1 : G.τ.map (crd G.T 0 c₁) = G.τ.map (crd G.T 0 c₂) := ef_inj (S := G.T') h
  have e2 := G.τ.injOn h₁.2 h₂.2 e1
  rw [← h₁.1, ← h₂.1, e2]

/-- **Two good cells are adjacent iff their images are.** -/
lemma cellMap_adj_iff {u v : Tor (ellT G.T.L G.T.mT)} (hu : GoodCell u) (hv : GoodCell v) (μ : Fin 4) (P : ℕ)
    (hP : 2 * (P : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hP' : 2 * (P : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.cellMap v = G.cellMap u + Pi.single (G.τ.σ μ) (((P : ℝ) * SequenceAverages.a0 G.T' : ℝ) : AddCircle (ellT G.T'.L G.T'.mT)) ↔
      v = u + Pi.single μ (((P : ℝ) * SequenceAverages.a0 G.T : ℝ) : AddCircle (ellT G.T.L G.T.mT)) := by
  have hw : ∀ i, 2 * |(Pi.single μ (P : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]; exact hP
    · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith only [hP, Int.natCast_nonneg P]
  have hw' : ∀ i, 2 * |(Pi.single μ (P : ℤ) : Fin 4 → ℤ) i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
    by_cases hi : i = μ
    · subst hi; rw [Pi.single_eq_same, abs_of_nonneg (Int.natCast_nonneg _)]; exact hP'
    · rw [Pi.single_eq_of_ne hi, abs_zero]; linarith only [hP', Int.natCast_nonneg P]
  rw [cell_adj_iff G.T' (cellMap_ef_crd u) (cellMap_ef_crd v) (G.τ.σ μ) P hP', cell_adj_iff G.T hu.1 hv.1 μ P hP]
  unfold cellMap
  rw [crd_ef0, crd_ef0, ← single_comp_symm G.τ.σ μ (P : ℤ)]
  exact G.map_eq_ofs_iff hv.2 hu.2 hw hw'

/-- **A step inside a set of good cells corresponds to a step inside its image.** -/
lemma stepIn_map_iff {C : Set (Tor (ellT G.T.L G.T.mT))} (hC : ∀ c ∈ C, GoodCell c)
    {u v : Tor (ellT G.T.L G.T.mT)} (hu : GoodCell u) (hv : GoodCell v) (P : ℕ)
    (hP : 2 * (P : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hP' : 2 * (P : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    StepIn (ellT G.T'.L G.T'.mT) ((P : ℝ) * SequenceAverages.a0 G.T') (G.cellMap '' C) (G.cellMap u) (G.cellMap v) ↔
      StepIn (ellT G.T.L G.T.mT) ((P : ℝ) * SequenceAverages.a0 G.T) C u v := by
  have hmem : ∀ {x}, GoodCell x → (G.cellMap x ∈ G.cellMap '' C ↔ x ∈ C) := fun {x} hx =>
    ⟨fun ⟨c, hc, e⟩ => (cellMap_inj_good (hC c hc) hx e) ▸ hc, fun h => Set.mem_image_of_mem _ h⟩
  unfold StepIn
  rw [hmem hu, hmem hv]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    G.τ.σ.exists_congr_right.symm.trans (exists_congr fun μ => or_congr ?_ ?_)
  · exact cellMap_adj_iff hu hv μ P hP hP'
  · exact cellMap_adj_iff hv hu μ P hP hP'

/-- **The cells reached from `Y_c` inside `Y_c ∪ σ` are carried.** -/
lemma reach_map_iff {Yc σ : Set (Tor (ellT G.T.L G.T.mT))} (hC : ∀ c ∈ Yc ∪ σ, GoodCell c)
    {c : Tor (ellT G.T.L G.T.mT)} (hc : GoodCell c) (P : ℕ)
    (hP : 2 * (P : ℤ) < (SequenceAverages.N0 G.T : ℤ)) (hP' : 2 * (P : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    (∃ c₀ ∈ G.cellMap '' Yc, Relation.ReflTransGen
        (StepIn (ellT G.T'.L G.T'.mT) ((P : ℝ) * SequenceAverages.a0 G.T') (G.cellMap '' Yc ∪ G.cellMap '' σ))
        c₀ (G.cellMap c)) ↔
      (∃ c₀ ∈ Yc, Relation.ReflTransGen (StepIn (ellT G.T.L G.T.mT) ((P : ℝ) * SequenceAverages.a0 G.T) (Yc ∪ σ))
        c₀ c) := by
  rw [← Set.image_union]
  constructor
  · rintro ⟨_, ⟨c₀, hc₀, rfl⟩, hR⟩
    have hg₀ : GoodCell c₀ := hC c₀ (Or.inl hc₀)
    refine ⟨c₀, hc₀, ?_⟩
    have key : ∀ x', Relation.ReflTransGen
        (StepIn (ellT G.T'.L G.T'.mT) ((P : ℝ) * SequenceAverages.a0 G.T') (G.cellMap '' (Yc ∪ σ))) (G.cellMap c₀) x' →
        ∀ x, GoodCell x → G.cellMap x = x' →
          Relation.ReflTransGen (StepIn (ellT G.T.L G.T.mT) ((P : ℝ) * SequenceAverages.a0 G.T) (Yc ∪ σ)) c₀ x := by
      intro x' hx'
      induction hx' with
      | refl =>
        intro x hx e
        rw [cellMap_inj_good hx hg₀ e]
      | tail _ hst ih =>
        intro x hx e
        obtain ⟨b, hb, rfl⟩ := hst.1
        have hgb := hC b hb
        refine Relation.ReflTransGen.tail (ih b hgb rfl) ?_
        rw [← e] at hst
        exact (stepIn_map_iff hC hgb hx P hP hP').1 hst
    exact key _ hR c hc rfl
  · rintro ⟨c₀, hc₀, hR⟩
    refine ⟨G.cellMap c₀, Set.mem_image_of_mem _ hc₀, ?_⟩
    exact hR.lift G.cellMap fun a b hab => (stepIn_map_iff hC (hC a hab.1) (hC b hab.2.1) P hP hP').2 hab

end WGrid

end GridMaps
end CoreLean
