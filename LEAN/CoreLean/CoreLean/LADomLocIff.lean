module

public import CoreLean.LADomLoc

@[expose] public section

/-! # The localisation domains of the two settings correspond

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the grid map carries the domains of the old terms in `Y` onto
those in `τ(Y)`. A union of cells of `π_j` with the centres `C` is a localisation domain iff any two centres are joined
by a chain in `C` of centres sharing walls (`isLocDomain_cubes_iff`, the centres being determined by the union,
`domCells_cubes`). The chains in `C` and in `cellMap '' C` correspond, `cellMap` being injective on the good centres
and the walls corresponding (`cellMap_adj_iff`) (`chain_map_iff`); hence `X` is a localisation domain of `π_j` iff
`τ(X)` is one of `π'_j` (`isLocDomain_domMap_iff`).
* `isLocDomain_cubes_iff`, `chain_map_iff`, `isLocDomain_domMap_iff`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

variable {G : WGrid}

/-- **A union of cells is a localisation domain iff its centres are joined by chains of walls.** -/
lemma isLocDomain_cubes_iff {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) :
    IsLocDomain G.S j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) ↔
      ∀ c ∈ C, ∀ c' ∈ C, Relation.ReflTransGen (fun a b : Tor (ellT G.T.L G.T.mT) => a ∈ C ∧ b ∈ C ∧
        ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b) c c' := by
  constructor
  · rintro ⟨C₀, hCL₀, hXC₀, hconn⟩
    set C₁ : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hC₁
    have hCL₁ : C₁ ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
    have hX₁ : (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) = ⋃ c ∈ C₁, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
    have e : C = C₁ := by
      rw [← domCells_cubes hmj hC, ← domCells_cubes hmj hCL₁, hX₁]
    rw [e]
    exact hconn
  · intro h
    exact ⟨C, hC, rfl, h⟩

variable (hmM : G.S'.mM = G.S.mM) {j : ℕ}
  (hsm : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))

include hmM hsm hsm' in
/-- **The chains of walls in the good centres `C` and in their images correspond.** -/
lemma chain_map_iff {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X)
    {c₁ c₂ : Tor (ellT G.T.L G.T.mT)} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    Relation.ReflTransGen (fun a b : Tor (ellT G.T'.L G.T'.mT) => a ∈ G.cellMap '' C ∧ b ∈ G.cellMap '' C ∧
        ShareWall G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) j) a b) (G.cellMap c₁) (G.cellMap c₂) ↔
      Relation.ReflTransGen (fun a b : Tor (ellT G.T.L G.T.mT) => a ∈ C ∧ b ∈ C ∧
        ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b) c₁ c₂ := by
  set P : ℕ := G.S.L ^ (G.S.mM + j) with hPdef
  have hgood : ∀ c ∈ C, GoodCell (G := G) c := fun c hc => ⟨latPt_spec G.T (hC hc), hCX c hc⟩
  have hs : piSide (S := G.T) G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hs' : piSide (S := G.T') G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_corr, hs, a0_eq_real]
  -- the walls of good centres and of their images correspond
  have hwall : ∀ a ∈ C, ∀ b ∈ C, ShareWall G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) j) (G.cellMap a) (G.cellMap b) ↔
      ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b := by
    intro a ha b hb
    unfold ShareWall wallVec
    rw [gridSide_eq_piSideT' hmM, hs', gridSide_eq_piSideT, hs]
    refine G.τ.σ.exists_congr_right.symm.trans (exists_congr fun μ => or_congr ?_ ?_)
    · exact cellMap_adj_iff (hgood a ha) (hgood b hb) μ P hsm hsm'
    · exact cellMap_adj_iff (hgood b hb) (hgood a ha) μ P hsm hsm'
  constructor
  · intro h
    -- induct along the chain of images, choosing preimages in `C`
    have key : ∀ y, Relation.ReflTransGen (fun a b : Tor (ellT G.T'.L G.T'.mT) => a ∈ G.cellMap '' C ∧
        b ∈ G.cellMap '' C ∧ ShareWall G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) j) a b) (G.cellMap c₁) y →
        ∀ c ∈ C, G.cellMap c = y → Relation.ReflTransGen (fun a b : Tor (ellT G.T.L G.T.mT) => a ∈ C ∧ b ∈ C ∧
          ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b) c₁ c := by
      intro y hy
      induction hy with
      | refl =>
        intro c hc e
        rw [cellMap_inj_good (hgood c hc) (hgood c₁ hc₁) e]
      | tail _ hbc ih =>
        intro c hc e
        obtain ⟨⟨b₀, hb₀, rfl⟩, -, hw⟩ := hbc
        refine Relation.ReflTransGen.tail (ih b₀ hb₀ rfl) ⟨hb₀, hc, ?_⟩
        rw [← e] at hw
        exact (hwall b₀ hb₀ c hc).1 hw
    exact key _ h c₂ hc₂ rfl
  · intro h
    exact Relation.ReflTransGen.lift G.cellMap (fun a b hab => ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩,
      (hwall a hab.1 b hab.2.1).2 hab.2.2⟩) _ _ h

include hmM hsm hsm' in
/-- **`X` is a localisation domain of `π_j` iff `τ(X)` is one of `π'_j`**, for a union of cells with centres in `X̂`. -/
theorem isLocDomain_domMap_iff (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T')
    (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) (hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) (hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X) :
    IsLocDomain G.S' j (G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c)) ↔
      IsLocDomain G.S j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) := by
  have hC' : G.cellMap '' C ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) := by
    rintro _ ⟨c, hc, rfl⟩; exact G.cellMap_lat hvd hdN hdN' (hC hc) (hCX c hc)
  have hmj'' : G.S'.mM + j ≤ (walkSeq G.S' G.n G.mw G.hmw' G.hC').mT + (walkSeq G.S' G.n G.mw G.hmw' G.hC').k := by
    rw [hmM]; exact hmj'
  rw [domMap_cubes hmj hC, isLocDomain_cubes_iff hmj hC]
  -- the second setting: the same criterion
  have h' : IsLocDomain G.S' j (⋃ c' ∈ G.cellMap '' C, cell (piSide (S := G.T') G.S.mM j) c') ↔
      ∀ c ∈ G.cellMap '' C, ∀ c' ∈ G.cellMap '' C, Relation.ReflTransGen (fun a b : Tor (ellT G.T'.L G.T'.mT) =>
        a ∈ G.cellMap '' C ∧ b ∈ G.cellMap '' C ∧ ShareWall G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) j) a b) c c' := by
    constructor
    · rintro ⟨C₀, hCL₀, hXC₀, hconn⟩
      set C₁ : Set (Tor (ellT G.T'.L G.T'.mT)) := C₀ with hC₁
      have hCL₁ : C₁ ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) := by
        intro c hc; have := hCL₀ hc; rwa [gridSide_eq_piSideT' hmM] at this
      have hX₁ : (⋃ c' ∈ G.cellMap '' C, cell (piSide (S := G.T') G.S.mM j) c') =
          ⋃ c ∈ C₁, cell (piSide (S := G.T') G.S.mM j) c := by
        have := hXC₀; rw [gridSide_eq_piSideT' hmM] at this; exact this
      have e : G.cellMap '' C = C₁ := by
        have u : ∀ D : Set (Tor (ellT G.T'.L G.T'.mT)),
            D ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) →
            {c | c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j) ∧
              cell (piSide (S := G.T') G.S.mM j) c ⊆ ⋃ c ∈ D, cell (piSide (S := G.T') G.S.mM j) c} = D := by
          intro D hD
          ext c
          constructor
          · rintro ⟨hcL, hsub⟩
            have hself : G.T'.ef (crd G.T' 0 c) ∈ cell (piSide (S := G.T') G.S.mM j) c := by
              rw [latPt_spec G.T' hcL, mem_cell, sub_self, norm_zero]
              exact (div_pos (piSide_pos _ _) two_pos).le
            obtain ⟨c', hc'D, hc'⟩ := Set.mem_iUnion₂.1 (hsub hself)
            have hmj2 : G.S.mM + j ≤ G.T'.mT + G.T'.k := hmj'
            rw [cell_unique hmj2 hcL (hD hc'D) hself hc']
            exact hc'D
          · intro hc
            exact ⟨hD hc, Set.subset_biUnion_of_mem (u := fun c' => cell (piSide (S := G.T') G.S.mM j) c') hc⟩
        rw [← u _ hC', ← u _ hCL₁, hX₁]
      rw [e]
      exact hconn
    · intro h
      refine ⟨G.cellMap '' C, ?_, ?_, h⟩
      · rw [gridSide_eq_piSideT' hmM]; exact hC'
      · rw [gridSide_eq_piSideT' hmM]; rfl
  refine h'.trans ?_
  constructor
  · intro h c hc c' hc'
    exact (chain_map_iff hmM hsm hsm' hC hCX hc hc').1 (h _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩)
  · rintro h _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact (chain_map_iff hmM hsm hsm' hC hCX hc hc').2 (h c hc c' hc')

end WGrid
end GridMaps
end CoreLean
