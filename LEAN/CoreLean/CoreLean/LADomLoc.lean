module

public import CoreLean.LADomMap

@[expose] public section

/-! # The localisation domains of the old terms under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the domains `X' ⊂ Y` of the old terms at the scales `j ⩽ n`
and their base points are carried by the grid map. A localisation domain of `π_j` (`IsLocDomain`, `def:localisation`)
is a union of cubes of `π_j` any two of which are joined by a chain of its cubes in which consecutive cubes share a
wall. The image `τ(X)` (`domMap`) is the union of the cubes about the images of the centres; the centres of two cubes
share a wall iff their images do (`cellMap_adj_iff`, the vector of the grid map being a multiple of `Ma_j` and `2Ma_j`
less than both periods), so the chains are carried and `τ(X)` is a localisation domain of `π'_j`
(`isLocDomain_domMap`). The base points are points of the lattice `T^{(j)}` (`TL`), carried to those of `T'^{(j)}`
(`cellMap_TL`).
* `gridSide_eq_piSideT`, `gridSide_eq_piSideT'`, `domMap_cubes`, `isLocDomain_domMap`, `cellMap_TL`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

namespace WGrid

variable {G : WGrid}

/-- The side of the cubes of `π_j` of `IsLocDomain` is the side of the cells of `π_j`. -/
lemma gridSide_eq_piSideT (j : ℕ) : gridSide G.S (G.S.L ^ G.S.mM) j = piSide (S := G.T) G.S.mM j := rfl

lemma gridSide_eq_piSideT' (hmM : G.S'.mM = G.S.mM) (j : ℕ) :
    gridSide G.S' (G.S'.L ^ G.S'.mM) j = piSide (S := G.T') G.S.mM j := by
  rw [← hmM]; rfl

/-- **The image of a union of cells is the union of the image cells.** -/
lemma domMap_cubes {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {C : Set (Tor (ellT G.T.L G.T.mT))}
    (hC : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j)) :
    G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) =
      ⋃ c' ∈ G.cellMap '' C, cell (piSide (S := G.T') G.S.mM j) c' := by
  unfold domMap
  rw [domCells_cubes hmj hC, Set.biUnion_image]

variable (hmM : G.S'.mM = G.S.mM) {j : ℕ}
  (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
  (hdN : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + j) ∣ SequenceAverages.N0 G.T')
  (hsm : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
  (hsm' : 2 * ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))

include hmM hvd hdN hdN' hsm hsm' in
/-- **The image of a localisation domain of `π_j` whose cube centres lie in `X̂` is one of `π'_j`.** -/
theorem isLocDomain_domMap (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) {X : Set (Tor (ellT G.T.L G.T.mT))}
    (hX : IsLocDomain G.S j X) (hXc : ∀ c ∈ G.domCells j X, crd G.T 0 c ∈ G.X) :
    IsLocDomain G.S' j (G.domMap j X) := by
  set P : ℕ := G.S.L ^ (G.S.mM + j) with hPdef
  obtain ⟨C₀, hCL₀, hXC₀, hconn⟩ := hX
  set C : Set (Tor (ellT G.T.L G.T.mT)) := C₀ with hCdef
  have hCL' : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := hCL₀
  have hXC' : X = ⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c := hXC₀
  have hCX : ∀ c ∈ C, crd G.T 0 c ∈ G.X := fun c hc =>
    hXc c (by rw [hXC', domCells_cubes hmj hCL']; exact hc)
  have hgood : ∀ c ∈ C, GoodCell (G := G) c := fun c hc => ⟨latPt_spec G.T (hCL' hc), hCX c hc⟩
  have hs : piSide (S := G.T) G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T := by
    rw [WalkFamilies.piSide_eq]; rfl
  have hs' : piSide (S := G.T') G.S.mM j = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [piSide_corr, hs, a0_eq_real]
  -- the walls are carried
  have hwall : ∀ a ∈ C, ∀ b ∈ C, ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b →
      ShareWall G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) j) (G.cellMap a) (G.cellMap b) := by
    intro a ha b hb ⟨μ, h⟩
    refine ⟨G.τ.σ μ, ?_⟩
    unfold wallVec at h ⊢
    rw [gridSide_eq_piSideT, hs] at h
    rw [gridSide_eq_piSideT' hmM, hs']
    rcases h with h | h
    · left
      exact (cellMap_adj_iff (hgood a ha) (hgood b hb) μ P hsm hsm').2 h
    · right
      exact (cellMap_adj_iff (hgood b hb) (hgood a ha) μ P hsm hsm').2 h
  refine ⟨G.cellMap '' C, ?_, ?_, ?_⟩
  · rintro c' ⟨c, hc, rfl⟩
    rw [gridSide_eq_piSideT' hmM]
    exact G.cellMap_lat hvd hdN hdN' (hCL' hc) (hCX c hc)
  · show G.domMap j X = ⋃ c' ∈ G.cellMap '' C, cell (gridSide G.S' (G.S'.L ^ G.S'.mM) j) c'
    rw [gridSide_eq_piSideT' hmM, hXC', domMap_cubes hmj hCL']
  · rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩
    have hch : Relation.ReflTransGen (fun a b : Tor (ellT G.T.L G.T.mT) => a ∈ C ∧ b ∈ C ∧
        ShareWall G.S (gridSide G.S (G.S.L ^ G.S.mM) j) a b) c₁ c₂ := hconn c₁ hc₁ c₂ hc₂
    refine Relation.ReflTransGen.lift G.cellMap (fun a b hab => ?_) _ _ hch
    exact ⟨⟨a, hab.1, rfl⟩, ⟨b, hab.2.1, rfl⟩, hwall a hab.1 b hab.2.1 hab.2.2⟩

/-- **The points of `T^{(j)}` in `X̂` are carried to points of `T'^{(j)}`.** -/
lemma cellMap_TL {j : ℕ} (hv : G.τ.isId = false → ∀ μ, ((G.S.L ^ (0 + j) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (0 + j) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (0 + j) ∣ SequenceAverages.N0 G.T')
    {z : Tor (ellT G.T.L G.T.mT)} (hz : z ∈ G.T.TL j) (hzX : crd G.T 0 z ∈ G.X) : G.cellMap z ∈ G.T'.TL j := by
  have h : z ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) 0 j) := by
    rw [lat_piSide_eq, zero_add]; exact hz
  have h' := G.cellMap_lat hv hdN hdN' h hzX
  rw [lat_piSide_eq, zero_add] at h'
  exact h'

end WGrid
end GridMaps
end CoreLean
