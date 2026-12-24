module

public import CoreLean.LADomLoc

@[expose] public section

/-! # Preimages of the lattice points under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii): the grid map carries the cubes of the grids in `Z` onto those
in `τ(Z)`, so that the constituents of the two settings correspond. For the surjectivity: a point `c'` of the lattice
of the spacing `L^{a+b}a₀` of the second setting whose fine site is `τ(x₀) + w`, with `x₀ + w` in `X̂` and `w` less
than half of both periods, is the image `cellMap c` of the point `c = 𝐞(x₀ + w)`, which lies on the lattice of the first
setting (`inLat_map_iff`, the vector of the grid map being a multiple of `L^{a+b}`) (`cellMap_pre`). Applied to the
centres of a union of cells of `π'_j` whose fine sites are such offsets, this gives a union of cells of `π_j` whose
image is the given one (`domMap_pre`).
* `cellMap_pre`, `domMap_pre`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit
  RetainedVariational

variable {G : WGrid}

/-- **A lattice point whose fine site is an image is the image of a lattice point** (see the module documentation). -/
lemma cellMap_pre {a b : ℕ} (hab : a + b ≤ G.T.mT + G.T.k) (hab' : a + b ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (a + b) : ℕ) : ℤ) ∣ G.τ.v μ) {x₀ : Site (SequenceAverages.N0 G.T)}
    (hx₀ : x₀ ∈ G.X) {w : Fin 4 → ℤ} (hw : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ))
    (hw' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) (hxw : ofs x₀ w ∈ G.X) {c' : Tor (ellT G.T'.L G.T'.mT)}
    (hc' : c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') a b)) (hcrd : crd G.T' 0 c' = ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) :
    ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) a b), crd G.T 0 c = ofs x₀ w ∧ G.cellMap c = c' := by
  have hτ : G.τ.map (ofs x₀ w) = crd G.T' 0 c' := (G.τ.map_ofs hx₀ hxw hw hw').trans hcrd.symm
  have hin' : Blocks.InLat G.T'.L (a + b) (G.τ.map (ofs x₀ w)) := by
    rw [hτ]; exact inLat_of_mem_lat G.T' (by rw [latPt_spec G.T' hc']; exact hc')
  have hin : Blocks.InLat G.T.L (a + b) (ofs x₀ w) := (G.inLat_map_iff hab hab' hvd hxw).2 hin'
  refine ⟨G.T.ef (ofs x₀ w), mem_lat_of_inLat G.T hin, crd_ef0 _, ?_⟩
  unfold cellMap
  rw [crd_ef0, hτ, latPt_spec G.T' hc']

/-- **A union of cells of `π'_j` whose centres' fine sites are offsets of images is an image** (see the module
documentation). -/
lemma domMap_pre {j : ℕ} (hmj : G.S.mM + j ≤ G.T.mT + G.T.k) (hmj' : G.S.mM + j ≤ G.T'.mT + G.T'.k)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + j) : ℕ) : ℤ) ∣ G.τ.v μ)
    {C' : Set (Tor (ellT G.T'.L G.T'.mT))} (hC' : C' ⊆ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM j))
    (hpre : ∀ c' ∈ C', ∃ x₀ ∈ G.X, ∃ w : Fin 4 → ℤ, (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ)) ∧
      (∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ)) ∧ ofs x₀ w ∈ G.X ∧ crd G.T' 0 c' = ofs (G.τ.map x₀) (w ∘ G.τ.σ.symm)) :
    ∃ C : Set (Tor (ellT G.T.L G.T.mT)), C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
      (∀ c ∈ C, crd G.T 0 c ∈ G.X) ∧ G.cellMap '' C = C' ∧
      G.domMap j (⋃ c ∈ C, cell (piSide (S := G.T) G.S.mM j) c) =
        ⋃ c' ∈ C', cell (piSide (S := G.T') G.S.mM j) c' := by
  have hpre' : ∀ c' ∈ C', ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j),
      crd G.T 0 c ∈ G.X ∧ G.cellMap c = c' := fun c' hc' => by
    obtain ⟨x₀, hx₀, w, hw, hw', hxw, hcrd⟩ := hpre c' hc'
    obtain ⟨c, hcL, hcc, hcm⟩ := cellMap_pre hmj hmj' hvd hx₀ hw hw' hxw (hC' hc') hcrd
    exact ⟨c, hcL, hcc ▸ hxw, hcm⟩
  set C : Set (Tor (ellT G.T.L G.T.mT)) := {c | c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) ∧
    crd G.T 0 c ∈ G.X ∧ G.cellMap c ∈ C'} with hCdef
  have hCL : C ⊆ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM j) := fun c hc => hc.1
  have himg : G.cellMap '' C = C' := by
    ext c'
    constructor
    · rintro ⟨c, hc, rfl⟩; exact hc.2.2
    · intro hc'
      obtain ⟨c, hcL, hcX, hcm⟩ := hpre' c' hc'
      exact ⟨c, ⟨hcL, hcX, hcm ▸ hc'⟩, hcm⟩
  refine ⟨C, hCL, fun c hc => hc.2.1, himg, ?_⟩
  rw [domMap_cubes hmj hCL, himg]

end WGrid
end GridMaps
end CoreLean
