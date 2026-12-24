module

public import CoreLean.GridCellsPi

@[expose] public section

/-! # The cells of `π_n` and their images under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the parameters of the expansions are indexed by the
cells of `π_n`, and those of the second setting by the image cells. The image of a cell centre is the image of its fine
site (`cellMap`); a cell centre is the image under `𝐞` of its fine site (`latPt_spec`), `𝐞` is injective (`ef_inj`)
and so is `τ` on `X`, so the cells whose fine sites lie in `X` have distinct images (`cellMap_injOnL`), and a finite set of
them is in bijection with its image (`cellEquivL`, `cellEquivL_apply`).
* `cellMap_injOnL`, `cellImage`, `cellEquivL`, `cellEquivL_apply`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages

namespace WGrid

variable (G : WGrid) {m n : ℕ}

/-- **The images of distinct cells with their fine sites in `X` are distinct.** -/
lemma cellMap_injOnL {c₁ c₂ : Tor (ellT G.T.L G.T.mT)} (h₁ : c₁ ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n))
    (h₂ : c₂ ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n)) (hX₁ : crd G.T 0 c₁ ∈ G.X)
    (hX₂ : crd G.T 0 c₂ ∈ G.X) (h : G.cellMap c₁ = G.cellMap c₂) : c₁ = c₂ := by
  have e1 : G.τ.map (crd G.T 0 c₁) = G.τ.map (crd G.T 0 c₂) := ef_inj (S := G.T') h
  have e2 := G.τ.injOn hX₁ hX₂ e1
  rw [← latPt_spec G.T h₁, ← latPt_spec G.T h₂, e2]

/-- **The image of a finite set of cells.** -/
def cellImage (σ : Finset (Tor (ellT G.T.L G.T.mT))) : Finset (Tor (ellT G.T'.L G.T'.mT)) :=
  σ.image G.cellMap

/-- **A finite set of cells with their fine sites in `X` is in bijection with its image.** -/
def cellEquivL (σ : Finset (Tor (ellT G.T.L G.T.mT)))
    (hσ : ∀ c ∈ σ, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n) ∧ crd G.T 0 c ∈ G.X) :
    σ ≃ G.cellImage σ :=
  Equiv.ofBijective (fun c => ⟨G.cellMap c.1, Finset.mem_image_of_mem _ c.2⟩)
    ⟨fun c₁ c₂ h => Subtype.ext (G.cellMap_injOnL (hσ _ c₁.2).1 (hσ _ c₂.2).1 (hσ _ c₁.2).2 (hσ _ c₂.2).2
      (congrArg Subtype.val h)),
     fun c' => by
      obtain ⟨c, hc, hcc⟩ := Finset.mem_image.1 c'.2
      exact ⟨⟨c, hc⟩, Subtype.ext hcc⟩⟩

lemma cellEquivL_apply (σ : Finset (Tor (ellT G.T.L G.T.mT)))
    (hσ : ∀ c ∈ σ, c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n) ∧ crd G.T 0 c ∈ G.X) (c : σ) :
    (G.cellEquivL σ hσ c).1 = G.cellMap c.1 := rfl

end WGrid
end GridMaps
end CoreLean
