module

public import CoreLean.GridBIW2
public import CoreLean.GridDG31
public import CoreLean.LANormTransport
public import CoreLean.LACellEquiv

@[expose] public section

/-! # The parameter of an image walk

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: the operators with parameters of the second
setting are formed with the parameters of the image cells. The parameter of a walk is the product of the parameters of
the cells of `π_n` outside `Y_c` which meet `X(ω)` (`walkParam`). For an image walk `ω' = τω` with `X(ω) ⊂ X`,
`X(ω') = τ(X(ω))` (`walkImage_X`), and a point of `X` lies in a cell with its fine site in `X` iff its image lies in
the image cell (`mem_cell_map`). So, when the cells meeting `X(ω)` have their fine sites in `X`, every cell of the
second torus meeting `X(ω')` is the image of such a cell, the cells outside `Y_c` and `Y'_c` correspond, and the
parameters of corresponding cells are equal, the cells of the two products correspond under the injective map
`cellMap` and the parameters agree (`walkParam_image`).
* `walkParam_image`. -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages

namespace WGrid

variable (G : WGrid)

/-- **The parameter of an image walk is the parameter of the walk** (see the module documentation). -/
theorem walkParam_image {RW : ℕ} {ω : RWalk G.hD RW} {ω' : RWalk G.hD' RW} (h : WalkImage G.τ G.hk ω ω')
    (hX : ω.X ⊆ G.X) (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T) (m n : ℕ)
    (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (s : Tor (ellT G.T.L G.T.mT) → ℂ) (s' : Tor (ellT G.T'.L G.T'.mT) → ℂ)
    -- the cells meeting `X(ω)` have their fine sites in `X`
    (hcen : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n),
      (∃ x ∈ ω.X, G.T.ef x ∈ cell (piSide (S := G.T) m n) c) → crd G.T 0 c ∈ G.X)
    -- the cells of the second torus meeting `X(ω')` are images
    (himg : ∀ c' ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m n),
      (∃ x' ∈ ω'.X, G.T'.ef x' ∈ cell (piSide (S := G.T') m n) c') →
        ∃ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n), crd G.T 0 c ∈ G.X ∧ G.cellMap c = c')
    -- the image of a lattice cell with its fine site in `X` is a lattice cell
    (hlat : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n), crd G.T 0 c ∈ G.X →
      G.cellMap c ∈ Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') m n))
    -- the cells outside `Y_c` correspond, and so do the parameters
    (hY : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n), crd G.T 0 c ∈ G.X →
      (cell (piSide (S := G.T') m n) (G.cellMap c) ⊆ Yc' ↔ cell (piSide (S := G.T) m n) c ⊆ Yc))
    (hs : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n), crd G.T 0 c ∈ G.X → s' (G.cellMap c) = s c) :
    walkParam m n Yc' s' ω' = walkParam m n Yc s ω := by
  have hXω := G.walkImage_X h hX hsm
  have hps : piSide (S := G.T') m n = piSide (S := G.T) m n := by
    rw [piSide_eq_a0, piSide_eq_a0, a0_eq_real]
    have hL : G.T'.L = G.T.L := G.hL
    rw [hL]
  set P := {c | c ∈ paramCubes (S := G.T) m n Yc ∧ ∃ x ∈ ω.X, G.T.ef x ∈ cell (piSide (S := G.T) m n) c} with hP
  set P' := {c' | c' ∈ paramCubes (S := G.T') m n Yc' ∧ ∃ x' ∈ ω'.X, G.T'.ef x' ∈ cell (piSide (S := G.T') m n) c'}
    with hP'
  -- the cells meeting the image walk are the images of those meeting the walk
  have hmeet : ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) m n), crd G.T 0 c ∈ G.X →
      ((∃ x' ∈ ω'.X, G.T'.ef x' ∈ cell (piSide (S := G.T') m n) (G.cellMap c)) ↔
        ∃ x ∈ ω.X, G.T.ef x ∈ cell (piSide (S := G.T) m n) c) := fun c hc hcX => by
    constructor
    · rintro ⟨x', hx', hxc⟩
      rw [hXω] at hx'
      obtain ⟨x, hx, rfl⟩ := hx'
      exact ⟨x, hx, (G.mem_cell_map hc hcX (hX hx) _).1 (by rw [← hps]; exact hxc)⟩
    · rintro ⟨x, hx, hxc⟩
      refine ⟨G.τ.map x, by rw [hXω]; exact ⟨x, hx, rfl⟩, by rw [hps]; exact (G.mem_cell_map hc hcX (hX hx) _).2 hxc⟩
  have himage : P' = G.cellMap '' P := by
    ext c'
    constructor
    · rintro ⟨⟨hc'L, hc'Y⟩, hmeet'⟩
      obtain ⟨c, hcL, hcX, rfl⟩ := himg c' hc'L hmeet'
      refine ⟨c, ⟨⟨hcL, fun hsub => hc'Y ((hY c hcL hcX).2 hsub)⟩, (hmeet c hcL hcX).1 hmeet'⟩, rfl⟩
    · rintro ⟨c, ⟨⟨hcL, hcY⟩, hm⟩, rfl⟩
      have hcX := hcen c hcL hm
      exact ⟨⟨hlat c hcL hcX, fun hsub => hcY ((hY c hcL hcX).1 hsub)⟩, (hmeet c hcL hcX).2 hm⟩
  have hinj : Set.InjOn G.cellMap P := fun c₁ h₁ c₂ h₂ he =>
    G.cellMap_injOnL h₁.1.1 h₂.1.1 (hcen c₁ h₁.1.1 h₁.2) (hcen c₂ h₂.1.1 h₂.2) he
  unfold walkParam
  rw [← hP', himage, finprod_mem_image hinj]
  refine finprod_mem_congr rfl fun c hc => ?_
  exact hs c hc.1.1 (hcen c hc.1.1 hc.2)

end WGrid
end GridMaps
end CoreLean
