module

public import CoreLean.WilsonLoop.Core.BoxTreeValues
public import CoreLean.WilsonLoop.Core.BoxFormBound
public import CoreLean.WilsonLoop.Core.BoxOutwardLayer
public import CoreLean.WilsonLoop.Core.CubeBoxCard

/-!
# The number of sites of the boxes of the layers

If the box of the points of `T^{(i)}` in `Q_{i+1}` has at most `K` points on a side, it has at most `K⁴` points, and `Q_{i+1}` has at most `K⁴L^{4i}` sites (Core, the convention before
`lem:tree-loops`).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {S : Scales} {h n : ℕ} {Q : ℕ → Finset (Site S.size)}

/-- The box of the points of a layer has at most `K⁴` points. -/
theorem Scales.IsLayerBoxes.card_pointsAt_le (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ S.k)
    (hK : SidesLE K ((S.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site)) : #(S.pointsAt i hi (Q (i + 1))) ≤ K ^ 4 := by
  have hu := H.isUnion_outer hhi hin hi
  obtain ⟨x₀, ℓv, -, h1, h2⟩ := (hu.isBox_pointsIn (H.isBox (i + 1) (by omega) (by omega))).exists_eq_box_of_inShortBox
    (hu.inShortBox_pointsIn (H.inShortBox_of_le (by omega) (by omega))) (hu.pointsIn_nonempty (H.nonempty_of_le (by omega) (by omega)))
  have e1 : (S.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site = Cubes.box _ _ :=
    (congrArg (fun A => A.image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site) h2).trans (LatticeSymm.image_site_box _ x₀ ℓv)
  have hside := hK _ _ (fun μ => h1 _) e1
  rw [← card_image_of_injective _ (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site_injective, e1]
  exact (Cubes.card_box _ _).trans_le <| (prod_le_prod' fun μ _ => (min_le_left _ _).trans (hside μ)).trans (by simp)

/-- The set `Q_{i+1}` has at most `K⁴L^{4i}` sites. -/
theorem Scales.IsLayerBoxes.card_le (H : S.IsLayerBoxes h n Q) (R : SignedPerm (Fin 4)) {K i : ℕ} (hhi : h ≤ i) (hin : i ≤ n) (hi : i ≤ S.k)
    (hK : SidesLE K ((S.pointsAt i hi (Q (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (S.cellNum i)).site)) : #(Q (i + 1)) ≤ K ^ 4 * (S.L ^ i) ^ 4 := by
  have hu := H.isUnion_outer hhi hin hi
  have h1 : Q (i + 1) ⊆ (S.cells i hi).unionSites (S.pointsAt i hi (Q (i + 1))) := fun x hx =>
    CubeGrid.mem_unionSites.2 (Scales.mem_pointsAt.2 (hu x hx (CubeGrid.centre_mem_sites _)))
  refine (card_le_card h1).trans ?_
  refine ((S.cells i hi).card_unionSites _).trans_le ?_
  exact Nat.mul_le_mul_right _ (H.card_pointsAt_le R hhi hin hi hK)

end CoreLean.WilsonLoop
