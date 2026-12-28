module

public import CoreLean.RetainedPairSpaceLayers

@[expose] public section

/-! # The support of a pair in several layers

In the supported setting of Definition 10.2 (`def:layer-pair`) the enlargements and contractions of a union `Y` of cubes
are formed on the grid, and the fields, pairs and supports are then intersected with the support `W` of the step.
`LayerSupport S Y Ys` says of the set `Ys` which replaces `Y ∩ W` that it lies in `Y` and contains the points of `Y`
within `Ma₁` of `Ω₁`. The set `Ys = Y` has this property (`layerSupport_self`).
-/

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages Set

/-- **The support of a pair in several layers**: a part of `Y` which contains the points of `Y` within `Ma₁` of `Ω₁`. -/
def LayerSupport (S : SeqDom) (Y Ys : Set (Tor (ellT S.L S.mT))) : Prop :=
  Ys ⊆ Y ∧ ∀ x ∈ Y, ∀ v ∈ S.Ω 1, dist x v ≤ gridSide S (S.L ^ S.mM) 1 → x ∈ Ys

theorem layerSupport_self (S : SeqDom) (Y : Set (Tor (ellT S.L S.mT))) : LayerSupport S Y Y :=
  ⟨Subset.rfl, fun _ hx _ _ _ => hx⟩

/-- The points of `Y` in `Ω₁` lie in the support. -/
theorem LayerSupport.mem_of_omega {S : SeqDom} {Y Ys : Set (Tor (ellT S.L S.mT))} (h : LayerSupport S Y Ys)
    {j : ℕ} (hj : 1 ≤ j) {x : Tor (ellT S.L S.mT)} (hx : x ∈ Y) (hΩ : x ∈ S.Ω j) : x ∈ Ys :=
  h.2 x hx x (S.Ω_anti hj hΩ) (by rw [dist_self]; exact (gridSide_pos S S.mM 1).le)

end CoreLean.RetainedSmallField

end
