module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.ChainMembers
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.PiecewiseFamily

/-!
# The fields of the boxes as one field

The chain of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:chain`) treats several small
and old components `X` at once, and has "in each box" `Λ_X` a field of this box
(`eq:chain-box-field`, `def:chain-pair`(i)).  This file puts these fields together to one field on
the bonds of `T^{(n)}`, for values in any type: in the uses they lie in `G` or in `GL_N(ℂ)`.

## Main definitions

* `CoreLean.WilsonLoop.Label.glueBoxes`: the field `W X` on the bonds with an end in `Λ_X`, for
  every component `X`, and a field `V` on the other bonds.

## References

* Core, `eq:chain-box-field`, `def:chain-pair`(i), `def:box-weight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {α : Type*}
  {W : Finset (C.pi n ℓ.ord_le).Idx → Fin 4 → Site (C.cellNum n) → α}
  {V : Fin 4 → Site (C.cellNum n) → α} {b : Fin 4 × Site (C.cellNum n)}

variable (ℓ P 𝒳 W V) in
/-- **Fields of the boxes as one field** (Core, `eq:chain-box-field`): `W X` on the bonds with an
end in the box of a component `X` of `𝒳`, and `V` on the other bonds.  For small and old components
a bond has an end in one of the boxes at most (`AreSmallOld.glueBoxes_of_mem`). -/
def glueBoxes : Fin 4 → Site (C.cellNum n) → α := fun μ y ↦
  Function.piecewiseFamily (fun X b ↦ X ∈ 𝒳 ∧ b ∈ ℓ.treatedBoxBonds P X)
    (fun X b ↦ W X b.1 b.2) (fun b ↦ V b.1 b.2) (μ, y)

/-- On the bonds of the box of a component `X` the field is `W X`. -/
theorem AreSmallOld.glueBoxes_of_mem (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hb : b ∈ ℓ.treatedBoxBonds P X) :
    ℓ.glueBoxes P 𝒳 W V b.1 b.2 = W X b.1 b.2 :=
  Function.piecewiseFamily_of_unique ⟨hX, hb⟩ fun Y hY ↦ by_contra fun hne ↦ disjoint_left.1
    ((h𝒳 Y hY.1).disjoint_treatedBoxBonds (h𝒳 X hX) hne) hY.2 hb

/-- Off the boxes the field is `V`. -/
theorem glueBoxes_of_notMem
    (hb : b ∉ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    ℓ.glueBoxes P 𝒳 W V b.1 b.2 = V b.1 b.2 :=
  Function.piecewiseFamily_of_forall_not fun _ ⟨hX, hbX⟩ ↦
    hb (Scales.bondsMeeting_mono (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) hbX)

/-- A bond with an end in the box region has an end in the box of a component. -/
theorem exists_mem_treatedBoxBonds
    (hb : b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    ∃ X ∈ 𝒳, b ∈ ℓ.treatedBoxBonds P X := by
  rwa [treatedBoxRegion, Scales.bondsMeeting_biUnion, mem_biUnion] at hb

end CoreLean.WilsonLoop.Label
