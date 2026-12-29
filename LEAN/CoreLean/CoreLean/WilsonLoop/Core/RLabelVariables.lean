module

public import CoreLean.WilsonLoop.Core.LabelComponentBonds
public import CoreLean.WilsonLoop.Core.RLabelComponents

/-!
# The variables of the field `V_n` of the new label of the operation `𝐑`

In the new label of the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:r-operation`, the text after `lem:r-integrals`) the field `V_n` is a variable on its Haar
distributed bonds and on the bonds with a new field of a component of the second class
(`Label.RChoice.fieldBonds`).  This file indexes these variables, and cuts the Haar distributed
bonds and the components of the old label along the first class `𝒳₁`: near a component of the first
class, and the rest.  It is the combinatorial part of the law of the old fields over the fields of
the new term (`Core/RIntegratedLaw.lean`).

## Main definitions

* `Label.RChoice.IsFieldBond`: the bonds on which the new field `V_n` is a variable, a Haar
  distributed bond of the new label or a bond with a new field of a component.
* `Label.RChoice.FieldIndex`: the index of these variables.
* `Label.RChoice.farHaarBonds`: the old Haar distributed bonds which meet no component of `𝒳₁`.
* `Label.RChoice.readBond`: the bonds which the integrals over the first class and the rest of the
  old field read.
* `Label.RChoice.treatedBoxBonds`: the bonds of the boxes of the treated components.

## Main statements

* `Label.RChoice.TreatsSmallOld.bijective_haarBonds`: the old Haar distributed bonds are those near
  a component of the first class, and the far ones.
* `Label.RChoice.bijective_largeComponents`: the old components are those of the first class and
  those of the new label.

## References

* Core, `def:density`(iv), `def:r-operation`, the text after `lem:r-integrals`,
  `thm:r-operation`(v).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label.RChoice

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} (ρ : ℓ.RChoice) (P : ROperationParams)
  (hL : 28 ≤ C.L)

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- **The old Haar distributed bonds which meet no component of the first class.** -/
def farHaarBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  {b ∈ ℓ.haarBonds | ∀ X ∈ ρ.first, b ∉ ℓ.regionBonds X}

/-- **The variables of the new field `V_n`** (Core, `def:density`(iv) for the new label,
`thm:r-operation`(v)): its Haar distributed bonds, and the bonds with a new field of a component. -/
abbrev FieldIndex : Type :=
  ℓ⁺.haarBonds ⊕ Σ Y : ℓ⁺.largeComponents, ρ.fieldBonds P Y

/-- The new field `V_n` is a variable on the bond `b`. -/
def IsFieldBond (b : Fin 4 × Site (C.cellNum n)) : Prop :=
  b ∈ ℓ⁺.haarBonds ∨
    ∃ Y : ℓ⁺.largeComponents, b ∈ ρ.fieldBonds P Y

variable {ρ P hL} {b : Fin 4 × Site (C.cellNum n)}

theorem mem_farHaarBonds :
    b ∈ ρ.farHaarBonds ↔ b ∈ ℓ.haarBonds ∧ ∀ X ∈ ρ.first, b ∉ ℓ.regionBonds X :=
  mem_filter

/-- The far Haar distributed bonds are those which do not meet the union of the components of the
first class. -/
theorem farHaarBonds_eq :
    ρ.farHaarBonds = ℓ.haarBonds \ C.bondsMeeting n ℓ.ord_le ρ.firstRegion := by
  ext b
  simp only [mem_farHaarBonds, mem_sdiff, Scales.mem_bondsMeeting, ρ.mem_firstRegion, regionBonds,
    not_or, not_exists, not_and, CubeGrid.mem_unionSites]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun X hX hx ↦ (h X hX).1 hx, fun X hX hx ↦
    (h X hX).2 hx⟩, fun h X hX ↦ ⟨h.1 X hX, h.2 X hX⟩⟩

/-- The new field `V_n` is a variable on the bonds which meet a component of the first class. -/
theorem isFieldBond_of_mem_first {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.first)
    (hb : b ∈ ℓ.regionBonds X) : ρ.IsFieldBond P hL b :=
  .inl (regionBonds_subset_haarBonds_rLabel hX hb)

/-- The new field `V_n` is a variable on the old Haar distributed bonds. -/
theorem isFieldBond_of_mem_haarBonds (hb : b ∈ ℓ.haarBonds) : ρ.IsFieldBond P hL b := by
  by_cases h : b ∈ ℓ⁺.haarBonds
  · exact .inl h
  · obtain ⟨Y, hY, hbY⟩ := exists_mem_regionBonds_of_notMem_haarBonds_rLabel hb h
    obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
    have hYl := ρ.treated_subset hYt
    exact .inr ⟨⟨Y, mem_largeComponents_rLabel.2 ⟨hYl, hYf⟩⟩,
      mem_fieldBonds_of_mem_haarBonds hYl hbY hb h⟩

open Classical in
/-- The variable which the new field `V_n` is on the bond `b`. -/
def fieldIndex (hb : ρ.IsFieldBond P hL b) : ρ.FieldIndex P hL :=
  if h : b ∈ ℓ⁺.haarBonds then .inl ⟨b, h⟩
  else .inr ⟨(hb.resolve_left h).choose, b, (hb.resolve_left h).choose_spec⟩

/-- The bond of a variable of the new field `V_n`. -/
def FieldIndex.bond : ρ.FieldIndex P hL → Fin 4 × Site (C.cellNum n) :=
  Sum.elim (fun b ↦ b) fun b ↦ b.2

@[simp]
theorem bond_fieldIndex (hb : ρ.IsFieldBond P hL b) : (fieldIndex hb).bond = b := by
  unfold fieldIndex
  split_ifs <;> rfl

/-! ### The bonds and the components of the old label -/

-- The unifier must not unfold the new label.
attribute [local irreducible] Label.rLabel

/-- A bond is given by a component `X` of the first class and a bond which meets `X`, or it is far
from the first class, in one way. -/
theorem injective_sumElim_farHaarBonds {B : ρ.first → Finset (Fin 4 × Site (C.cellNum n))}
    (hB : ∀ X, B X ⊆ ℓ.regionBonds X) :
    (Sum.elim (fun b : Σ X, B X ↦ b.2.1) fun b : ρ.farHaarBonds ↦ b.1).Injective := by
  rintro (⟨X, b, hb⟩ | ⟨b, hb⟩) (⟨X', b', hb'⟩ | ⟨b', hb'⟩) (rfl : b = b')
  · obtain rfl : X = X' := Subtype.ext <| eq_of_mem_regionBonds
      (ρ.first_subset_largeComponents X.2) (ρ.first_subset_largeComponents X'.2) (hB X hb)
      (hB X' hb')
    rfl
  · exact absurd (hB X hb) ((mem_farHaarBonds.1 hb').2 X X.2)
  · exact absurd (hB X' hb') ((mem_farHaarBonds.1 hb).2 X' X'.2)
  · rfl

variable (ρ P) in
/-- The bonds on which the integrals over the first class and the rest of the old field read `V_n`:
the bond of a pair of a component `X` of the first class and a bond of `X` off its box, or of a
far Haar distributed bond. -/
def readBond : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds → Fin 4 × Site (C.cellNum n) :=
  Sum.elim (fun b ↦ b.2) fun b ↦ b

/-- The bonds `readBond` are different. -/
theorem readBond_injective : (ρ.readBond P).Injective :=
  injective_sumElim_farHaarBonds fun _ ↦ offBoxBonds_subset_regionBonds

/-- The new field `V_n` is a variable on the bonds `readBond`. -/
theorem isFieldBond_readBond (k : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds) :
    ρ.IsFieldBond P hL (ρ.readBond P k) := by
  rcases k with ⟨X, b⟩ | b
  · exact isFieldBond_of_mem_first X.2 (offBoxBonds_subset_regionBonds b.2)
  · exact isFieldBond_of_mem_haarBonds (mem_farHaarBonds.1 b.2).1

/-- The bonds `readBond` have no end in the boxes of the treated components. -/
theorem TreatsSmallOld.readBond_notMem_treatedBoxBonds (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (k : (Σ X : ρ.first, ℓ.offBoxBonds P X) ⊕ ρ.farHaarBonds) {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ρ.treated) : ρ.readBond P k ∉ ℓ.treatedBoxBonds P Y := fun hb ↦ by
  rcases k with ⟨X, b⟩ | b
  · obtain rfl : Y = X := eq_of_mem_regionBonds (ρ.treated_subset hY)
      (ρ.first_subset_largeComponents X.2) ((hρ Y hY).treatedBoxBonds_subset_regionBonds hb)
      (offBoxBonds_subset_regionBonds b.2)
    exact (mem_offBoxBonds.1 b.2).2 hb
  · exact disjoint_left.1 (hρ Y hY).disjoint_treatedBoxBonds_haarBonds hb
      (mem_farHaarBonds.1 b.2).1

/-! ### The bonds of the boxes -/

variable (ρ P) in
/-- **The bonds of the boxes of the treated components**, on which the operation resamples the field
`V_n` (Core, `def:box-weight`(iv), `eq:r-term`). -/
def treatedBoxBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  ρ.treated.biUnion (ℓ.treatedBoxBonds P)

theorem mem_treatedBoxBonds :
    b ∈ ρ.treatedBoxBonds P ↔ ∃ X ∈ ρ.treated, b ∈ ℓ.treatedBoxBonds P X :=
  mem_biUnion

/-- The new field `V_n` is a variable on the bonds of the boxes. -/
theorem TreatsSmallOld.isFieldBond_of_mem_treatedBoxBonds
    (hρ : ρ.TreatsSmallOld P.toOperationParams) (hb : b ∈ ρ.treatedBoxBonds P) :
    ρ.IsFieldBond P hL b := by
  obtain ⟨X, hX, hbX⟩ := mem_treatedBoxBonds.1 hb
  have hbr := (hρ X hX).treatedBoxBonds_subset_regionBonds hbX
  by_cases hXf : X ∈ ρ.first
  · exact isFieldBond_of_mem_first hXf hbr
  · exact .inr ⟨⟨X, mem_largeComponents_rLabel.2 ⟨ρ.treated_subset hX, hXf⟩⟩,
      mem_fieldBonds.2 ⟨hX, hbr, fun h ↦ (mem_offBoxBonds.1 (mem_slabBonds.1 h).1).2 hbX⟩⟩

/-- The bonds of the boxes and the bonds `readBond` are different. -/
theorem TreatsSmallOld.injective_sumElim_treatedBoxBonds
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (Sum.elim ((↑) : ρ.treatedBoxBonds P → _) (ρ.readBond P)).Injective :=
  Subtype.val_injective.sumElim readBond_injective fun b k h ↦ by
    obtain ⟨X, hX, hbX⟩ := mem_treatedBoxBonds.1 b.2
    exact hρ.readBond_notMem_treatedBoxBonds k hX (h ▸ hbX)

/-- **The old Haar distributed bonds** are those near a component of the first class, and the far
ones. -/
theorem TreatsSmallOld.bijective_haarBonds (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    (Sum.elim
      (fun b : Σ X : ρ.first, ↥(ℓ.nearHaarBonds P X) ↦ ⟨b.2, (mem_inter.1 b.2.2).2⟩)
      fun b : ρ.farHaarBonds ↦ ⟨b, (mem_farHaarBonds.1 b.2).1⟩ :
      _ → ℓ.haarBonds).Bijective := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    convert injective_sumElim_farHaarBonds (ρ := ρ)
      (B := fun X ↦ ℓ.nearHaarBonds P X)
      fun _ ↦ inter_subset_left.trans offBoxBonds_subset_regionBonds using 1
    funext b
    rcases b with b | b <;> rfl
  · intro b
    by_cases hb : ∃ X ∈ ρ.first, b.1 ∈ ℓ.regionBonds X
    · obtain ⟨X, hX, hbX⟩ := hb
      exact ⟨.inl ⟨⟨X, hX⟩, b, mem_inter.2 ⟨mem_offBoxBonds.2 ⟨hbX, fun h ↦
        disjoint_left.1 (hρ X (ρ.first_subset hX)).disjoint_treatedBoxBonds_haarBonds h b.2⟩,
          b.2⟩⟩, rfl⟩
    · push Not at hb
      exact ⟨.inr ⟨b, mem_farHaarBonds.2 ⟨b.2, hb⟩⟩, rfl⟩

/-- **The components of the old label** are those of the first class and the components of the new
label. -/
theorem bijective_largeComponents :
    (Sum.elim (fun X : ρ.first ↦ ⟨X, ρ.first_subset_largeComponents X.2⟩)
      fun Y : ℓ⁺.largeComponents ↦ ⟨Y, (mem_largeComponents_rLabel.1 Y.2).1⟩ :
      _ → ℓ.largeComponents).Bijective := by
  constructor
  · rintro (⟨X, hX⟩ | ⟨Y, hY⟩) (⟨X', hX'⟩ | ⟨Y', hY'⟩) h <;>
      obtain rfl := congrArg Subtype.val h
    · rfl
    · exact absurd hX (mem_largeComponents_rLabel.1 hY').2
    · exact absurd hX' (mem_largeComponents_rLabel.1 hY).2
    · rfl
  · intro X
    by_cases hX : X.1 ∈ ρ.first
    · exact ⟨.inl ⟨X, hX⟩, rfl⟩
    · exact ⟨.inr ⟨X, mem_largeComponents_rLabel.2 ⟨X.2, hX⟩⟩, rfl⟩

end Label.RChoice

end WilsonLoop

end CoreLean
