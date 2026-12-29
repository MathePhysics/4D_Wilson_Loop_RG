module

public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.LabelComponents
public import CoreLean.WilsonLoop.Core.ROperationOrder

/-!
# The components and the bonds of the new label of the operation `𝐑`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) forms
from a label of the order `n` and a set `𝒳` of treated components with the subset `𝒳₁` of the first
class the *new label* (the text after `lem:r-integrals`; `Label.rLabel`): the components of the
first class join the region of small fields, those of the second class become relic regions of the
scale `n`, and every other component stays.  This file says what that means for the product
structure `def:density`(iv) of a term: which components the new region of large fields has, and on
which bonds the new field `V_n` is distributed by the Haar measure.

For a component `X` with the box `Λ_X` the bonds which meet `X` are of three kinds: those with an
end in `Λ_X`, the old Haar distributed bonds, and the others, the *slab* of `X`.  On the slab the
old field `V_n` is a function of the old fields of the component (averages of fields of lower
scales); in the new label of a component of the first class it is a Haar distributed field.

## Main definitions

* `CoreLean.WilsonLoop.Label.offBoxBonds`: the bonds which meet a component
  (`Label.regionBonds`) and have no end in its box `Λ_X`.
* `CoreLean.WilsonLoop.Label.slabBonds`: those of them which are not Haar distributed in the old
  label.
* `CoreLean.WilsonLoop.Label.nearHaarBonds`: those which are.
* `CoreLean.WilsonLoop.Label.RChoice.fieldBonds`: the bonds on which the field `V_n` is a new field
  of a treated component: all its bonds off the slab; for an untreated component none.

## Main statements

* `CoreLean.WilsonLoop.Label.largeComponents_rLabel`: the components of the new region of large
  fields are the old ones which are not of the first class.
* `CoreLean.WilsonLoop.Label.mem_haarBonds_rLabel`: the Haar distributed bonds of the new label are
  the old ones and the bonds which meet a treated component, without those which meet a component of
  the second class.
* `CoreLean.WilsonLoop.Label.IsSmallOld.disjoint_treatedBoxBonds_haarBonds`: no bond with an end in
  the box of a small and old component is Haar distributed in the old label.
* `CoreLean.WilsonLoop.Label.IsSmallOld.regionBonds_eq`,
  `CoreLean.WilsonLoop.Label.RChoice.fieldBonds_eq`: the bonds of a small and old component are
  those of the box, of the slab and the old Haar distributed ones near it, and the bonds with a new
  field are the first and the last of these.

## References

* Core, `def:density`(iv), `def:label`, `def:r-operation`, the text after `lem:r-integrals`,
  `thm:r-operation`(v), `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

/-! ### The components of a union of cubes without some of its components -/

namespace Cubes

variable {m : ℕ} {X : Finset (Fin 4 → ZMod m)} {F : Finset (Finset (Fin 4 → ZMod m))}

/-- **The components of `X` without the components `F` are the components of `X` not in `F`**
(`SimpleGraph.parts_componentsIn_sdiff_sup` in the graph of the walls);
`touchComponents_sdiff_biUnion` for the touch components. -/
theorem components_sdiff_biUnion (hF : F ⊆ components X) :
    components (X \ F.biUnion id) = components X \ F := by
  rw [components_eq_parts_componentsIn] at hF ⊢
  rw [← sup_eq_biUnion, components_eq_parts_componentsIn]
  exact SimpleGraph.parts_componentsIn_sdiff_sup hF

/-- **Removing components keeps the others**: a cube which lies in none of the components `F` of `X`
has the same component in `X` and in `X` without the components `F`. -/
theorem component_sdiff_biUnion (hF : F ⊆ components X) {c : Fin 4 → ZMod m}
    (hc : c ∈ X \ F.biUnion id) : component (X \ F.biUnion id) c = component X c := by
  obtain ⟨hcX, hcF⟩ := mem_sdiff.1 hc
  have h : component X c ∈ components X \ F := mem_sdiff.2 ⟨mem_components.2 ⟨c, hcX, rfl⟩,
    fun h ↦ hcF (mem_biUnion.2 ⟨_, h, self_mem_component hcX⟩)⟩
  exact (component_eq_iff (components_sdiff_biUnion hF ▸ h)).2 (self_mem_component hcX)

/-- **The touch components of `X` without the touch components `F` are the touch components of `X`
not in `F`** (`SimpleGraph.parts_componentsIn_sdiff_sup` in the graph of the touching cubes). -/
theorem touchComponents_sdiff_biUnion (hF : F ⊆ touchComponents X) :
    touchComponents (X \ F.biUnion id) = touchComponents X \ F := by
  unfold touchComponents at hF ⊢
  rw [← sup_eq_biUnion]
  exact SimpleGraph.parts_componentsIn_sdiff_sup hF

/-- **Removing touch components keeps the others**: a cube which lies in none of the touch
components `F` of `X` has the same touch component in `X` and in `X` without the components `F`. -/
theorem touchComponent_sdiff_biUnion [NeZero m] (hF : F ⊆ touchComponents X) {c : Fin 4 → ZMod m}
    (hc : c ∈ X \ F.biUnion id) : touchComponent (X \ F.biUnion id) c = touchComponent X c := by
  obtain ⟨hcX, hcF⟩ := mem_sdiff.1 hc
  have hX : touchComponent X c ∈ touchComponents X := mem_touchComponents.2 ⟨c, hcX, rfl⟩
  have hcc : c ∈ touchComponent X c := (touchComponent_eq_iff hX).1 rfl
  have h : touchComponent X c ∈ touchComponents X \ F :=
    mem_sdiff.2 ⟨hX, fun h ↦ hcF (mem_biUnion.2 ⟨_, h, hcc⟩)⟩
  exact (touchComponent_eq_iff (touchComponents_sdiff_biUnion hF ▸ h)).2 hcc

end Cubes

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The components of the new label -/

section Components

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- The components of the first class are components of `Z_n`. -/
theorem RChoice.first_subset_largeComponents : ρ.first ⊆ ℓ.largeComponents :=
  ρ.first_subset.trans ρ.treated_subset

/-- **The components of the region of large fields of the new label** (Core, the new label after
`lem:r-integrals`) are the old components which are not of the first class: the untreated ones and
those of the second class. -/
theorem largeComponents_rLabel :
    (ℓ.rLabel ρ hLR).largeComponents = ℓ.largeComponents \ ρ.first := by
  have h : (ℓ.rLabel ρ hLR).largeCubes n (ℓ.rLabel ρ hLR).ord_le =
      ℓ.largeCubes n ℓ.ord_le \ ρ.first.biUnion id := by
    ext c
    rw [mem_largeCubes, rLabel_Z_self, mem_sdiff, mem_largeCubes, subset_sdiff,
      RChoice.firstRegion]
    refine and_congr_right fun _ ↦ ⟨fun h hc ↦ ?_, fun h ↦ ?_⟩
    · exact disjoint_left.1 h (centre_mem_sites c)
        (mem_unionSites.2 (by rwa [cubeOf_centre]))
    · exact disjoint_left.2 fun x hx hx' ↦ h (mem_sites.1 hx ▸ mem_unionSites.1 hx')
  rw [largeComponents, h]
  exact touchComponents_sdiff_biUnion ρ.first_subset_largeComponents

variable {ρ hLR}

theorem mem_largeComponents_rLabel {X : Finset (C.pi n ℓ.ord_le).Idx} :
    X ∈ (ℓ.rLabel ρ hLR).largeComponents ↔ X ∈ ℓ.largeComponents ∧ X ∉ ρ.first := by
  rw [largeComponents_rLabel]
  exact mem_sdiff

end Components

/-! ### The bonds of a component -/

section Bonds

variable (ℓ) in
/-- **The bonds of a component off its box** (Core, `def:box-weight`(iv), `lem:stage-coordinates`):
the bonds of `T^{(n)}` which meet `X` and have no end in its box `Λ_X`. -/
def offBoxBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.regionBonds X \ ℓ.treatedBoxBonds P X

variable (ℓ) in
/-- **The slab of a component** `X`: the bonds of the component (`Label.componentBonds`), which are
not Haar distributed in the label, off its box.  On them the field `V_n` of a term is a function of
the fields of `X` (`def:density`(iv)). -/
def slabBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.componentBonds X \ ℓ.treatedBoxBonds P X

variable (ℓ) in
/-- **The old Haar distributed bonds near a component** `X` (Core, `def:density`(iv)): the bonds off
its box on which the field `V_n` of a term is Haar distributed.  For a small and old component no
Haar distributed bond has an end in the box (`IsSmallOld.nearHaarBonds_eq`). -/
def nearHaarBonds (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  ℓ.offBoxBonds P X ∩ ℓ.haarBonds

variable {P : ROperationParams} {X Y : Finset (C.pi n ℓ.ord_le).Idx}
  {b : Fin 4 × Site (C.cellNum n)}

theorem mem_offBoxBonds :
    b ∈ ℓ.offBoxBonds P X ↔ b ∈ ℓ.regionBonds X ∧ b ∉ ℓ.treatedBoxBonds P X :=
  mem_sdiff

theorem mem_slabBonds : b ∈ ℓ.slabBonds P X ↔ b ∈ ℓ.offBoxBonds P X ∧ b ∉ ℓ.haarBonds := by
  rw [slabBonds, mem_sdiff, mem_componentBonds, mem_offBoxBonds, and_right_comm]

theorem mem_nearHaarBonds : b ∈ ℓ.nearHaarBonds P X ↔ b ∈ ℓ.offBoxBonds P X ∧ b ∈ ℓ.haarBonds :=
  mem_inter

theorem offBoxBonds_subset_regionBonds : ℓ.offBoxBonds P X ⊆ ℓ.regionBonds X :=
  sdiff_subset

theorem slabBonds_subset_offBoxBonds : ℓ.slabBonds P X ⊆ ℓ.offBoxBonds P X :=
  fun _ h ↦ (mem_slabBonds.1 h).1

theorem disjoint_slabBonds_haarBonds : Disjoint (ℓ.slabBonds P X) ℓ.haarBonds :=
  disjoint_left.2 fun _ h ↦ (mem_slabBonds.1 h).2

theorem disjoint_treatedBoxBonds_slabBonds : Disjoint (ℓ.treatedBoxBonds P X) (ℓ.slabBonds P X) :=
  disjoint_sdiff

/-- The bonds with an end in the box of a small and old component meet the component. -/
theorem IsSmallOld.treatedBoxBonds_subset_regionBonds
    (hX : ℓ.IsSmallOld P.toOperationParams X) : ℓ.treatedBoxBonds P X ⊆ ℓ.regionBonds X :=
  hX.treatedBoxBonds_subset_bondsWithin.trans (Scales.bondsWithin_subset_bondsMeeting _)

/-- **No bond with an end in the box `Λ_X` is Haar distributed in the old label** (Core,
`lem:reduced-regions`(ii)): the box is at a distance of at least `4 M a_n` from `Ω_n`. -/
theorem IsSmallOld.disjoint_treatedBoxBonds_haarBonds (hX : ℓ.IsSmallOld P.toOperationParams X) :
    Disjoint (ℓ.treatedBoxBonds P X) ℓ.haarBonds := by
  have hd := hX.distGE_treatedBox_Ω
  have hM : 0 < C.M := pow_pos C.L_pos C.eM
  have hsub : ℓ.treatedBox P.toOperationParams X ⊆ (ℓ.Ω n)ᶜ := fun x hx ↦ mem_compl.2 fun hΩ ↦
    disjoint_left.1 (hd.disjoint (by have := C.L_pos; positivity)) hx hΩ
  have h := Scales.bondsMeeting_subset_bondsWithin ℓ.ord_le hsub (by rwa [compl_compl]) (by
    calc C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ hM
      _ ≤ 4 * (C.M * C.L ^ n) := Nat.le_mul_of_pos_left _ (by norm_num))
  refine disjoint_left.2 fun b hb hb' ↦ ?_
  have hw := Scales.mem_bondsWithin.1 (h hb)
  rcases Scales.mem_bondsMeeting.1 (ℓ.haarBonds_subset_innerBonds hb') with h' | h'
  exacts [mem_compl.1 hw.1 h', mem_compl.1 hw.2 h']

/-- **The Haar distributed bonds near a small and old component** are those which meet it. -/
theorem IsSmallOld.nearHaarBonds_eq (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.nearHaarBonds P X = ℓ.regionBonds X ∩ ℓ.haarBonds := by
  ext b
  rw [mem_nearHaarBonds, mem_offBoxBonds, mem_inter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hb ↦
    disjoint_left.1 hX.disjoint_treatedBoxBonds_haarBonds hb h.2⟩, h.2⟩⟩

/-- **The bonds of a small and old component are those of its box, its slab and the old Haar
distributed bonds near it** (Core, `def:density`(iv), `def:box-weight`(iv)).  The three sets are
disjoint: `disjoint_treatedBoxBonds_slabBonds`, `IsSmallOld.disjoint_treatedBoxBonds_haarBonds`,
`disjoint_slabBonds_haarBonds`. -/
theorem IsSmallOld.regionBonds_eq (hX : ℓ.IsSmallOld P.toOperationParams X) :
    ℓ.regionBonds X =
      ℓ.treatedBoxBonds P X ∪ ℓ.slabBonds P X ∪ ℓ.regionBonds X ∩ ℓ.haarBonds := by
  refine subset_antisymm (fun b hb ↦ ?_) (union_subset (union_subset
    hX.treatedBoxBonds_subset_regionBonds
    (slabBonds_subset_offBoxBonds.trans offBoxBonds_subset_regionBonds)) inter_subset_left)
  by_cases hbox : b ∈ ℓ.treatedBoxBonds P X
  · exact mem_union_left _ (mem_union_left _ hbox)
  by_cases hbh : b ∈ ℓ.haarBonds
  · exact mem_union_right _ (mem_inter.2 ⟨hb, hbh⟩)
  · exact mem_union_left _ (mem_union_right _
      (mem_slabBonds.2 ⟨mem_offBoxBonds.2 ⟨hb, hbox⟩, hbh⟩))

/-- A bond meets at most one component of `Z_n`. -/
theorem eq_of_mem_regionBonds (hX : X ∈ ℓ.largeComponents) (hY : Y ∈ ℓ.largeComponents)
    (hbX : b ∈ ℓ.regionBonds X) (hbY : b ∈ ℓ.regionBonds Y) : X = Y :=
  eq_of_mem_bondsMeeting_largeComponents le_rfl hX hY hbX hbY

/-! ### The Haar distributed bonds of the new label -/

variable (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n)

/-- The bonds which meet the union `𝒵` of the treated components are those which meet one of
them. -/
theorem RChoice.mem_bondsMeeting_region :
    b ∈ C.bondsMeeting n ℓ.ord_le ρ.region ↔ ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X := by
  simp only [Scales.mem_bondsMeeting, ρ.mem_region, ← exists_or, ← and_or_left]

/-- **The bonds of the relic regions of the new label** (Core, the new label after
`lem:r-integrals`): those which meet a component of the second class, and those which meet an old
relic region of the scale `n` which is not in a treated component. -/
theorem mem_relicBonds_rLabel :
    b ∈ (ℓ.rLabel ρ hLR).relicBonds ↔ (∃ Y ∈ ρ.treated \ ρ.first, b ∈ ℓ.regionBonds Y) ∨
      ∃ r ∈ ℓ.relics, r.1 = n ∧ ¬r.2 ⊆ ρ.region ∧ b ∈ C.bondsMeeting n ℓ.ord_le r.2 := by
  rw [mem_relicBonds]
  constructor
  · rintro ⟨r, hr, hrn, hb⟩
    rcases (mem_rLabel_relics ρ hLR).1 hr with ⟨Y, hY, rfl⟩ | ⟨hr, hrρ⟩
    exacts [.inl ⟨Y, hY, hb⟩, .inr ⟨r, hr, hrn, hrρ, hb⟩]
  · rintro (⟨Y, hY, hb⟩ | ⟨r, hr, hrn, hrρ, hb⟩)
    exacts [⟨_, (mem_rLabel_relics ρ hLR).2 (.inl ⟨Y, hY, rfl⟩), rfl, hb⟩,
      ⟨r, (mem_rLabel_relics ρ hLR).2 (.inr ⟨hr, hrρ⟩), hrn, hb⟩]

/-- **The Haar distributed bonds of the new label** (Core, `def:density`(iv) for the new label after
`lem:r-integrals`): the old ones and the bonds which meet a treated component, without those which
meet a component of the second class, a relic region of the new label. -/
theorem mem_haarBonds_rLabel :
    b ∈ (ℓ.rLabel ρ hLR).haarBonds ↔
      (b ∈ ℓ.haarBonds ∨ ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X) ∧
        ∀ Y ∈ ρ.treated \ ρ.first, b ∉ ℓ.regionBonds Y := by
  -- an old relic region met by a bond which meets a treated component lies in a treated component
  have hkey {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) (hbX : b ∈ ℓ.regionBonds X)
      {r : ℕ × Finset (Site C.size)} (hr : r ∈ ℓ.relics)
      (hbr : b ∈ C.bondsMeeting n ℓ.ord_le r.2) : r.2 ⊆ ρ.region := by
    refine (ρ.relic_subset_or_disjoint hr).resolve_right fun hd ↦ ?_
    exact not_disjoint_unionSites_of_mem_bondsMeeting le_rfl (ρ.treated_subset hX)
      (fun x hx ↦ ℓ.Z_mono (ℓ.relic_scale r hr).2
        (mem_compl.2 fun h ↦ disjoint_left.1 (ℓ.relic_disjoint_Λ r hr) hx h)) hbX hbr
      (hd.symm.mono_left (ρ.unionSites_subset_region hX))
  rw [mem_haarBonds, mem_haarBonds, rLabel_innerBonds, mem_union, ρ.mem_bondsMeeting_region,
    mem_relicBonds_rLabel, mem_relicBonds]
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨?_, fun Y hY hb ↦ hn (.inl ⟨Y, hY, hb⟩)⟩
    by_cases hX : ∃ X ∈ ρ.treated, b ∈ ℓ.regionBonds X
    · exact .inr hX
    · refine .inl ⟨h.resolve_right hX, fun ⟨r, hr, hrn, hb⟩ ↦ hn (.inr ⟨r, hr, hrn, ?_, hb⟩)⟩
      exact fun hrρ ↦ hX (ρ.mem_bondsMeeting_region.1 (Scales.bondsMeeting_mono hrρ hb))
  · rintro ⟨h, hn⟩
    refine ⟨h.imp_left And.left, ?_⟩
    rintro (⟨Y, hY, hb⟩ | ⟨r, hr, hrn, hrρ, hb⟩)
    · exact hn Y hY hb
    · rcases h with h | ⟨X, hX, hbX⟩
      · exact h.2 ⟨r, hr, hrn, hb⟩
      · exact hrρ (hkey hX hbX hr hb)

variable {ρ hLR}

/-- **The bonds which meet a component of the first class are Haar distributed in the new label.**
-/
theorem regionBonds_subset_haarBonds_rLabel (hX : X ∈ ρ.first) :
    ℓ.regionBonds X ⊆ (ℓ.rLabel ρ hLR).haarBonds := fun b hb ↦ by
  refine (mem_haarBonds_rLabel ρ hLR).2 ⟨.inr ⟨X, ρ.first_subset hX, hb⟩, fun Y hY hbY ↦ ?_⟩
  obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
  exact hYf (eq_of_mem_regionBonds (ρ.first_subset_largeComponents hX) (ρ.treated_subset hYt)
    hb hbY ▸ hX)

/-- **A bond which meets a component of the second class is not Haar distributed in the new
label**. -/
theorem notMem_haarBonds_rLabel (hY : Y ∈ ρ.treated \ ρ.first) (hb : b ∈ ℓ.regionBonds Y) :
    b ∉ (ℓ.rLabel ρ hLR).haarBonds :=
  fun h ↦ ((mem_haarBonds_rLabel ρ hLR).1 h).2 Y hY hb

/-- A Haar distributed bond of the old label which is not one of the new label meets a component of
the second class. -/
theorem exists_mem_regionBonds_of_notMem_haarBonds_rLabel (hb : b ∈ ℓ.haarBonds)
    (hb' : b ∉ (ℓ.rLabel ρ hLR).haarBonds) : ∃ Y ∈ ρ.treated \ ρ.first, b ∈ ℓ.regionBonds Y := by
  by_contra! h
  exact hb' ((mem_haarBonds_rLabel ρ hLR).2 ⟨.inl hb, h⟩)

/-! ### The bonds with a new field of a component -/

variable (P ρ) in
/-- **The bonds on which `V_n` becomes a field of a treated component** `Y` (Core,
`thm:r-operation`(v): "the measure of `Y` in the new term [is] a measure on the field `V_n` on the
bonds with an end in `Y` and on the pending variables"): for a treated `Y` the bonds which meet `Y`
off its slab, that is the bonds with an end in the box and the old Haar distributed bonds near `Y`
(`RChoice.fieldBonds_eq`); for an untreated `Y` there are none.

The Core has `V_n` Haar distributed on all bonds of `Y` with no end in the box, the slab included,
and the old fields of `Y` integrated out.  Here the old fields of `Y` are kept, and on the slab
`V_n` is a function of them, so the slab is left out.  The two agree through the changes of
variables of the stages, `lem:stage-coordinates`(iii) (`Core/StageChangeOfVariables.lean`, for one
stage); this is not proved here.

The set is used for the components of the second class.  It is nonempty also for a component of the
first class with a nonempty box, but this one is not a component of the new label
(`largeComponents_rLabel`). -/
def RChoice.fieldBonds (Y : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Fin 4 × Site (C.cellNum n)) :=
  if Y ∈ ρ.treated then ℓ.regionBonds Y \ ℓ.slabBonds P Y else ∅

theorem RChoice.mem_fieldBonds :
    b ∈ ρ.fieldBonds P Y ↔ Y ∈ ρ.treated ∧ b ∈ ℓ.regionBonds Y ∧ b ∉ ℓ.slabBonds P Y := by
  rw [fieldBonds]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- **The bonds with a new field of a treated component are those of its box and the old Haar
distributed bonds near it.** -/
theorem RChoice.fieldBonds_eq (hYt : Y ∈ ρ.treated) (hY : ℓ.IsSmallOld P.toOperationParams Y) :
    ρ.fieldBonds P Y = ℓ.treatedBoxBonds P Y ∪ ℓ.regionBonds Y ∩ ℓ.haarBonds := by
  ext b
  rw [mem_fieldBonds, mem_union, mem_inter]
  constructor
  · rintro ⟨-, hb, hs⟩
    by_cases hbox : b ∈ ℓ.treatedBoxBonds P Y
    · exact .inl hbox
    · exact .inr ⟨hb, by_contra fun hbh ↦ hs (mem_slabBonds.2 ⟨mem_offBoxBonds.2 ⟨hb, hbox⟩, hbh⟩)⟩
  · rintro (hbox | ⟨hb, hbh⟩)
    · exact ⟨hYt, hY.treatedBoxBonds_subset_regionBonds hbox,
        disjoint_left.1 disjoint_treatedBoxBonds_slabBonds hbox⟩
    · exact ⟨hYt, hb, fun hs ↦ disjoint_left.1 disjoint_slabBonds_haarBonds hs hbh⟩

/-- The bonds with a new field of `Y` meet `Y`. -/
theorem RChoice.fieldBonds_subset_regionBonds : ρ.fieldBonds P Y ⊆ ℓ.regionBonds Y :=
  fun _ h ↦ (mem_fieldBonds.1 h).2.1

/-- **A Haar distributed bond of the old label which meets a component of the new label and is not
Haar distributed there carries a new field of the component.** -/
theorem RChoice.mem_fieldBonds_of_mem_haarBonds (hY : Y ∈ ℓ.largeComponents)
    (hbY : b ∈ ℓ.regionBonds Y) (hb : b ∈ ℓ.haarBonds)
    (hb' : b ∉ (ℓ.rLabel ρ hLR).haarBonds) : b ∈ ρ.fieldBonds P Y := by
  obtain ⟨Y', hY', hbY'⟩ := exists_mem_regionBonds_of_notMem_haarBonds_rLabel hb hb'
  have hYt := (mem_sdiff.1 hY').1
  obtain rfl := eq_of_mem_regionBonds hY (ρ.treated_subset hYt) hbY hbY'
  exact mem_fieldBonds.2 ⟨hYt, hbY, fun h ↦ (mem_slabBonds.1 h).2 hb⟩

end Bonds

end Label

end WilsonLoop

end CoreLean
