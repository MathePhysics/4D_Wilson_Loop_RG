module

public import CoreLean.WilsonLoop.Core.SmallOldComponents
public import CoreLean.WilsonLoop.Core.History

/-!
# An operation which treats no component

An operation of the order `n` treats small and old components of `Z_n`
(`Label.RChoice.TreatsSmallOld`), and a component can be small and old only at an active order
(Core, `def:treated-components`, the last sentence: "If `h < 1` or there is no such `N₀`, no
component is small and old"; `OperationParams.IsActive`).  At the other orders an operation
treats no component.  An operation which treats no component has an empty region `𝒵`, and its new
label is the old one, whatever components it may treat (`Label.RChoice.treatable`).

## Main statements

* `Label.AreSmallOld.eq_empty_of_not_isActive`: at an order which is not active, a set of small and
  old components is empty.
* `Label.RChoice.treated_eq_empty`, `Label.RChoice.first_eq_empty_of_treated_eq_empty`: a choice
  which may treat no component treats none, and has no component of the first class.
* `Label.RChoice.region_eq_empty_of_treated_eq_empty`,
  `Label.RChoice.firstRegion_eq_empty_of_treated_eq_empty`,
  `Label.RChoice.shrunkRegion_eq_empty_of_treated_eq_empty`: the regions `𝒵`, `⋃_{X ∈ 𝒳₁} X` and
  `𝒵^{∼-2}` of an operation which treats no component are empty.
* `Label.rLabel_congr`: the new label reads the treated components and those of the first class.
* `Label.rLabel_eq_self_of_treated_eq_empty`: an operation which treats no component keeps the
  label.

## References

* Core, `def:treated-components`, `def:r-operation`, the new label after `lem:r-integrals`,
  `def:history`(iii).
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **At an order which is not active no component is small and old** (Core,
`def:treated-components`, the last sentence): a small and old component makes the order active
(`Label.IsSmallOld.isActive`). -/
theorem AreSmallOld.eq_empty_of_not_isActive {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h : ℓ.AreSmallOld P 𝒳) (hn : ¬ P.IsActive C n) :
    𝒳 = ∅ :=
  eq_empty_of_forall_notMem fun X hX ↦ hn (h X hX).isActive

namespace RChoice

variable {ρ : ℓ.RChoice}

/-! The empty choice: `treatable = ∅ → treated = ∅ → first = ∅`, and the regions vanish. -/

/-- A choice which may treat no component treats none. -/
theorem treated_eq_empty (hρ : ρ.treatable = ∅) : ρ.treated = ∅ :=
  subset_empty.1 (hρ ▸ ρ.subset_treatable)

/-- An operation which treats no component has no component of the first class. -/
theorem first_eq_empty_of_treated_eq_empty (h : ρ.treated = ∅) : ρ.first = ∅ :=
  subset_empty.1 (h ▸ ρ.first_subset)

/-- A choice which may treat no component has no component of the first class. -/
theorem first_eq_empty (hρ : ρ.treatable = ∅) : ρ.first = ∅ :=
  first_eq_empty_of_treated_eq_empty (treated_eq_empty hρ)

/-- An operation which treats no component has `𝒵 = ∅`. -/
theorem region_eq_empty_of_treated_eq_empty (h : ρ.treated = ∅) : ρ.region = ∅ := by
  simp [region, treatedRegion, h, CubeGrid.unionSites_empty]

/-- An operation which treats no component has no region of the first class. -/
theorem firstRegion_eq_empty_of_treated_eq_empty (h : ρ.treated = ∅) : ρ.firstRegion = ∅ :=
  subset_empty.1 (region_eq_empty_of_treated_eq_empty h ▸ ρ.firstRegion_subset_region)

/-- An operation which treats no component has `𝒵^{∼-2} = ∅`. -/
theorem shrunkRegion_eq_empty_of_treated_eq_empty (h : ρ.treated = ∅) : ρ.shrunkRegion = ∅ :=
  subset_empty.1 (region_eq_empty_of_treated_eq_empty h ▸ ρ.shrunkRegion_subset_region)

end RChoice

/-- **The new label depends on the choice through its treated components and those of the first
class only** (Core, the new label after `lem:r-integrals`): the domains, the sets `Λ` and `S` and
the relics of `ℓ.rLabel ρ` read `ρ.treated`, `ρ.first` and the regions they cover. -/
theorem rLabel_congr {ρ ρ' : ℓ.RChoice} (ht : ρ.treated = ρ'.treated) (hf : ρ.first = ρ'.first)
    (hLR : 27 < C.L * C.R n) : ℓ.rLabel ρ hLR = ℓ.rLabel ρ' hLR := by
  have hr : ρ.region = ρ'.region := by simp [RChoice.region, ht]
  have hfr : ρ.firstRegion = ρ'.firstRegion := by simp [RChoice.firstRegion, hf]
  apply Label.ext <;> simp [rLabel, hr, hfr, ht, hf]

/-- **An operation which treats no component keeps the label** (Core, the new label after
`lem:r-integrals`, with `𝒳 = ∅`), whatever components it may treat: its new label is that of the
empty choice (`rLabel_congr`), which is `ℓ` (`rLabel_empty`). -/
theorem rLabel_eq_self_of_treated_eq_empty {ρ : ℓ.RChoice} (h : ρ.treated = ∅)
    (hLR : 27 < C.L * C.R n) : ℓ.rLabel ρ hLR = ℓ :=
  (rLabel_congr (ρ' := RChoice.empty ℓ) h (RChoice.first_eq_empty_of_treated_eq_empty h) hLR).trans
    (rLabel_empty ℓ hLR)

end Label

end WilsonLoop

end CoreLean
