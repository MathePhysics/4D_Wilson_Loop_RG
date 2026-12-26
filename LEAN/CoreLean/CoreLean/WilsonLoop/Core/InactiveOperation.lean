module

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
* `Label.RChoice.region_eq_empty`, `Label.RChoice.firstRegion_eq_empty`,
  `Label.RChoice.shrunkRegion_eq_empty`: the regions `𝒵`, `⋃_{X ∈ 𝒳₁} X` and `𝒵^{∼-2}` of an
  operation which treats no component are empty.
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

/-- An operation which treats no component has `𝒵 = ∅`. -/
theorem region_eq_empty (h : ρ.treated = ∅) : ρ.region = ∅ := by
  simp [region, treatedRegion, h, CubeGrid.unionSites_empty]

/-- An operation which treats no component has no components of the first class. -/
theorem firstRegion_eq_empty (h : ρ.treated = ∅) : ρ.firstRegion = ∅ :=
  subset_empty.1 (region_eq_empty h ▸ ρ.firstRegion_subset_region)

/-- An operation which treats no component has `𝒵^{∼-2} = ∅`. -/
theorem shrunkRegion_eq_empty (h : ρ.treated = ∅) : ρ.shrunkRegion = ∅ :=
  subset_empty.1 (region_eq_empty h ▸ ρ.shrunkRegion_subset_region)

end RChoice

/-- **An operation which treats no component keeps the label** (Core, the new label after
`lem:r-integrals`, with `𝒳 = ∅`), whatever components it may treat. -/
theorem rLabel_eq_self_of_treated_eq_empty {ρ : ℓ.RChoice} (h : ρ.treated = ∅)
    (hLR : 27 < C.L * C.R n) : ℓ.rLabel ρ hLR = ℓ := by
  have hZ := RChoice.region_eq_empty h
  have h₁ := RChoice.firstRegion_eq_empty h
  apply Label.ext
  · funext j
    by_cases hj : j ≤ n
    · rw [rLabel_Ω_of_le _ _ hj, hZ, union_empty]
    · exact ite_eq_right hj
  · funext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [rLabel_Λ_of_lt _ _ hj, hZ, union_empty]
    · rw [rLabel_Λ_self, h₁, union_empty]
    · rw [(ℓ.rLabel ρ hLR).Λ_of_lt j hj, ℓ.Λ_of_lt j hj]
  · funext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [rLabel_S_of_lt _ _ hj, hZ, sdiff_empty]
    · rw [rLabel_S_self, h₁, sdiff_empty]
    · rw [(ℓ.rLabel ρ hLR).S_of_lt j hj, ℓ.S_of_lt j hj]
  · rw [rLabel_relics, h, hZ]
    simp only [empty_sdiff, image_empty, empty_union, subset_empty]
    exact filter_true_of_mem fun r hr ↦ (ℓ.relic_box r hr).nonempty.ne_empty

end Label

end WilsonLoop

end CoreLean
