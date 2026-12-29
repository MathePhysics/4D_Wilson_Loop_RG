module

public import CoreLean.WilsonLoop.Core.BoxPoincare
public import CoreLean.WilsonLoop.Core.FreeData

/-!
# The Poincaré inequality for the entry bonds of a free-data region

## Main statement

`Scales.entry_poincare_of_pointsIn_eq_box` applies `entry_poincare_box` at scale `n`.
The box consists of the coarse sites whose cell centres lie in the fine set `Λ`.

## Implementation notes

The support and gauge conditions use `Scales.bondsMeeting` and `Scales.entryBonds`.
Keeping this specialisation separate lets the proof of `prop:free-data` import
the general inequality independently of these definitions.

## References

Core, `lem:box-gauges`(iii), `prop:free-data`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Scales

/-- **The entry gauge of a free-data region** (Core, `lem:box-gauges`(iii), `prop:free-data`).
For the box hypothesis at `ℓ = 100 M`, see
`CubeSystem.IsFreeDataRegion.exists_pointsIn_eq_box_le`. -/
theorem entry_poincare_of_pointsIn_eq_box (S : Scales) {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
    {B : Fin 4 × Site (S.cellNum n) → E} {x₀ : Site (S.cellNum n)} {ℓv : Fin 4 → ℕ} {ℓ : ℕ}
    (hbox : (S.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    (hm₀ : ℓv 0 < S.cellNum n) (hm₁ : ℓv 1 < S.cellNum n)
    (h₀ : ℓv 0 ≤ ℓ) (h₁ : ℓv 1 ≤ ℓ) (h₂ : 2 ≤ ℓ)
    (hsupp : ∀ b, B b ≠ 0 → b ∈ S.bondsMeeting n hn Λ)
    (hentry : ∀ b ∈ S.entryBonds n hn Λ, B b = 0) :
    ∑ b, ‖B b‖ ^ 2 ≤ 4 * (ℓ : ℝ) ^ 4 * curvatureEnergy B := by
  refine entry_poincare_box (x₀ := x₀) hm₀ hm₁ h₀ h₁ h₂ ?_ fun x hx ↦ hentry _ ?_
  · rw [← hbox]
    exact fun b hb ↦ (mem_bondsMeeting.mp (hsupp b hb)).imp
      CubeGrid.mem_pointsIn.mpr CubeGrid.mem_pointsIn.mpr
  · have hx' : x - unit _ 0 + unit _ 0 ∈ Cubes.box x₀ ℓv := by rwa [sub_add_cancel]
    rw [← hbox] at hx'
    exact mem_entryBonds.mpr ⟨rfl, CubeGrid.mem_pointsIn.mp hx'⟩

end CoreLean.WilsonLoop.Scales
