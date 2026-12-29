module

public import CoreLean.WilsonLoop.Core.CubeLayers

/-!
# The number of points of a box

## Main statements

* `CoreLean.WilsonLoop.Cubes.box_eq_piFinset`: a box of `ℤ_m⁴` is the product of its intervals.
* `CoreLean.WilsonLoop.Cubes.card_box`, `CoreLean.WilsonLoop.Cubes.card_box_le`: it has
  `∏ min(ℓ_μ, m)` points, at most `∏ ℓ_μ`.

## References

* Core, `lem:axial-poincare`, `prop:box-denominator` ("The exponent").
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Cubes

variable {m : ℕ} [NeZero m]

theorem box_eq_piFinset (x₀ : Fin 4 → ZMod m) (ℓv : Fin 4 → ℕ) :
    box x₀ ℓv = Fintype.piFinset fun μ ↦ arc (x₀ μ) (ℓv μ) := by
  ext
  simp

/-- The number of points of a box of `ℤ_m⁴`. -/
theorem card_box (x₀ : Fin 4 → ZMod m) (ℓv : Fin 4 → ℕ) :
    #(box x₀ ℓv) = ∏ μ, min (ℓv μ) m := by
  simp only [box_eq_piFinset, Fintype.card_piFinset, card_arc]

/-- A box of `ℤ_m⁴` has at most `∏ ℓ_μ` points. -/
theorem card_box_le (x₀ : Fin 4 → ZMod m) (ℓv : Fin 4 → ℕ) : #(box x₀ ℓv) ≤ ∏ μ, ℓv μ :=
  (card_box x₀ ℓv).trans_le (prod_le_prod fun _ _ ↦ min_le_left _ _)

end CoreLean.WilsonLoop.Cubes
