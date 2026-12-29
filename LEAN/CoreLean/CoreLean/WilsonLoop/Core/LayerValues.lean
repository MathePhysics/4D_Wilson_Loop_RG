module

public import CoreLean.WilsonLoop.Core.Variational

/-!
# Values on the bonds of the lattices of all scales

Data of the scales `S` are functions on the bonds of every lattice `T^{(i)}`: gauge fields
(`Data G S`), configurations with values in `GL_N(ℂ)` (`ComplexData N S`).  This file has the
operation of piecing two such functions together along sets of bonds, for values in any type, with
its compatibility with a map of the values.  The operations on gauge data and on complex data are
its cases `G` and `GL_N(ℂ)`, and the embedding of the first into the second is such a map.

## Main definitions

* `CoreLean.WilsonLoop.LayerValues`: functions on the bonds of every lattice, with values in `α`.
* `CoreLean.WilsonLoop.LayerValues.piecewise`: two of them pieced together along sets of bonds.

## Main statements

* `CoreLean.WilsonLoop.LayerValues.map_piecewise`: piecing commutes with a map of the values.
* `CoreLean.WilsonLoop.Data.piecewise_eq_layerValues`: `Data.piecewise` is the case of gauge data.

## References

* Core `def:regular-fields`(ii), `def:chain-members`, `def:chain-pair`
  (`Continuum Limit Drafts/BALABAN_CORE.tex`).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- **Values on the bonds of the lattices of all scales**: a function on the bonds of every lattice
`T^{(i)}`, with values in `α`.  `Data G S` and `ComplexData N S` are the cases `G` and `GL_N(ℂ)`. -/
abbrev LayerValues (α : Type*) (S : Scales) := ∀ i, Fin 4 → Site (S.cellNum i) → α

namespace LayerValues

variable {α β : Type*} {S : Scales}

open Classical in
/-- **Values pieced together** along sets of bonds: `W` on the bonds of `B`, and `W'` on the
others. -/
def piecewise (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (W W' : LayerValues α S) :
    LayerValues α S :=
  fun i μ y ↦ if ∃ hi, (μ, y) ∈ B i hi then W i μ y else W' i μ y

variable {B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))} {W W' W'' : LayerValues α S}
  {i : ℕ}

theorem piecewise_apply_of_mem (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)} (h : b ∈ B i hi) :
    piecewise B W W' i b.1 b.2 = W i b.1 b.2 :=
  ite_eq_left ⟨hi, h⟩

theorem piecewise_apply_of_notMem (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (h : b ∉ B i hi) : piecewise B W W' i b.1 b.2 = W' i b.1 b.2 :=
  ite_eq_right fun h' ↦ h h'.2

theorem piecewise_apply_of_not_le (hi : ¬i ≤ S.k) : piecewise B W W' i = W' i :=
  funext₂ fun _ _ ↦ ite_eq_right fun h ↦ hi h.1

/-- Pieced values at a bond read the second values only if the bond is not in `B`. -/
theorem piecewise_apply_congr (hi : i ≤ S.k) {b : Fin 4 × Site (S.cellNum i)}
    (h : b ∉ B i hi → W' i b.1 b.2 = W'' i b.1 b.2) :
    piecewise B W W' i b.1 b.2 = piecewise B W W'' i b.1 b.2 := by
  by_cases hb : b ∈ B i hi
  · rw [piecewise_apply_of_mem hi hb, piecewise_apply_of_mem hi hb]
  · rw [piecewise_apply_of_notMem hi hb, piecewise_apply_of_notMem hi hb, h hb]

/-- **Piecing commutes with a map of the values**, such as the embedding of `G` in `GL_N(ℂ)`. -/
theorem map_piecewise (f : α → β) (W W' : LayerValues α S) :
    (fun i μ y ↦ f (piecewise B W W' i μ y)) =
      piecewise B (fun i μ y ↦ f (W i μ y)) fun i μ y ↦ f (W' i μ y) := by
  funext i μ y
  exact apply_ite f _ _ _

end LayerValues

/-- Pieced gauge data are the pieced values in `G`. -/
theorem Data.piecewise_eq_layerValues {N : ℕ} {G : GaugeGroup N} {S : Scales}
    (B : ∀ i, i ≤ S.k → Finset (Fin 4 × Site (S.cellNum i))) (W W' : Data G S) :
    Data.piecewise B W W' = LayerValues.piecewise B W W' := by
  funext i μ y
  by_cases hi : i ≤ S.k
  · by_cases hb : (μ, y) ∈ B i hi
    · rw [Data.piecewise_apply_of_mem hi hb]
      exact (LayerValues.piecewise_apply_of_mem (b := (μ, y)) hi hb).symm
    · rw [Data.piecewise_apply_of_notMem hi hb]
      exact (LayerValues.piecewise_apply_of_notMem (b := (μ, y)) hi hb).symm
  · rw [Data.piecewise_apply_of_not_le _ _ hi, LayerValues.piecewise_apply_of_not_le hi]

end CoreLean.WilsonLoop
