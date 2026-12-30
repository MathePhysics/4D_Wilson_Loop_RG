module

public import CoreLean.WilsonLoop.Core.History
public import CoreLean.WilsonLoop.Core.ReducedRegions

/-!
# The box of a relic region

Core (`BALABAN_CORE.tex`), `thm:r-operation`(v), `def:history`(iii), `def:component-factor`: a relic region `(Y, n)` of the order of the label has a box, the box `Λ_Y` of `Y` as a small and old component of the label from which the operation
has formed the region. The new label does not determine it: its regions of large fields of the orders `j < n` do not meet `Y`, so that its own box `Label.treatedBox` is empty. The box is therefore read from the formation of the label.

* `Label.Formation.relicBox`: the box.
* `Label.Formation.relicBox_operation`: the box of a component of the second class after an operation.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

variable {C : CubeSystem}

/-- **The box of a relic region `(Y, n)` of the order of the label** (Core, `thm:r-operation`(v),
`def:history`(iii)): the box `Λ_Y` of `Y` as a small and old component of the label from which the
operation has formed the region, with the data `op n` of the operation.  It is empty for a set `Y`
which is no relic region of the order of the label. -/
def Label.Formation.relicBox (op : ℕ → ROperationParams) : {n : ℕ} → {ℓ : Label C n} →
    ℓ.Formation → Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)
  | _, _, .zero, _ => ∅
  | _, _, .step .., _ => ∅
  | n, _, .operation (ℓ := ℓ) f ρ _, Y =>
    if Y ∈ ρ.treated \ ρ.first then ℓ.treatedBox (op n).toOperationParams Y else f.relicBox op Y

/-- After an operation the box of a component of the second class is its box in the old label. -/
theorem Label.Formation.relicBox_operation (op : ℕ → ROperationParams) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice) (hLR : 27 < C.L * C.R n) {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : Y ∈ ρ.treated) (hY1 : Y ∉ ρ.first) :
    (f.operation ρ hLR).relicBox op Y = ℓ.treatedBox (op n).toOperationParams Y := by
  rw [Label.Formation.relicBox]
  exact ite_eq_left (mem_sdiff.2 ⟨hY, hY1⟩)

end CoreLean.WilsonLoop

end
