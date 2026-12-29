module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.Collection
public import CoreLean.WilsonLoop.Core.LabelBoundaryField
public import CoreLean.WilsonLoop.Core.Minimiser

/-!
# The constants of the operation

The constants of a density (`DensityConstants`, `Core/Density.lean`; Core, `def:density`) are those which the step needs. The operation `𝐑` reads two more: its
parameters at every order (`def:admissible`, `def:r-operation`), and the smallness of the backgrounds of the boxes, which the relic regions read
(`def:history`(iii)(c)).

* `OperationConstants`: the constants of a density with these two, with a coercion to `DensityConstants`.
* `OperationConstants.historyNumbers`: the numbers of the tests which the histories of the terms record.
* `DensityConstants.R₂_mul_M₁_le`: a consequence of the condition on the block size of the class.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (C : CubeSystem) (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N]

namespace DensityConstants

variable {C G} (c : DensityConstants C G)

/-- `M_c ≥ R₂ M₁`, from `M_c ≥ L (R₂ + 1) M₁` (`eq:layer-condition`). -/
theorem R₂_mul_M₁_le : c.minimiser.R₂ * c.minimiser.M₁ ≤ C.L ^ c.eMc :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ C.L_pos)).trans c.L_mul_R₂_mul_M₁_le

end DensityConstants

/-- **The constants of the operation** (Core, `sec:labels`, `def:admissible`, `def:r-operation`): the constants of a density with the parameters of the
operations `𝐑` of the orders `n` and the smallness of the boxes. The step does not use the two further fields. -/
structure OperationConstants extends DensityConstants C G where
  /-- The parameters of the operation of the order `n`. -/
  op : ℕ → ROperationParams
  /-- The bound below which the test of a box is one. -/
  boxSmallness : ℝ

namespace OperationConstants

/-- The constants of the operation are constants of a density. -/
instance : CoeOut (OperationConstants C G) (DensityConstants C G) := ⟨toDensityConstants⟩

variable {C G} (c : OperationConstants C G)

/-- The numbers of all the tests which the histories of the terms record (Core, `def:history`):
those of the steps (`historyTests`), the data of the operations and the number `s` of the
backgrounds of the boxes, which the relic regions read (`def:history`(iii)(c)). -/
@[simps toHistoryTests op boxSmallness]
def historyNumbers : HistoryNumbers C G where
  toHistoryTests := c.historyTests
  op := c.op
  boxSmallness := c.boxSmallness


end OperationConstants

end WilsonLoop

end CoreLean
