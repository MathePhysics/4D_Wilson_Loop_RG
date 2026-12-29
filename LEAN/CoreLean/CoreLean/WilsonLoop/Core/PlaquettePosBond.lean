module

public import CoreLean.WilsonLoop.Core.PlaquetteBonds

/-!
# Positive bonds of a plaquette

`plaqPosBond` pairs the direction and base point of each positive bond in the order of
`plaqHol`. By `plaqRestrict_apply`, the restriction of a field at index `k` is its value on
this bond. The inverse for a backward traversal is taken in the holonomy.

## References

* Core `def:configurations`, `def:action`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ}

/-- The positive bond at position `k` of `p_{μν}(x)` (Core, `def:configurations`).
The oriented bond of the boundary path is `CoreLean.plaqBond`. -/
def plaqPosBond (μ ν : Fin 4) (x : Site n) (k : Fin 4) : Fin 4 × Site n :=
  (plaqDir μ ν k, x + plaqSite n μ ν k)

variable (μ ν : Fin 4) (x : Site n)

@[simp] theorem plaqPosBond_zero : plaqPosBond μ ν x 0 = (μ, x) := by
  simp [plaqPosBond]

@[simp] theorem plaqPosBond_one : plaqPosBond μ ν x 1 = (ν, x + unit n μ) := by
  simp [plaqPosBond]

@[simp] theorem plaqPosBond_two : plaqPosBond μ ν x 2 = (μ, x + unit n ν) := by
  simp [plaqPosBond]

@[simp] theorem plaqPosBond_three : plaqPosBond μ ν x 3 = (ν, x) := by
  simp [plaqPosBond]

/-- Restricting a field to a plaquette reads its values on the four positive bonds
(Core, `def:configurations`). -/
theorem plaqRestrict_apply {X : Type*} (F : Fin 4 → Site n → X) (k : Fin 4) :
    plaqRestrict F μ ν x k = F (plaqPosBond μ ν x k).1 (plaqPosBond μ ν x k).2 :=
  rfl

end CoreLean.WilsonLoop
