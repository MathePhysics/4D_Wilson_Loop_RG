module

public import Mathlib.Probability.Kernel.Defs

/-!
# The kernel of a family of measures

A family `κ : α → Measure β` is a kernel when it is measurable.  `Kernel.ofFun κ` is that kernel,
and the junk value `0` when `κ` is not measurable, as `Kernel.map` is for a map that is not
measurable.  This lets a definition use a family whose measurability rests on hypotheses (the
measures `ν_X` of the Balaban Core) as a kernel, with the hypotheses entering only the theorems.

## Main definitions

* `ProbabilityTheory.Kernel.ofFun κ`: the kernel `κ` if it is measurable, `0` otherwise.

## Main statements

* `Kernel.coe_ofFun`, `Kernel.ofFun_apply`: `ofFun κ` is `κ` for a measurable `κ`.
* `Kernel.ofFun_of_not_measurable`: the junk value.
* `Kernel.ofFun_apply_congr`: `ofFun κ` takes equal values where `κ` does.
* `Kernel.isFiniteKernel_ofFun`: `ofFun κ` is a finite kernel if the masses of `κ` are bounded.

Mathlib candidate.
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {κ : α → Measure β}

open Classical in
/-- **The kernel of a family of measures**: the family `κ` if it is measurable, and the junk
value `0` otherwise. -/
noncomputable def ofFun (κ : α → Measure β) : Kernel α β :=
  if hκ : Measurable κ then ⟨κ, hκ⟩ else 0

theorem ofFun_of_measurable (hκ : Measurable κ) : ofFun κ = ⟨κ, hκ⟩ := by
  simp [ofFun, hκ]

/-- The junk value: the kernel of a family which is not measurable is `0`. -/
theorem ofFun_of_not_measurable (hκ : ¬Measurable κ) : ofFun κ = 0 := by
  simp [ofFun, hκ]

/-- The kernel of a measurable family is the family. -/
theorem coe_ofFun (hκ : Measurable κ) : ⇑(ofFun κ) = κ := by
  rw [ofFun_of_measurable hκ]
  rfl

theorem ofFun_apply (hκ : Measurable κ) (a : α) : ofFun κ a = κ a := by
  rw [coe_ofFun hκ]

/-- **The kernel of a family takes equal values where the family does**, measurable or not. -/
theorem ofFun_apply_congr {a a' : α} (h : κ a = κ a') : ofFun κ a = ofFun κ a' := by
  by_cases hκ : Measurable κ
  · rw [ofFun_apply hκ, ofFun_apply hκ, h]
  · rw [ofFun_of_not_measurable hκ]
    rfl

/-- **The kernel of a family of uniformly bounded mass is finite.** -/
theorem isFiniteKernel_ofFun {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ a, κ a univ ≤ c) :
    IsFiniteKernel (ofFun κ) := by
  by_cases hκ : Measurable κ
  · rw [ofFun_of_measurable hκ]
    exact ⟨⟨c, hc.lt_top, h⟩⟩
  · rw [ofFun_of_not_measurable hκ]
    infer_instance

end ProbabilityTheory.Kernel
