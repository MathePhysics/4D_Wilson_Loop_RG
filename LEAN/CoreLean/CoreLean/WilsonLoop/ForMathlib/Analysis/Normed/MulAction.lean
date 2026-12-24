module

public import Mathlib.Analysis.Normed.MulAction

@[expose] public section

/-!
# Bounds on the norm of a scalar multiple

`‖a • b‖ ≤ A * B` from `‖a‖ ≤ A` and `‖b‖ ≤ B`, the analogue for `IsBoundedSMul` of Mathlib's
`norm_mul_le_of_le`.  A Mathlib candidate, for `Mathlib/Analysis/Normed/MulAction.lean`, next to
`norm_smul_le`.
-/

variable {α β : Type*} [SeminormedRing α] [SeminormedAddGroup β] [SMulZeroClass α β]
  [IsBoundedSMul α β]

/-- `‖a • b‖ ≤ A * B` if `‖a‖ ≤ A` and `‖b‖ ≤ B`. -/
theorem norm_smul_le_of_le {a : α} {b : β} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖a • b‖ ≤ A * B :=
  (norm_smul_le a b).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
