module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Order.Filter.IsBounded

/-!
# A dominated function times a bounded function

If `f =O[l] g` and `h` is bounded along `l`, then `f * h =O[l] g`
(`Asymptotics.IsBigO.mul_isBoundedUnder`); in particular if `‖h x‖ ≤ B` for every `x`
(`Asymptotics.IsBigO.mul_of_norm_le`).  Mathlib has `IsBigO.mul` (products of dominated
functions) and `Filter.IsBoundedUnder.isBigO_one`, through which this goes with a rewriting of
`g * 1`, but not the statement itself.

## Main statements

* `Asymptotics.IsBigO.mul_isBoundedUnder`, `Asymptotics.IsBigO.mul_of_norm_le`.
-/

@[expose] public section

namespace Asymptotics

open Filter

variable {α R F : Type*} [SeminormedRing R] [SeminormedAddCommGroup F] {l : Filter α}
  {f h : α → R} {g : α → F}

/-- **A function dominated by `g`, times a function bounded along the filter, is dominated by
`g`.** -/
theorem IsBigO.mul_isBoundedUnder (hf : f =O[l] g) (hh : IsBoundedUnder (· ≤ ·) l fun x ↦ ‖h x‖) :
    (fun x ↦ f x * h x) =O[l] g := by
  obtain ⟨c, hfc⟩ := hf.bound
  obtain ⟨B, hB⟩ := hh
  refine IsBigO.of_bound (max c 0 * max B 0) ?_
  filter_upwards [hfc, eventually_map.1 hB] with x hx hBx
  calc ‖f x * h x‖ ≤ ‖f x‖ * ‖h x‖ := norm_mul_le _ _
    _ ≤ max c 0 * ‖g x‖ * max B 0 :=
      mul_le_mul (hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
        (hBx.trans (le_max_left _ _)) (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (norm_nonneg _))
    _ = max c 0 * max B 0 * ‖g x‖ := mul_right_comm _ _ _

/-- **A function dominated by `g`, times a bounded function, is dominated by `g`.** -/
theorem IsBigO.mul_of_norm_le (hf : f =O[l] g) {B : ℝ} (hh : ∀ x, ‖h x‖ ≤ B) :
    (fun x ↦ f x * h x) =O[l] g :=
  hf.mul_isBoundedUnder ⟨B, eventually_map.2 (.of_forall hh)⟩

end Asymptotics
