module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithm of a ratio near one

## Main statement

* `Asymptotics.IsBigO.log_div`: if `f → a ≠ 0` and `f - a = O(g)`, then `log (f / a) = O(g)`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- If `f` tends to `a ≠ 0` with an error of order `g`, then `log (f / a)` is of order `g`. -/
theorem Asymptotics.IsBigO.log_div {α F : Type*} [Norm F] {l : Filter α} {f : α → ℝ} {g : α → F}
    {a : ℝ} (h : (fun x ↦ f x - a) =O[l] g) (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    (fun x ↦ Real.log (f x / a)) =O[l] g := by
  refine (((Real.differentiableAt_log ha).isBigO_sub.comp_tendsto hf).trans h).congr' ?_ .rfl
  filter_upwards [hf.eventually_ne ha] with x hx
  exact (Real.log_div hx ha).symm
