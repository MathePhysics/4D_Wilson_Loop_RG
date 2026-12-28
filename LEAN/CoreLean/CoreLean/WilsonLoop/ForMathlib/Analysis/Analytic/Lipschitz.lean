module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A function analytic on a compact convex set is Lipschitz on it

A function of a complex normed space which is analytic at every point of a compact convex set `s`
is `C¹` on a neighbourhood of `s`, hence Lipschitz on `s`
(`ContDiffOn.exists_lipschitzOnWith`).  On a closed ball of a finite-dimensional space it is so
bounded by a multiple of the distance to the centre, plus its value there.

## Main statements

* `IsCompact.exists_lipschitzOnWith_of_forall_analyticAt`: the Lipschitz bound on a compact convex
  set.
* `exists_norm_sub_le_mul_of_forall_analyticAt`: `‖f x - f x₀‖ ≤ C ‖x - x₀‖` on a closed ball about
  `x₀` of a finite-dimensional space.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/ContDiff/RCLike.lean`.
-/

@[expose] public section

open Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {f : E → F}

/-- **A function analytic at every point of a compact convex set is Lipschitz on it.** -/
theorem IsCompact.exists_lipschitzOnWith_of_forall_analyticAt {s : Set E} (hs : IsCompact s)
    (hc : Convex ℝ s) (hf : ∀ x ∈ s, AnalyticAt ℂ f x) : ∃ K, LipschitzOnWith K f s :=
  ContDiffOn.exists_lipschitzOnWith (n := 1)
    (fun x hx ↦ ((hf x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt) one_ne_zero
    hc hs

/-- **A function analytic on a closed ball of a finite-dimensional space changes by at most a
multiple of the distance to the centre** on it: `‖f x - f x₀‖ ≤ C ‖x - x₀‖`. -/
theorem exists_norm_sub_le_mul_of_forall_analyticAt [FiniteDimensional ℂ E] {x₀ : E} {r : ℝ}
    (hf : ∀ x ∈ closedBall x₀ r, AnalyticAt ℂ f x) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ closedBall x₀ r, ‖f x - f x₀‖ ≤ C * ‖x - x₀‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨K, hK⟩ := (isCompact_closedBall x₀ r).exists_lipschitzOnWith_of_forall_analyticAt
    (convex_closedBall x₀ r) hf
  refine ⟨K, K.2, fun x hx ↦ ?_⟩
  have h := hK.dist_le_mul x hx x₀ (mem_closedBall_self (dist_nonneg.trans hx))
  rwa [dist_eq_norm, dist_eq_norm] at h
