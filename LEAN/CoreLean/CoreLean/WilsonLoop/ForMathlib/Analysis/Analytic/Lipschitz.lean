module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A function analytic on a compact convex set is Lipschitz on it

A function of a normed space over `ℝ` or `ℂ` which is analytic at every point of a compact convex
set `s` (`AnalyticOnNhd`) is `C¹` on a neighbourhood of `s`, hence Lipschitz on `s`
(`ContDiffOn.exists_lipschitzOnWith`).  On a closed ball of a finite-dimensional space it is so
bounded by a multiple of the distance to the centre, plus its value there.

## Main statements

* `AnalyticOnNhd.exists_lipschitzOnWith`: the Lipschitz bound on a compact convex set.
* `AnalyticOnNhd.exists_norm_sub_le_mul`: `‖f x - f x₀‖ ≤ C ‖x - x₀‖` on a closed ball about `x₀`
  of a finite-dimensional space.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/ContDiff/RCLike.lean`.
-/

@[expose] public section

open Metric

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [IsScalarTower ℝ 𝕜 E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [IsScalarTower ℝ 𝕜 F] [CompleteSpace F] {f : E → F}

/-- **A function analytic on a compact convex set is Lipschitz on it.** -/
theorem AnalyticOnNhd.exists_lipschitzOnWith {s : Set E} (hf : AnalyticOnNhd 𝕜 f s)
    (hs : IsCompact s) (hc : Convex ℝ s) : ∃ K, LipschitzOnWith K f s :=
  ContDiffOn.exists_lipschitzOnWith (n := 1)
    (fun x hx ↦ ((hf x hx).restrictScalars (𝕜' := 𝕜)).contDiffAt.contDiffWithinAt) one_ne_zero
    hc hs

/-- **A function analytic on a closed ball of a finite-dimensional space changes by at most a
multiple of the distance to the centre** on it: `‖f x - f x₀‖ ≤ C ‖x - x₀‖`. -/
theorem AnalyticOnNhd.exists_norm_sub_le_mul [FiniteDimensional 𝕜 E] {x₀ : E} {r : ℝ}
    (hf : AnalyticOnNhd 𝕜 f (closedBall x₀ r)) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ closedBall x₀ r, ‖f x - f x₀‖ ≤ C * ‖x - x₀‖ := by
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (isCompact_closedBall x₀ r) (convex_closedBall x₀ r)
  refine ⟨K, K.2, fun x hx ↦ ?_⟩
  have h := hK.dist_le_mul x hx x₀ (mem_closedBall_self (dist_nonneg.trans hx))
  rwa [dist_eq_norm, dist_eq_norm] at h
