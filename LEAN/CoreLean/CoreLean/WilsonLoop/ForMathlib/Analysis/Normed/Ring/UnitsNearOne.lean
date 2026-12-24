module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.Constructions

@[expose] public section

/-!
# Families of units near `1`

A family of units of a normed ring, continuous at a point where it takes the value `1`, stays
within any `ε > 0` of `1` near that point
(`ContinuousAt.eventually_norm_units_val_sub_one_lt`).  A Mathlib candidate.
-/

open Filter
open scoped Topology

/-- **A family of units continuous at a point where it is `1` stays near `1`**: in a normed
ring, for every `ε > 0`, `‖g x - 1‖ < ε` for `x` near `x₀`. -/
theorem ContinuousAt.eventually_norm_units_val_sub_one_lt {R X : Type*} [NormedRing R]
    [TopologicalSpace X] {x₀ : X} {g : X → Rˣ} (hg : ContinuousAt g x₀) (h1 : g x₀ = 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ‖((g x : Rˣ) : R) - 1‖ < ε := by
  have h := (Units.continuous_val.continuousAt.comp hg).eventually (Metric.ball_mem_nhds _ hε)
  simpa [h1, dist_eq_norm] using h
