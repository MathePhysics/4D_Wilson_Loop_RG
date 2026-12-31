module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Uniform convergence from an error bound

Functions with values in a pseudo-metric space converge uniformly on a set, if their distances to
the limit are eventually at most a bound which does not depend on the point and tends to `0`.

## Main statements

* `tendstoUniformlyOn_of_dist_le`
-/

@[expose] public section

open Filter Topology

/-- **An error bound which tends to `0` gives uniform convergence**: if eventually
`dist (F i x) (f x) ≤ b i` for all `x ∈ s`, and `b → 0`, then `F` converges to `f` uniformly on
`s`. -/
theorem tendstoUniformlyOn_of_dist_le {ι α β : Type*} [PseudoMetricSpace β] {F : ι → α → β}
    {f : α → β} {l : Filter ι} {s : Set α} {b : ι → ℝ}
    (h : ∀ᶠ i in l, ∀ x ∈ s, dist (F i x) (f x) ≤ b i) (hb : Tendsto b l (𝓝 0)) :
    TendstoUniformlyOn F f l s := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [h, hb.eventually_lt_const hε] with i hi hbi x hx
  exact (dist_comm _ _).trans_lt ((hi x hx).trans_lt hbi)
