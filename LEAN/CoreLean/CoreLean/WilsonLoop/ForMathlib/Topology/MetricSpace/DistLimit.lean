module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Distance between limits along two filters

`Filter.Tendsto.dist_le_of_frequently_prod` passes a distance bound to the limits
when the bound holds frequently along the product filter. This allows the two functions
to be compared only at selected pairs of indices, as in [WL] `eq:beta-definition`.
-/

public section

open Filter
open scoped Topology

/-- If the distance between two convergent functions is at most `d` frequently along
the product filter, the distance between their limits is at most `d`. -/
theorem Filter.Tendsto.dist_le_of_frequently_prod {α β X : Type*} [PseudoMetricSpace X]
    {l : Filter α} {l' : Filter β} {f : α → X} {g : β → X} {x y : X} {d : ℝ}
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l' (𝓝 y))
    (h : ∃ᶠ p in l ×ˢ l', dist (f p.1) (g p.2) ≤ d) : dist x y ≤ d :=
  le_of_tendsto_of_frequently ((hf.comp tendsto_fst).dist (hg.comp tendsto_snd)) h
