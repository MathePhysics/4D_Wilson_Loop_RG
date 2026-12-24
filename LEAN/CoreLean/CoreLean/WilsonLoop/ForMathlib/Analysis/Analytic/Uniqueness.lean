module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

@[expose] public section

/-!
# The identity theorem for values in a closed subspace, from a neighbourhood

Mathlib's identity theorem `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` says
that an analytic function on a preconnected set which vanishes near a point of the set vanishes on
it.  Its form for a closed subspace: an analytic function which takes values in a closed submodule
`S` near a point takes all its values on the set in `S` (apply the identity theorem to the
composition with the quotient map `F → F ⧸ S`).  The one-variable form from frequent values is
`AnalyticOnNhd.mapsTo_of_frequently_mem` (`ForMathlib/Analysis/Analytic/IsolatedZeros.lean`).

## Main statements

* `AnalyticOnNhd.mapsTo_of_eventually_mem`: the identity theorem for values in a closed submodule.
-/

open Filter Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The identity theorem for values in a closed submodule**: an analytic function on a
preconnected set `U`, which takes values in a closed submodule `S` near a point `z₀ ∈ U`, takes all
its values on `U` in `S`. -/
theorem AnalyticOnNhd.mapsTo_of_eventually_mem {f : E → F} {U : Set E}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {z₀ : E} (h₀ : z₀ ∈ U)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) (hev : ∀ᶠ z in 𝓝 z₀, f z ∈ S) :
    Set.MapsTo f U S := by
  have hπ : ∀ x, S.mkQL x = 0 ↔ x ∈ S := fun x ↦ Submodule.Quotient.mk_eq_zero S
  have h := (S.mkQL.comp_analyticOnNhd hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h₀
    (hev.mono fun z hz ↦ (hπ _).2 hz)
  exact fun z hz ↦ (hπ _).1 (h hz)
