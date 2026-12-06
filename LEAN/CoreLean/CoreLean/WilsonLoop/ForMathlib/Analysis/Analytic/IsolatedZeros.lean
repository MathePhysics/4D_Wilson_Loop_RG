import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# The identity theorem for values in a closed subspace

Mathlib's identity theorem `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` says
that an analytic function of one variable on a preconnected set which vanishes frequently near a
point of the set vanishes on it.  Its form for a closed subspace: an analytic function which takes
values in a closed submodule `S` frequently near a point takes all its values on the set in `S`
(apply the identity theorem to the composition with the quotient map `F → F ⧸ S`).  On a real
interval, this is the continuation of the reality of a real-analytic curve from a neighbourhood
of a point to the whole interval.  The form from a neighbourhood, in several variables, is
`AnalyticOnNhd.mapsTo_of_eventually_mem` (`ForMathlib/Analysis/Analytic/Uniqueness.lean`).

## Main statements

* `AnalyticOnNhd.mapsTo_of_frequently_mem`: the identity theorem for values in a closed submodule.
-/

open Filter Topology

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The identity theorem for values in a closed submodule**: an analytic function of one variable
on a preconnected set `U`, which takes values in a closed submodule `S` frequently near a point
`z₀ ∈ U` (in the punctured neighbourhoods), takes all its values on `U` in `S`. -/
theorem AnalyticOnNhd.mapsTo_of_frequently_mem {f : 𝕜 → F} {U : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) {z₀ : 𝕜} (h₀ : z₀ ∈ U)
    {S : Submodule 𝕜 F} (hS : IsClosed (S : Set F)) (hfr : ∃ᶠ z in 𝓝[≠] z₀, f z ∈ S) :
    Set.MapsTo f U S := by
  have hπ : ∀ x, S.mkQL x = 0 ↔ x ∈ S := fun x ↦ Submodule.Quotient.mk_eq_zero S
  have h := (S.mkQL.comp_analyticOnNhd hf).eqOn_zero_of_preconnected_of_frequently_eq_zero hU h₀
    (hfr.mono fun z hz ↦ (hπ _).2 hz)
  exact fun z hz ↦ (hπ _).1 (h hz)
