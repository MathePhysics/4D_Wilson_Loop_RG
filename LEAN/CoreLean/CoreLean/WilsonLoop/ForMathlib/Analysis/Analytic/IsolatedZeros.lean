module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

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

A holomorphic function of one complex variable which takes values in a closed complex subspace at
the real points near a real point of a preconnected set takes all its values on the set there: the
real points accumulate at the point.  This continues a statement on the real line, such as the
reality of a function, to the complex plane.

## Main statements

* `AnalyticOnNhd.mapsTo_of_frequently_mem`: the identity theorem for values in a closed submodule.
* `AnalyticOnNhd.mapsTo_of_frequently_ofReal_mem`, `AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem`:
  its form from values at real points.
* `RCLike.tendsto_ofReal_nhdsNE`: the real points accumulate at a real point of `ℂ` (or `ℝ`).
-/

@[expose] public section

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

/-- The inclusion `ℝ → 𝕂` maps the punctured neighbourhoods of `x` into those of `x`: the real
points accumulate at each real point of `𝕂` (`ℝ` or `ℂ`). -/
theorem RCLike.tendsto_ofReal_nhdsNE {𝕂 : Type*} [RCLike 𝕂] (x : ℝ) :
    Tendsto ((↑) : ℝ → 𝕂) (𝓝[≠] x) (𝓝[≠] (x : 𝕂)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    RCLike.continuous_ofReal.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun _ ht ↦ RCLike.ofReal_injective.ne ht)

section ofReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The identity theorem from real points, for values in a closed submodule**: a holomorphic
function of one complex variable on a preconnected set `U`, which takes values in a closed complex
submodule `S` at real points `t` frequently near a real point `x₀ ∈ U`, takes all its values on
`U` in `S` (`AnalyticOnNhd.mapsTo_of_frequently_mem`, `RCLike.tendsto_ofReal_nhdsNE`). -/
theorem AnalyticOnNhd.mapsTo_of_frequently_ofReal_mem {f : ℂ → E} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) {x₀ : ℝ} (h₀ : (x₀ : ℂ) ∈ U)
    {S : Submodule ℂ E} (hS : IsClosed (S : Set E)) (hfr : ∃ᶠ t : ℝ in 𝓝[≠] x₀, f t ∈ S) :
    Set.MapsTo f U S :=
  hf.mapsTo_of_frequently_mem hU h₀ hS
    ((RCLike.tendsto_ofReal_nhdsNE (𝕂 := ℂ) x₀).frequently hfr)

/-- **The identity theorem from a real neighbourhood, for values in a closed submodule**: a
holomorphic function of one complex variable on a preconnected set `U`, which takes values in a
closed complex submodule `S` at the real points near a real point `x₀ ∈ U`, takes all its values on
`U` in `S`.  Applied to the complexification of a real parameter, it continues to complex
parameters a property which holds for real ones. -/
theorem AnalyticOnNhd.mapsTo_of_eventually_ofReal_mem {f : ℂ → E} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U) {x₀ : ℝ} (h₀ : (x₀ : ℂ) ∈ U)
    {S : Submodule ℂ E} (hS : IsClosed (S : Set E)) (hev : ∀ᶠ t : ℝ in 𝓝 x₀, f t ∈ S) :
    Set.MapsTo f U S :=
  hf.mapsTo_of_frequently_ofReal_mem hU h₀ hS (hev.filter_mono nhdsWithin_le_nhds).frequently

end ofReal
