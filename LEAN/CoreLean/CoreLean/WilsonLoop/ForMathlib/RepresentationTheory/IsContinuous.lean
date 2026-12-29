module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Transport

/-!
# Continuous representations of topological groups

A representation `ρ` of a topological group `G` on a topological vector space `V` is *continuous*
(strongly continuous) when its orbit maps `g ↦ ρ g v` are continuous
(`Representation.IsContinuous`).  This is the continuity of the representations of a compact
group in Peter–Weyl theory, and of the irreducible unitary representations of the gauge group
of [WL] `def:loop-ensemble`(iii).  On a finite-dimensional normed space it is the continuity of
`g ↦ ρ g` in the operator norm (`Representation.IsContinuous.continuous_toContinuousLinearMap`),
so that on a compact group the operators and the orbits are integrable for every finite measure.

## Main definitions

* `Representation.IsContinuous ρ`: the orbit maps `g ↦ ρ g v` are continuous.

## Main statements

* `Representation.IsContinuous.transport`: transport along a continuous linear equivalence.
* `Representation.IsContinuous.continuous_toContinuousLinearMap`: continuity in the operator norm.
* `Representation.IsContinuous.integrable_apply`,
  `Representation.IsContinuous.integrable_toContinuousLinearMap`: integrability on a compact group.

## Implementation notes

Mathlib's `ContRepresentation` (`Mathlib/RepresentationTheory/Continuous/Basic.lean`) asks each
`ρ g` to be continuous, not the continuity in `g`; the predicate here is that continuity, unbundled
and for Mathlib's `Representation`.  The field is named as in `IsContinuousUnitary.continuous_apply`
of upstream's library `PeterWeyl` (`LEAN/Libraries/PeterWeyl/PeterWeyl/Basic.lean`, not a
dependency of `CoreLean`), which is `IsContinuous` together with `Representation.IsUnitary`.
A Mathlib candidate.
-/

@[expose] public section

open MeasureTheory

namespace Representation

variable {k G V W : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace W]

/-- **A continuous representation** (strongly continuous): its orbit maps `g ↦ ρ g v` are
continuous. -/
structure IsContinuous (ρ : Representation k G V) : Prop where
  /-- The orbit maps are continuous. -/
  continuous_apply : ∀ v, Continuous (ρ · v)

namespace IsContinuous

variable {ρ : Representation k G V}

/-- The transport of a continuous representation along a continuous linear equivalence is
continuous (only the continuity of `e`, not of `e⁻¹`, is used). -/
theorem transport (hρ : ρ.IsContinuous) {e : V ≃ₗ[k] W} (he : Continuous e) :
    (ρ.transport e).IsContinuous :=
  ⟨fun w ↦ he.comp (hρ.continuous_apply (e.symm w))⟩

end IsContinuous

section Normed

variable {𝕜 U : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] {ρ : Representation 𝕜 G U}

/-- In finite dimension a continuous representation is continuous in the operator norm. -/
theorem IsContinuous.continuous_toContinuousLinearMap [FiniteDimensional 𝕜 U]
    (hρ : ρ.IsContinuous) : Continuous fun g ↦ LinearMap.toContinuousLinearMap (ρ g) :=
  continuous_clm_apply.2 fun u ↦ by simpa using hρ.continuous_apply u

/-- A representation of finite dimension is continuous if and only if it is continuous in the
operator norm. -/
theorem isContinuous_iff_continuous_toContinuousLinearMap [FiniteDimensional 𝕜 U] :
    ρ.IsContinuous ↔ Continuous fun g ↦ LinearMap.toContinuousLinearMap (ρ g) :=
  ⟨IsContinuous.continuous_toContinuousLinearMap, fun h ↦
    ⟨fun u ↦ by simpa using (continuous_clm_apply.1 h) u⟩⟩

variable [MeasurableSpace G] [OpensMeasurableSpace G] [CompactSpace G] {μ : Measure G}
  [IsFiniteMeasure μ]

omit [CompleteSpace 𝕜] in
/-- **The orbits of a continuous representation of a compact group are integrable** for a finite
measure. -/
theorem IsContinuous.integrable_apply (hρ : ρ.IsContinuous) (u : U) :
    Integrable (ρ · u) μ :=
  (hρ.continuous_apply u).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- **A continuous representation of a compact group is integrable in the operator norm**, for a
finite measure. -/
theorem IsContinuous.integrable_toContinuousLinearMap [FiniteDimensional 𝕜 U]
    (hρ : ρ.IsContinuous) : Integrable (fun g ↦ LinearMap.toContinuousLinearMap (ρ g)) μ :=
  hρ.continuous_toContinuousLinearMap.integrable_of_hasCompactSupport (.of_compactSpace _)

end Normed

end Representation
