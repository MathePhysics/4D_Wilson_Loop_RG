module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.Algebra.Module.Equiv.Basic

/-!
# Continuous group isomorphisms are quasi-measure-preserving for Haar measures

A continuous isomorphism `e : G ≃ₜ* H` of topological groups, with `H` locally compact and second
countable, is quasi-measure-preserving from any Haar measure of `G` to any Haar measure of `H`: the
image of a Haar measure is a Haar measure (`ContinuousMulEquiv.isHaarMeasure_map`), and an invariant
measure is absolutely continuous with respect to a Haar measure
(`MeasureTheory.Measure.absolutelyContinuous_isHaarMeasure`).  In particular the preimage of a null
set is null (`MeasureTheory.QuasiMeasurePreserving.preimage_null`).  Mathlib has the endomorphism
forms
(`ContinuousLinearMap.quasiMeasurePreserving`,
`MeasureTheory.Measure.addHaar_preimage_continuousLinearEquiv`).

## Main statements

* `ContinuousMulEquiv.quasiMeasurePreserving`, `ContinuousAddEquiv.quasiMeasurePreserving`.
* `ContinuousLinearEquiv.quasiMeasurePreserving`: the case of a continuous linear equivalence.
-/

@[expose] public section

open MeasureTheory

/-- **A continuous group isomorphism is quasi-measure-preserving for Haar measures**: for Haar
measures `μ` on `G` and `ν` on `H`, locally compact and second countable, the image of `μ` under a
continuous isomorphism `e : G ≃ₜ* H` is a Haar measure, hence absolutely continuous with respect to
`ν`. -/
@[to_additive /-- **A continuous additive group isomorphism is quasi-measure-preserving for additive
Haar measures**: for additive Haar measures `μ` on `G` and `ν` on `H`, locally compact and second
countable, the image of `μ` under a continuous isomorphism `e : G ≃ₜ+ H` is an additive Haar
measure, hence absolutely continuous with respect to `ν`. -/]
theorem ContinuousMulEquiv.quasiMeasurePreserving {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
    [SecondCountableTopology H] (e : G ≃ₜ* H) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] : QuasiMeasurePreserving e μ ν :=
  ⟨e.continuous.aemeasurable, Measure.absolutelyContinuous_isHaarMeasure _ _⟩

/-- **A continuous linear equivalence is quasi-measure-preserving for additive Haar measures**:
`ContinuousAddEquiv.quasiMeasurePreserving` for `e : E ≃L[R] F`, with `F` locally compact and second
countable (for instance a finite-dimensional real normed space). -/
theorem ContinuousLinearEquiv.quasiMeasurePreserving {R E F : Type*} [Semiring R]
    [AddCommGroup E] [Module R E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module R F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F]
    [SecondCountableTopology F] (e : E ≃L[R] F) (μ : Measure E) [μ.IsAddHaarMeasure]
    (ν : Measure F) [ν.IsAddHaarMeasure] : QuasiMeasurePreserving e μ ν :=
  e.toContinuousAddEquiv.quasiMeasurePreserving μ ν
