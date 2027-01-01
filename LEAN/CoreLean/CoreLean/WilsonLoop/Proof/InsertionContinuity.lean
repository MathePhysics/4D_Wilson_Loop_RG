module

import CoreLean.WilsonLoop.Core.CurrentContinuity
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Lattice.GField

/-!
# Continuity of a holomorphic insertion along the physical current

In [WL] `def:dressed-loop`(iii) an insertion is holomorphic on its production domain
in two independent entries. In `eq:dressed-loop` the background determines both entries.
We hold the outer variables fixed and let the real field vary.

## Main statements

* `HolomorphicOnSet.tendsto_of_tendsto` passes a limit in ambient coordinates through
  a function holomorphic on a set, along points of the complex manifold.
* `PairOn.continuous_toAmbient_ofCurrent` gives continuity of the restricted configuration
  and current together in ambient coordinates.
* `PairOn.HolomorphicOn.continuousAt_ofCurrent` combines these facts for a gauge field.

## Implementation notes

The neighbourhood in the definition of holomorphy is in the ambient vector space.
This lets us use filters on arbitrary parameter types without a topology on the set of
pairs or a differentiable parametrisation of the real fields.

## References

* [WL] `def:dressed-loop`(iii), `eq:production-space`, `eq:dressed-loop`, `lem:flat-values`.
* Core `def:pair-families`, `eq:current`.
-/

public section

open CoreLean Filter Finset
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

/-- A function holomorphic on a set preserves limits in ambient coordinates when
the limit point and eventually the varying points lie in `D ∩ M`. Only there does
the local holomorphic extension have to agree with the given function
(Core `def:pair-families`, [WL] `def:dressed-loop`(iii)). -/
theorem HolomorphicOnSet.tendsto_of_tendsto
    {P E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {e : P → E} {D M : Set P}
    {f : P → B} (hf : HolomorphicOnSet e M D f)
    {l : Filter ι} {u : ι → P} {p : P} (hp : p ∈ D ∩ M)
    (hu : ∀ᶠ i in l, u i ∈ D ∩ M) (he : Tendsto (e ∘ u) l (𝓝 (e p))) :
    Tendsto (f ∘ u) l (𝓝 (f p)) := by
  obtain ⟨O, -, hDO, g, hg, hloc⟩ := hf
  have hO : Set.MapsTo e D O := Set.mapsTo_iff_image_subset.mpr hDO
  obtain ⟨V, hV, H, hH, hgH⟩ := hloc p hp.2 (hO hp.1)
  have hEq {q : P} (hq : q ∈ D ∩ M) (hqV : e q ∈ V) : H (e q) = f q :=
    (hgH q hq.2 hqV (hO hq.1)).symm.trans (hg hq.1)
  rw [← hEq hp (mem_of_mem_nhds hV)]
  refine ((hH.differentiableAt hV).continuousAt.tendsto.comp he).congr' ?_
  filter_upwards [hu, he.eventually_mem hV] with i hi hiV
  exact hEq hi hiV

/-- For a continuous family of configurations, restriction to the bonds of `X` of
the configuration and its current is continuous in the ambient product space
(Core `eq:current`, [WL] `def:dressed-loop`(iii)). The current is taken before restriction. -/
theorem PairOn.continuous_toAmbient_ofCurrent
    {N m : ℕ} [NeZero m] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    (X : Finset (Site m)) {S : Type*} [TopologicalSpace S] {U : S → Config N m}
    (hU : Continuous U) :
    Continuous fun s ↦ (PairOn.ofCurrent a hG X (U s)).toAmbient := by
  have hJ := CoreLean.continuous_current a hG hU
  refine Continuous.prodMk (continuous_pi fun b ↦ ?_) (continuous_pi fun b ↦ ?_)
  · exact Units.continuous_val.comp ((continuous_apply_apply b.1.1 b.1.2).comp hU)
  · exact (continuous_apply_apply b.1.1 b.1.2).comp hJ

/-- A holomorphic insertion is continuous at a gauge field when evaluated on the field
and its physical current ([WL] `def:dressed-loop`(iii), `eq:dressed-loop`). Membership
of the nearby pairs in the domain and in the complex manifold is assumed here.
For `eq:production-space` near the trivial field, a representative over the trivial
configuration suffices for the manifold condition. -/
theorem PairOn.HolomorphicOn.continuousAt_ofCurrent
    {N m : ℕ} [NeZero m] {G : GaugeGroup N} {X : Finset (Site m)}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {D : Set (PairOn N X)} {f : PairOn N X → B}
    (hf : PairOn.HolomorphicOn G D f) (a : ℂ) (hG : G.LieInput)
    {U : GField G m}
    (hD : ∀ᶠ V in 𝓝 U, PairOn.ofCurrent a hG X V.toConfig ∈ D ∩
      {q | q.MemComplexified G}) :
    ContinuousAt (fun V : GField G m ↦ f (PairOn.ofCurrent a hG X V.toConfig)) U := by
  exact HolomorphicOnSet.tendsto_of_tendsto hf
    (u := fun V : GField G m ↦ PairOn.ofCurrent a hG X V.toConfig)
    hD.self_of_nhds hD
    ((PairOn.continuous_toAmbient_ofCurrent a hG X GField.continuous_toConfig).tendsto U)

end CoreLean.WilsonLoop
