module

public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Compactness.Compact

/-!
# Continuity on a set from a closed graph

Mathlib proves that a function into a compact space with a closed graph is continuous
(`continuous_of_isClosed_graph`).  This file gives two forms on a set `s`, for a closed relation
`R ⊆ X × Y` with `Y` compact.  If a continuous observable `φ` of `Y` is constant on the fibre of
`R` over every point `x` of `s`, then its value on the fibre is a continuous function of `x ∈ s`:
the fibres may have many points, as the orbit of the minimisers of a gauge invariant action, when
the observable does not see the difference.  In particular, if over every `x ∈ s` the value `f x`
is the only point `y` with `(x, y) ∈ R`, then `f` is continuous on `s`.  This is the usual argument
for the continuity of a unique minimiser or critical point in its data: the limit points of the
values satisfy the closed condition, so they are the value.  Its measurable twin is
`measurable_of_unique_mem_measurableSet` (`ForMathlib/MeasureTheory/BorelGraph.lean`).

## Main statements

* `IsClosed.continuousOn_of_forall_mem_eq`: an observable constant on the fibres of a
  closed relation into a compact space is continuous.
* `continuousOn_of_unique_mem_isClosed`: a function into a compact space whose values over `s` are
  the only points of the fibres of a closed set is continuous on `s`.

## Implementation notes

In the language of set-valued maps, the fibres `x ↦ {y | (x, y) ∈ R}` of a closed relation into a
compact space form an upper hemicontinuous map (Mathlib's `UpperHemicontinuousOn`), and so do their
images under `φ`; where these are the singletons `{f x}`, upper hemicontinuity is the continuity of
`f` (`upperHemicontinuousOn_singleton_iff`).  This closed graph theorem for set-valued maps, the
last step of Berge's maximum theorem, is the general form of the two statements.  They are proved
here directly from the preimages of closed sets.
-/

@[expose] public section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace Y]

/-- **An observable constant on the fibres of a closed relation into a compact space is
continuous**: if `R ⊆ X × Y` is closed, `Y` is compact, `φ` is continuous on `Y`, and over every
`x ∈ s` the fibre of `R` is nonempty and `φ` takes only the value `f x` on it, then `f` is
continuous on `s`.  The preimage under `f` of a closed set `t` is, on `s`, the closed set of the
points whose fibre meets `φ ⁻¹' t` (Mathlib's `IsClosed.relPreimage_of_isCompact`).  No separation
of `X`, `Y` or `Z` is needed. -/
theorem IsClosed.continuousOn_of_forall_mem_eq {R : SetRel X Y} (hR : IsClosed R)
    {φ : Y → Z} (hφ : Continuous φ) {f : X → Z} {s : Set X} (hs : s ⊆ R.dom)
    (h : ∀ x ∈ s, ∀ y, (x, y) ∈ R → φ y = f x) : ContinuousOn f s := by
  refine continuousOn_iff_isClosed.2 fun t ht ↦
    ⟨R.preimage (φ ⁻¹' t), hR.relPreimage_of_isCompact (ht.preimage hφ).isCompact, ?_⟩
  ext x
  refine and_congr_left fun hx ↦ ⟨fun hfx ↦ ?_, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
  · obtain ⟨y, hxy⟩ := hs hx
    exact ⟨y, by rwa [Set.mem_preimage, h x hx y hxy], hxy⟩
  · rwa [Set.mem_preimage, h x hx y hxy] at hy

/-- **A function into a compact space is continuous on a set over which its values are the only
points of the fibres of a closed set**: if `C ⊆ X × Y` is closed, `(x, f x) ∈ C` for `x ∈ s`, and
`(x, y) ∈ C` with `x ∈ s` forces `y = f x`, then `f` is continuous on `s`.  This is
`IsClosed.continuousOn_of_forall_mem_eq` for the observable `φ = id`.  The measurable
twin, for standard Borel spaces, is `measurable_of_unique_mem_measurableSet`. -/
theorem continuousOn_of_unique_mem_isClosed {f : X → Y} {s : Set X} {C : Set (X × Y)}
    (hC : IsClosed C) (hf : ∀ x ∈ s, (x, f x) ∈ C)
    (huniq : ∀ x ∈ s, ∀ y, (x, y) ∈ C → y = f x) : ContinuousOn f s :=
  IsClosed.continuousOn_of_forall_mem_eq (R := C) hC continuous_id
    (fun x hx ↦ ⟨f x, hf x hx⟩) huniq
