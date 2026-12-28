module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Covering.Group
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Finite quotient covers and compactness

## Main statements

* `IsQuotientCoveringMap.isProperMap_of_finite`: a quotient cover by a finite group is proper.
* `IsCoveringMap.finite_ker_of_finite_fundamentalGroup`: the kernel of a surjective covering
  homomorphism from a path connected group is finite when the fundamental group is finite.

## Implementation notes

Monodromy gives a surjection onto the opposite of the kernel. The saturation of a closed set
is a finite union of translates, so the quotient map is closed and has compact fibres.
-/

@[expose] public section

open Set Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A composite of separated maps is separated if the first map is continuous. -/
theorem IsSeparatedMap.comp {Y : Sort*} {f : E → X} {g : X → Y}
    (hg : IsSeparatedMap g) (hf : IsSeparatedMap f) (hc : Continuous f) :
    IsSeparatedMap (g ∘ f) := by
  intro x y he hne
  by_cases h : f x = f y
  · exact hf x y h hne
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := hg _ _ he h
  exact ⟨_, _, hU.preimage hc, hV.preimage hc, hx, hy, hd.preimage _⟩

/-- A covering of a Hausdorff space is Hausdorff. -/
theorem IsCoveringMap.t2Space [T2Space X] {p : E → X} (hp : IsCoveringMap p) : T2Space E :=
  (t2space_iff_isSeparatedMap ()).mpr
    ((T2Space.isSeparatedMap fun _ : X ↦ ()).comp hp.isSeparatedMap hp.continuous)

/-- A quotient covering by a finite group is proper. -/
theorem IsQuotientCoveringMap.isProperMap_of_finite {D : Type*} [Group D] [Finite D]
    [MulAction D E] {p : E → X} (hp : IsQuotientCoveringMap p D) : IsProperMap p := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp.continuous, ?_, ?_⟩
  · intro s hs
    rw [← hp.toIsQuotientMap.isClosed_preimage]
    have he : p ⁻¹' (p '' s) = ⋃ g : D, (g • ·) ⁻¹' s := by
      ext x
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp he
        exact ⟨g, hy⟩
      · rintro ⟨g, hg⟩
        exact ⟨g • x, hg, hp.map_smul g⟩
    rw [he]
    have := hp.toContinuousConstSMul
    exact isClosed_iUnion_of_finite fun g ↦ hs.preimage (continuous_const_smul g)
  · intro x
    obtain ⟨e, he⟩ := hp.surjective x
    exact (Set.finite_coe_iff.mp (Finite.of_equiv D (hp.fiberEquivGroup
      (⟨e, he⟩ : p ⁻¹' {x})).symm)).isCompact

variable [Group E] [Group X] [IsTopologicalGroup E] {p : E →* X}

/-- A surjective covering homomorphism is a quotient covering for the action of its kernel
by left multiplication. -/
theorem IsCoveringMap.isQuotientCoveringMap_ker (hp : IsCoveringMap p)
    (hs : Function.Surjective p) : IsQuotientCoveringMap p p.ker :=
  (hp.isQuotientMap hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hp.isDiscrete_ker

/-- The kernel is a quotient, up to taking opposites, of the fundamental group of the base.
Thus path connectedness upstairs suffices to transfer finiteness. -/
theorem IsCoveringMap.finite_ker_of_finite_fundamentalGroup [PathConnectedSpace E]
    [Finite (FundamentalGroup X 1)] (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    Finite p.ker := by
  have hq := hp.isQuotientCoveringMap_ker hs
  have := Finite.of_surjective _ (hq.fundamentalGroupToMulOpposite_surjective
    (⟨1, map_one p⟩ : p ⁻¹' {1}))
  exact Finite.of_equiv _ MulOpposite.opEquiv.symm

/-- A surjective covering homomorphism with finite kernel is proper. -/
theorem IsCoveringMap.isProperMap_of_finite_ker [Finite p.ker] (hp : IsCoveringMap p)
    (hs : Function.Surjective p) : IsProperMap p :=
  (hp.isQuotientCoveringMap_ker hs).isProperMap_of_finite
