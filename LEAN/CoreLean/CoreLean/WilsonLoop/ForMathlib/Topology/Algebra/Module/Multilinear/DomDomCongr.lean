module

public import Mathlib.Topology.Algebra.Module.Multilinear.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Relabelling the variables of a continuous multilinear map of a family of spaces

For a continuous multilinear map `f` of variables `x i ∈ M₁ i`, `i : ι`, and a bijection
`e : ι ≃ ι'`, the map `y ↦ f (fun i ↦ y (e i))` is continuous multilinear in the variables
`y i' ∈ M₁ (e.symm i')`, `i' : ι'`.  This is the dependent version of
`ContinuousMultilinearMap.domDomCongr`, and the continuous version of
`MultilinearMap.domDomCongrLinearEquiv'`.

## Main definitions

* `ContinuousMultilinearMap.domDomCongr'`: the relabelled map.

## Implementation notes

The underlying multilinear map is Mathlib's `MultilinearMap.domDomCongrLinearEquiv'`; continuity
follows from that of `f` and of `Homeomorph.piCongrLeft`.  A Mathlib candidate, next to
`ContinuousMultilinearMap.domDomCongr` in `Mathlib/Topology/Algebra/Module/Multilinear/Basic.lean`.
-/

@[expose] public section

namespace ContinuousMultilinearMap

variable {R ι ι' : Type*} [Semiring R] {M₁ : ι → Type*} {M₂ : Type*}
  [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)] [∀ i, TopologicalSpace (M₁ i)]
  [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]

/-- **Relabelling the variables of a continuous multilinear map of a family of spaces** along a
bijection `e : ι ≃ ι'`: the map `y ↦ f (fun i ↦ y (e i))` of the variables
`y i' ∈ M₁ (e.symm i')`.  The dependent version of `ContinuousMultilinearMap.domDomCongr`. -/
@[simps toMultilinearMap, simps! apply]
def domDomCongr' (e : ι ≃ ι') (f : ContinuousMultilinearMap R M₁ M₂) :
    ContinuousMultilinearMap R (fun i' ↦ M₁ (e.symm i')) M₂ where
  toMultilinearMap := MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id R) M₁ M₂ e
    f.toMultilinearMap
  cont := f.cont.comp (Homeomorph.piCongrLeft (Y := M₁) e.symm).continuous

/-- The relabelled map at the relabelled variables is the map at the variables. -/
@[simp]
theorem domDomCongr'_apply_comp_symm (e : ι ≃ ι') (f : ContinuousMultilinearMap R M₁ M₂)
    (x : ∀ i, M₁ i) : (f.domDomCongr' e fun i' ↦ x (e.symm i')) = f x :=
  congrArg f ((Equiv.piCongrLeft' M₁ e).symm_apply_apply x)

end ContinuousMultilinearMap
