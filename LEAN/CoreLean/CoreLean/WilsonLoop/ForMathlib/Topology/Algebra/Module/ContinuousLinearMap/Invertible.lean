module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Invertible continuous linear endomorphisms are the units

A continuous linear map `f : M →L[R] M` is invertible in the sense of
`ContinuousLinearMap.IsInvertible` (the forward map of a continuous linear equivalence) if and only
if it is a unit of the monoid `M →L[R] M`, whose product is the composition.  This lets the
invertibility of an endomorphism be obtained from the theory of units, e.g. from the units of a
complete normed ring (`Units.oneSub`, the series of Neumann).

## Main statements

* `ContinuousLinearMap.isInvertible_iff_isUnit`, with `ContinuousLinearMap.IsInvertible.isUnit` and
  `IsUnit.isInvertible`.
* `ContinuousLinearEquiv.val_toUnit`, `ContinuousLinearEquiv.val_inv_toUnit`: the unit
  `ContinuousLinearEquiv.toUnit e` and its inverse are `e` and `e.symm`.
* `ContinuousLinearMap.isInvertible_prodMap_iff`: **a product map `f × g` is invertible iff `f`
  and `g` are**, with `ContinuousLinearMap.IsInvertible.prodMap`,
  `ContinuousLinearMap.IsInvertible.of_prodMap_left` and `…of_prodMap_right`.
-/

@[expose] public section

namespace ContinuousLinearEquiv

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

@[simp]
theorem val_toUnit (e : M ≃L[R] M) : (e.toUnit : M →L[R] M) = e :=
  rfl

@[simp]
theorem val_inv_toUnit (e : M ≃L[R] M) : (↑e.toUnit⁻¹ : M →L[R] M) = e.symm :=
  rfl

end ContinuousLinearEquiv

namespace ContinuousLinearMap

variable {R M : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]

/-- A continuous linear endomorphism is invertible if and only if it is a unit of the monoid of
continuous linear endomorphisms. -/
theorem isInvertible_iff_isUnit {f : M →L[R] M} : f.IsInvertible ↔ IsUnit f := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.toUnit, rfl⟩
  · rintro ⟨u, rfl⟩
    exact .of_inverse u.mul_inv u.inv_mul

alias ⟨IsInvertible.isUnit, _root_.IsUnit.isInvertible⟩ := isInvertible_iff_isUnit

section Prod

variable {M₂ N₁ N₂ : Type*} [TopologicalSpace M₂] [AddCommMonoid M₂] [Module R M₂]
  [TopologicalSpace N₁] [AddCommMonoid N₁] [Module R N₁] [TopologicalSpace N₂] [AddCommMonoid N₂]
  [Module R N₂] {f : M →L[R] N₁} {g : M₂ →L[R] N₂}

/-- **The product of two invertible maps is invertible**: `f × g` is the forward map of
`ContinuousLinearEquiv.prodCongr`. -/
theorem IsInvertible.prodMap (hf : f.IsInvertible) (hg : g.IsInvertible) :
    (f.prodMap g).IsInvertible := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  exact ⟨e.prodCongr e', rfl⟩

/-- **The first factor of an invertible product map is invertible**: its inverse is
`fst ∘ (f × g)⁻¹ ∘ inl`. -/
theorem IsInvertible.of_prodMap_left (h : (f.prodMap g).IsInvertible) : f.IsInvertible := by
  obtain ⟨e, he⟩ := h
  have key (p : M × M₂) : e p = (f p.1, g p.2) := DFunLike.congr_fun he p
  refine ⟨.equivOfInverse f (fst R M M₂ ∘L e.symm.toContinuousLinearMap ∘L inl R N₁ N₂)
    (fun x ↦ ?_) (fun y ↦ ?_), rfl⟩
  · simp [e.symm_apply_eq.2 (by simp [key] : (f x, (0 : N₂)) = e (x, 0))]
  · simpa [key] using congrArg Prod.fst (e.apply_symm_apply (y, 0))

/-- **The second factor of an invertible product map is invertible**: `g × f` is `f × g` up to
the swaps of the factors. -/
theorem IsInvertible.of_prodMap_right (h : (f.prodMap g).IsInvertible) : g.IsInvertible := by
  refine IsInvertible.of_prodMap_left (g := f) ?_
  obtain ⟨e, he⟩ := h
  have key (p : M × M₂) : e p = (f p.1, g p.2) := DFunLike.congr_fun he p
  refine ⟨(ContinuousLinearEquiv.prodComm R M₂ M).trans
    (e.trans (ContinuousLinearEquiv.prodComm R N₁ N₂)), ?_⟩
  ext p <;> simp [key]

/-- **A product map `f × g` is invertible if and only if `f` and `g` are.** -/
@[simp]
theorem isInvertible_prodMap_iff : (f.prodMap g).IsInvertible ↔ f.IsInvertible ∧ g.IsInvertible :=
  ⟨fun h ↦ ⟨h.of_prodMap_left, h.of_prodMap_right⟩, fun h ↦ h.1.prodMap h.2⟩

end Prod

end ContinuousLinearMap
