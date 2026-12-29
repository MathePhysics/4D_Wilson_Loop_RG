module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Regrouping a finite product of measures along a map of the index sets

A map `f : ι → κ` of finite types cuts the variables of a product `∏ i, X i` into groups, one for
each `k : κ`, the variables with the indices in the fibre `f ⁻¹ {k}`.  The regrouping
`(∀ i, X i) ≃ᵐ ∀ k, ∀ i : {i // f i = k}, X i` carries the product measure to the product over `k`
of the products over the fibres.

It is stated for an equivalence `e : (Σ k, J k) ≃ ι`, that is for any cut of `ι` into groups `J k`,
and specialised to the fibres of a map with values in a subtype
(`Equiv.sigmaSubtypeFiberEquiv`).  The latter is the form in which a term of a density reads its
fields: each field is assigned to a connected component of the region of large fields, the
components being the members of a `Finset` (Core, `def:density`(iv)).

## Main definitions

* `MeasurableEquiv.piRegroup X e`: the regrouping along `e : (Σ k, J k) ≃ ι`.
* `MeasurableEquiv.piFiber X f p h`: the regrouping along the fibres of `f : ι → κ`, whose values
  satisfy `p`.

## Main statements

* `MeasureTheory.measurePreserving_piRegroup`, `MeasureTheory.measurePreserving_piFiber`: they
  carry the product measure to the iterated product measure.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/Pi.lean`.  Mathlib has the regrouping
along the fibres of a map as an equivalence of types (`Equiv.piCongrFiberwise`), but neither as a
measurable equivalence nor with the product measures.  It also has the two steps, the reindexing
`MeasurableEquiv.piCongrLeft` with `measurePreserving_piCongrLeft`, and the currying
`MeasurableEquiv.piCurry`; that the latter preserves the finite product measures is
`MeasureTheory.measurePreserving_piCurry` of `ForMathlib/MeasureTheory/ProductPi.lean`.

`MeasurableEquiv.piFiber` takes the predicate `p` and the proof `h` that `f` takes its values where
`p` holds, and groups over `Subtype p`, not over `κ`: the fibres over the other `k` are empty and
would only add trivial factors, and in the application the product is over the members of a
`Finset` of a larger type.  With `p := fun _ ↦ True` nothing is lost, and a map into `Subtype p`
would give the fibres `{i // f i = k}` as equations in the subtype, which are less convenient.
-/

@[expose] public section

open MeasureTheory

variable {ι κ : Type*} (X : ι → Type*) [∀ i, MeasurableSpace (X i)]

namespace MeasurableEquiv

section Regroup

variable {J : κ → Type*} (e : (Σ k, J k) ≃ ι)

/-- **Regrouping the variables of a product**: for a cut `e : (Σ k, J k) ≃ ι` of the indices into
the groups `J k`, the points of `∏ i, X i` are the families of the points of the products over the
groups. -/
def piRegroup : (∀ i, X i) ≃ᵐ ∀ k, ∀ j : J k, X (e ⟨k, j⟩) :=
  (piCongrLeft X e).symm.trans (piCurry fun k j ↦ X (e ⟨k, j⟩))

@[simp]
theorem piRegroup_apply (x : ∀ i, X i) (k : κ) (j : J k) : piRegroup X e x k j = x (e ⟨k, j⟩) :=
  rfl

@[simp]
theorem piRegroup_symm_apply (y : ∀ k, ∀ j : J k, X (e ⟨k, j⟩)) (k : κ) (j : J k) :
    (piRegroup X e).symm y (e ⟨k, j⟩) = y k j :=
  congrFun (congrFun ((piRegroup X e).apply_symm_apply y) k) j

end Regroup

section Fiber

variable (f : ι → κ) (p : κ → Prop) (h : ∀ i, p (f i))

/-- **Regrouping the variables of a product along the fibres of a map** `f : ι → κ` whose values
satisfy `p`: the points of `∏ i, X i` are the families, over the `k` with `p k`, of the points of
the products over the fibres `{i // f i = k}`. -/
def piFiber : (∀ i, X i) ≃ᵐ ∀ k : Subtype p, ∀ i : {i // f i = k}, X i :=
  piRegroup X (Equiv.sigmaSubtypeFiberEquiv f p h)

@[simp]
theorem piFiber_apply (x : ∀ i, X i) (k : Subtype p) (i : {i // f i = k}) :
    piFiber X f p h x k i = x i :=
  rfl

@[simp]
theorem piFiber_symm_apply (y : ∀ k : Subtype p, ∀ i : {i // f i = k}, X i) (i : ι) :
    (piFiber X f p h).symm y i = y ⟨f i, h i⟩ ⟨i, rfl⟩ :=
  piRegroup_symm_apply X (Equiv.sigmaSubtypeFiberEquiv f p h) y ⟨f i, h i⟩ ⟨i, rfl⟩

end Fiber

end MeasurableEquiv

namespace MeasureTheory

variable {X} [Fintype ι] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]

/-- **Regrouping preserves the product measure**: it carries `∏ i, μ i` to the product over the
groups of the products within the groups. -/
theorem measurePreserving_piRegroup [Fintype κ] {J : κ → Type*} [∀ k, Fintype (J k)]
    (e : (Σ k, J k) ≃ ι) :
    MeasurePreserving (MeasurableEquiv.piRegroup X e) (Measure.pi μ)
      (Measure.pi fun k ↦ Measure.pi fun j : J k ↦ μ (e ⟨k, j⟩)) :=
  (measurePreserving_piCurry fun k j ↦ μ (e ⟨k, j⟩)).comp (measurePreserving_piCongrLeft μ e).symm

/-- **Regrouping along the fibres of a map preserves the product measure**: it carries `∏ i, μ i`
to the product over the values `k` of the products over the fibres `{i // f i = k}`. -/
theorem measurePreserving_piFiber (f : ι → κ) (p : κ → Prop) [Fintype (Subtype p)]
    [∀ k : Subtype p, Fintype {i // f i = k}] (h : ∀ i, p (f i)) :
    MeasurePreserving (MeasurableEquiv.piFiber X f p h) (Measure.pi μ)
      (Measure.pi fun k : Subtype p ↦ Measure.pi fun i : {i // f i = k} ↦ μ i) :=
  measurePreserving_piRegroup μ (Equiv.sigmaSubtypeFiberEquiv f p h)

end MeasureTheory
