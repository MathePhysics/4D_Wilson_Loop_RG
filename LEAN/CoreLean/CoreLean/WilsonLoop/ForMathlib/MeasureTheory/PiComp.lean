module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplit
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Finite products of measures: parts of the variables, and products of pairs

Three facts on `MeasureTheory.Measure.pi` which Mathlib has in special cases.

## Main definitions

* `MeasurableEquiv.piProd A B`: the points of `∏ i, A i × B i` are the pairs of a point of
  `∏ i, A i` and a point of `∏ i, B i`.
* `MeasurableEquiv.piSplit X h`: the points of `∏ i, X i`, read along two maps `e₁`, `e₂` whose
  ranges cut the indices in two.

## Main statements

* `MeasureTheory.measurePreserving_pi_comp`: for probability measures, the variables of a product
  read along an injective map `e : κ → ι` of the indices are independent with their laws.
* `MeasureTheory.measurePreserving_piProd`: `MeasurableEquiv.piProd` carries the product of the
  measures `μ i ⊗ ν i` to the product of the two product measures.
* `MeasureTheory.measurePreserving_piSplit`: `MeasurableEquiv.piSplit` carries the product measure
  to the product of the product measures of the two parts.

## Implementation notes

Mathlib candidates, for `Mathlib/MeasureTheory/Constructions/Pi.lean`.  Mathlib has the first for a
bijection (`measurePreserving_piCongrLeft`) and one variable (`measurePreserving_eval`), the second
for families which do not depend on the index (`measurePreserving_arrowProdEquivProdArrow`), and the
third for a predicate and its negation (`measurePreserving_piEquivPiSubtypeProd`).
`MeasurableEquiv.piSplit` takes the two maps, and not an equivalence `κ₁ ⊕ κ₂ ≃ ι`, so that the
families `X (e₁ a)` and `X (e₂ b)` are read off without unfolding an equivalence; for a family which
does not depend on the index it is `MeasurableEquiv.piSumSplit`
(`MeasurableEquiv.piSplit_eq_piSumSplit`).  `MeasurableEquiv.piProd` is the measurable form of
`Equiv.arrowProdEquivProdArrow`, whose families may depend on the index.
-/

@[expose] public section

open Function Set

variable {ι κ : Type*}

/-- **The points of `∏ i, A i × B i`** are the pairs of a point of `∏ i, A i` and a point of
`∏ i, B i`. -/
def MeasurableEquiv.piProd (A B : ι → Type*) [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] : (∀ i, A i × B i) ≃ᵐ (∀ i, A i) × ∀ i, B i where
  toEquiv := Equiv.arrowProdEquivProdArrow ι A B
  measurable_toFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop
  measurable_invFun := by
    dsimp [Equiv.arrowProdEquivProdArrow]
    fun_prop

@[simp]
theorem MeasurableEquiv.piProd_apply {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] (x : ∀ i, A i × B i) :
    piProd A B x = (fun i ↦ (x i).1, fun i ↦ (x i).2) :=
  rfl

@[simp]
theorem MeasurableEquiv.piProd_symm_apply {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] (y : (∀ i, A i) × ∀ i, B i) :
    (piProd A B).symm y = fun i ↦ (y.1 i, y.2 i) :=
  rfl

/-- **The points of `∏ i, X i` read along two maps of the indices** `e₁`, `e₂`, whose ranges cut the
indices in two. -/
noncomputable def MeasurableEquiv.piSplit {κ₁ κ₂ : Type*} (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] {e₁ : κ₁ → ι} {e₂ : κ₂ → ι} (h : Bijective (Sum.elim e₁ e₂)) :
    (∀ i, X i) ≃ᵐ (∀ a, X (e₁ a)) × ∀ b, X (e₂ b) :=
  (piCongrLeft X (Equiv.ofBijective _ h)).symm.trans
    (sumPiEquivProdPi fun i ↦ X (Sum.elim e₁ e₂ i))

@[simp]
theorem MeasurableEquiv.piSplit_apply {κ₁ κ₂ : Type*} (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] {e₁ : κ₁ → ι} {e₂ : κ₂ → ι} (h : Bijective (Sum.elim e₁ e₂))
    (x : ∀ i, X i) : piSplit X h x = (fun a ↦ x (e₁ a), fun b ↦ x (e₂ b)) :=
  rfl

/-- For a family which does not depend on the index, `MeasurableEquiv.piSplit` is
`MeasurableEquiv.piSumSplit` along the equivalence which the two maps give. -/
theorem MeasurableEquiv.piSplit_eq_piSumSplit {κ₁ κ₂ α : Type*} [MeasurableSpace α] {e₁ : κ₁ → ι}
    {e₂ : κ₂ → ι} (h : Bijective (Sum.elim e₁ e₂)) :
    piSplit (fun _ ↦ α) h = piSumSplit (Equiv.ofBijective _ h) α :=
  rfl

namespace MeasureTheory

variable [Fintype ι]

/-- **The product of the measures `μ i ⊗ ν i`** is the product of the two product measures. -/
theorem measurePreserving_piProd {A B : ι → Type*} [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSpace (B i)] (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (MeasurableEquiv.piProd A B) (Measure.pi fun i ↦ (μ i).prod (ν i))
      ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine MeasurePreserving.symm (MeasurableEquiv.piProd A B).symm
    ⟨(MeasurableEquiv.piProd A B).symm.measurable, (Measure.pi_eq_generateFrom
      (μ := fun i ↦ (μ i).prod (ν i))
      (C := fun _ ↦ image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t})
      (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
      (fun i ↦ (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) ?_).symm⟩
  intro u hu
  choose s hs t ht hst using hu
  obtain rfl : (fun i ↦ s i ×ˢ t i) = u := funext hst
  have hpre : (MeasurableEquiv.piProd A B).symm ⁻¹' univ.pi (fun i ↦ s i ×ˢ t i) =
      univ.pi s ×ˢ univ.pi t := by
    ext y
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩
  rw [MeasurableEquiv.map_apply, hpre]
  simp [Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

/-- **A part of the variables of a product of probability measures**: the variables read along an
injective map `e` of the indices are independent, with their laws. -/
theorem measurePreserving_pi_comp [Fintype κ] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] {e : κ → ι} (he : Injective e) :
    MeasurePreserving (fun (x : ∀ i, X i) k ↦ x (e k)) (Measure.pi μ)
      (Measure.pi fun k ↦ μ (e k)) := by
  classical
  let p : ι → Prop := fun i ↦ ∃ k, e k = i
  have h₁ : MeasurePreserving (fun (x : ∀ i, X i) (i : Subtype p) ↦ x i) (Measure.pi μ)
      (Measure.pi fun i : Subtype p ↦ μ i) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd μ p)
  exact (measurePreserving_piCongrLeft (α := fun i : Subtype p ↦ X i) (fun i : Subtype p ↦ μ i)
    (Equiv.ofInjective e he)).symm.comp h₁

/-- **The splitting of a product measure** along two maps of the indices whose ranges cut the
indices in two. -/
theorem measurePreserving_piSplit {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] {e₁ : κ₁ → ι}
    {e₂ : κ₂ → ι} (h : Bijective (Sum.elim e₁ e₂)) :
    MeasurePreserving (MeasurableEquiv.piSplit X h) (Measure.pi μ)
      ((Measure.pi fun a ↦ μ (e₁ a)).prod (Measure.pi fun b ↦ μ (e₂ b))) :=
  (measurePreserving_sumPiEquivProdPi fun i ↦ μ (Sum.elim e₁ e₂ i)).comp
    (measurePreserving_piCongrLeft μ (Equiv.ofBijective _ h)).symm

end MeasureTheory
