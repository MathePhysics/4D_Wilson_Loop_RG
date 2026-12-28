module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Rearranging the factors of finite products of measures

A finite product of measures indexed by a sigma type `Σ i, κ i` is the iterated product
`∏_i ∏_{j ∈ κ i}`: currying `(Σ i, κ i) → X` into `∀ i, κ i → X` carries the one to the other
(`MeasureTheory.measurePreserving_piCurry`).  The same holds for a product index `ι × κ`
(`MeasureTheory.measurePreserving_curry`), and the order of the two factors of an iterated product
does not matter (`MeasureTheory.measurePreserving_piComm`).

These are the finite, σ-finite counterparts of Mathlib's `Measure.infinitePi_map_piCurry` and
`Measure.infinitePi_map_curry`, which are stated for products of probability measures.

## Main definitions

* `MeasurableEquiv.piComm α β Y`: `Function.swap` as a measurable equivalence
  `(α → β → Y) ≃ᵐ (β → α → Y)`.

## Main statements

* `MeasureTheory.measurePreserving_piCurry`: `Sigma.curry` carries `∏_{(i, j)} μ i j` to
  `∏_i ∏_j μ i j`.
* `MeasureTheory.measurePreserving_curry`: `Function.curry` carries `∏_{(i, j)} μ i j` to
  `∏_i ∏_j μ i j`.
* `MeasureTheory.measurePreserving_piComm`: `Function.swap` carries `∏_a ∏_b μ a b` to
  `∏_b ∏_a μ a b`.
* `MeasureTheory.measurePreserving_castAdd_natAdd`: a product over `Fin (m + n)` is the product of
  the products over the first `m` and the last `n` indices.
* `MeasureTheory.Measure.measurePreserving_prodProdProdComm`: `(μa ⊗ μb) ⊗ (μc ⊗ μd)` is carried
  to `(μa ⊗ μc) ⊗ (μb ⊗ μd)`.
-/

@[expose] public section

open Set

namespace MeasurableEquiv

variable (α β Y : Type*) [MeasurableSpace Y]

/-- Swapping the two arguments of a function of two variables (`Function.swap`), as a measurable
equivalence. -/
def piComm : (α → β → Y) ≃ᵐ (β → α → Y) where
  toEquiv := Equiv.piComm fun _ _ ↦ Y
  measurable_toFun := measurable_pi_iff.2 fun b ↦ measurable_pi_iff.2 fun a ↦
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  measurable_invFun := measurable_pi_iff.2 fun a ↦ measurable_pi_iff.2 fun b ↦
    (measurable_pi_apply a).comp (measurable_pi_apply b)

@[simp]
theorem coe_piComm : ⇑(piComm α β Y) = Function.swap :=
  rfl

@[simp]
theorem piComm_symm : (piComm α β Y).symm = piComm β α Y :=
  rfl

end MeasurableEquiv

namespace MeasureTheory

section Sigma

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)] {X : (i : ι) → κ i → Type*}
  [∀ i j, MeasurableSpace (X i j)] (μ : (i : ι) → (j : κ i) → Measure (X i j))
  [∀ i j, SigmaFinite (μ i j)]

/-- **Uncurrying a finite product of measures**: `Sigma.uncurry` carries the iterated product
`∏_i ∏_{j ∈ κ i} μ i j` to the product over `Σ i, κ i`. -/
theorem measurePreserving_piCurry_symm :
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j)
      (Measure.pi fun p : (i : ι) × κ i ↦ μ p.1 p.2) where
  measurable := (MeasurableEquiv.piCurry X).symm.measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hs : (MeasurableEquiv.piCurry X).symm ⁻¹' univ.pi s =
        univ.pi fun i ↦ univ.pi fun j ↦ s ⟨i, j⟩ := by
      ext f
      simp [Sigma.forall, Sigma.uncurry]
    rw [MeasurableEquiv.map_apply, hs, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_sigma fun p : (i : ι) × κ i ↦ μ p.1 p.2 (s p)).symm

/-- **Currying a finite product of measures**: `Sigma.curry` carries the product over
`Σ i, κ i` of the measures `μ i j` to the iterated product `∏_i ∏_{j ∈ κ i} μ i j`. -/
theorem measurePreserving_piCurry :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi fun p : (i : ι) × κ i ↦ μ p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j) :=
  (measurePreserving_piCurry_symm μ).symm _

end Sigma

variable {ι κ Y : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Y]

/-- **Currying a finite product of measures over a product index**: `Function.curry` carries
`∏_{(i, j) ∈ ι × κ} μ i j` to `∏_i ∏_j μ i j`. -/
theorem measurePreserving_curry (μ : ι → κ → Measure Y) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ Y) (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j) := by
  have h := (measurePreserving_piCurry (X := fun _ _ ↦ Y) μ).comp
    ((measurePreserving_piCongrLeft (α := fun _ ↦ Y) (fun p : ι × κ ↦ μ p.1 p.2)
      (Equiv.sigmaEquivProd ι κ)).symm _)
  exact h

/-- **The factors of an iterated finite product of measures commute**: `Function.swap` carries
`∏_a ∏_b μ a b` to `∏_b ∏_a μ a b`. -/
theorem measurePreserving_piComm (μ : ι → κ → Measure Y) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piComm ι κ Y)
      (Measure.pi fun i ↦ Measure.pi fun j ↦ μ i j)
      (Measure.pi fun j ↦ Measure.pi fun i ↦ μ i j) := by
  have h := (measurePreserving_curry fun j i ↦ μ i j).comp
    ((measurePreserving_piCongrLeft (α := fun _ ↦ Y) (fun q : κ × ι ↦ μ q.2 q.1)
      (Equiv.prodComm ι κ)).comp ((measurePreserving_curry μ).symm _))
  exact h

/-- **Splitting a finite product of measures over `Fin (m + n)`**: `x ↦ (x ∘ castAdd, x ∘ natAdd)`
carries `∏_{i < m + n} μ i` to `(∏_{i < m} μ i) ⊗ (∏_{i < n} μ (m + i))`. -/
theorem measurePreserving_castAdd_natAdd {m n : ℕ} {X : Fin (m + n) → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun x : ∀ i, X i ↦ (fun i ↦ x (Fin.castAdd n i), fun i ↦ x (Fin.natAdd m i)))
      (Measure.pi μ)
      ((Measure.pi fun i ↦ μ (Fin.castAdd n i)).prod (Measure.pi fun i ↦ μ (Fin.natAdd m i))) := by
  have h := (measurePreserving_sumPiEquivProdPi fun i ↦ μ (finSumFinEquiv i)).comp
    ((measurePreserving_piCongrLeft μ finSumFinEquiv).symm _)
  exact h

end MeasureTheory

namespace MeasureTheory.Measure

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
  [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd]

/-- **Rearranging a product of four measures**: `((a, b), (c, d)) ↦ ((a, c), (b, d))` carries
`(μa ⊗ μb) ⊗ (μc ⊗ μd)` to `(μa ⊗ μc) ⊗ (μb ⊗ μd)`. -/
theorem measurePreserving_prodProdProdComm :
    MeasurePreserving (fun p : (α × β) × (γ × δ) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  -- `(b, (c, d)) ↦ (c, (b, d))`
  have hmid : MeasurePreserving (fun q : β × (γ × δ) ↦ (q.2.1, (q.1, q.2.2)))
      (μb.prod (μc.prod μd)) (μc.prod (μb.prod μd)) :=
    (measurePreserving_prodAssoc μc μb μd).comp
      ((measurePreserving_swap.prod (MeasurePreserving.id μd)).comp
        ((measurePreserving_prodAssoc μb μc μd).symm _))
  have h := ((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm _).comp
    (((MeasurePreserving.id μa).prod hmid).comp (measurePreserving_prodAssoc μa μb (μc.prod μd)))
  exact h

end MeasureTheory.Measure
