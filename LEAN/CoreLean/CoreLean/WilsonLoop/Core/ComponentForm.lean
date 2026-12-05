import CoreLean.WilsonLoop.Core.DensityExpansion
import CoreLean.WilsonLoop.Core.LinearSize

/-!
# The product of the measures of a term over the components of its region of large fields

In a term of a density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`(iv)) the measure `τ` of the fields of the label is the product of the Haar measure of
the field `V_n` on the bonds with an end in `Ω_n` and of positive measures `τ_X` on the fields of
the label in the connected components `X` of the region `Z_n` of large fields; the map to `V_n` is
the identity on the first field and sends the fields in `X` to `V_n` on the bonds which meet `X`
and have no end in `Ω_n`.  The locality (L) of `def:local-density` compares the measures `τ_X` of
two terms ("the same measures on the same fields"), so the component measures are **data**: a
`DensityTerm.ComponentForm`.

## Main definitions

* `CoreLean.WilsonLoop.Label.largeComponents`: the connected components of the region `Z_n` of
  large fields, as unions of cubes of `π_n`.
* `CoreLean.WilsonLoop.DensityTerm.componentBonds`: the bonds of `T^{(n)}` which meet a union `X`
  of cubes and are not Haar distributed (they have no end in `Ω_n`, or meet a relic region of the
  scale `n`).
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm`: the product structure of `def:density`(iv) over
  the components of `Z_n`.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.SameOn`: two component forms have the same
  measure on the same fields at a component, up to a measure-preserving equivalence of the fields
  which commutes with the map to `V_n` on the bonds of the component (`def:local-density`(L)).

## Main results

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.hasLocalFormOffRelics`: a term with a component
  form is in local form off the relic regions.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.ofOrdZero`: the component form of a term of the
  order `0` with the Haar measure `dU` (no components, every bond a Haar bond,
  `DensityTerm.haarBonds_of_ord_zero`).

## Implementation notes

* As in `DensityTerm.HasLocalFormOffRelics` (ledger #79, tentative), the Haar factor is on the
  bonds with an end in `Ω_n` which meet no relic region of the scale `n` (`DensityTerm.haarBonds`);
  the bonds of a relic region of the scale `n`, which lies in `Z_n`, belong to its component.
* The measures `τ_X` are σ-finite, the hypothesis under which Mathlib defines their product
  (`MeasureTheory.Measure.pi`); the Core says "positive measures".  The measure of the term itself
  is only s-finite (`ExpansionTerm`).
* The fields of the components are a type family of each term, so "the same measures on the
  same fields" of two terms is a measure-preserving equivalence of the fields of the component
  which commutes with the map to `V_n` on its bonds (`ComponentForm.SameOn`), not an equality of
  types.
* The relic terms, by which the Core's `τ_X` may depend on the background, are factors of the
  integrand (`Core/DensityExpansion.lean`), so the `τ_X` here are free of the background.
-/

open MeasureTheory Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- **The connected components of the region `Z_n` of large fields** (Core, `def:density`(iv)), as
unions of cubes of `π_n`. -/
def largeComponents : Finset (Finset (C.pi n ℓ.ord_le).Idx) :=
  Cubes.components (ℓ.largeCubes n ℓ.ord_le)

variable {ℓ}

/-- A component of `Z_n` is a connected union of cubes. -/
theorem isConn_of_mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) : Cubes.IsConn X :=
  Cubes.isConn_of_mem_components hX

/-- A component of `Z_n` lies in `Z_n`. -/
theorem unionSites_subset_Z_of_mem_largeComponents {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : X ∈ ℓ.largeComponents) : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.Z n := by
  obtain ⟨c, -, rfl⟩ := Cubes.mem_components.1 hX
  exact (CubeGrid.unionSites_mono (Cubes.component_subset _ c)).trans
    (ℓ.unionSites_largeCubes_subset _ _)

/-- Without large fields at the order `n` there are no components. -/
theorem largeComponents_eq_empty_of_Z_eq_empty (h : ℓ.Z n = ∅) : ℓ.largeComponents = ∅ := by
  have hc : ℓ.largeCubes n ℓ.ord_le = ∅ := by
    refine eq_empty_of_forall_notMem fun c hc ↦ ?_
    have := ℓ.mem_largeCubes.1 hc
    rw [h] at this
    exact notMem_empty _ (this ((C.pi n ℓ.ord_le).centre_mem_sites c))
  rw [largeComponents, hc]
  ext Y
  simp [Cubes.mem_components]

end Label

namespace DensityTerm

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : DensityTerm C G n)

/-- **The bonds of a component** (Core, `def:density`(iv)): the bonds of `T^{(n)}` which meet the
union `X` of cubes of `π_n` and are not among the Haar distributed bonds `haarBonds` (ledger #79):
those which have no end in `Ω_n`, and those which meet a relic region of the scale `n`. -/
def componentBonds (X : Finset (C.pi n t.label.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n t.label.ord_le ((C.pi n t.label.ord_le).unionSites X) \ t.haarBonds

theorem componentBonds_disjoint_haarBonds (X : Finset (C.pi n t.label.ord_le).Idx) :
    Disjoint (t.componentBonds X) t.haarBonds :=
  sdiff_disjoint

/-- At the order `0` every bond is a Haar bond: `Ω₀ = 𝕋` and there are no relic regions. -/
theorem haarBonds_of_ord_zero (t : DensityTerm C G 0) : t.haarBonds = univ := by
  rw [haarBonds_eq_innerBonds _ fun r hr ↦ absurd hr (by simp)]
  ext b
  simp [innerBonds, t.label.Ω_zero]

variable [CompactSpace G.carrier]

/-- **The product structure of the measure of a term over the components of `Z_n`** (Core,
`def:density`(iv); ledger #81): for every component `X` of `Z_n` a type of fields with a σ-finite
measure `τ_X`; a measurable equivalence of the fields of the term with the pairs of a field on the
Haar bonds and of a family of fields of the components, carrying the measure of the term to the
product of the Haar measures and of the measures `τ_X`; and the map to `V_n` is the identity on
the Haar bonds and, on the bonds of a component `X`, a function of the fields of `X` alone. -/
structure ComponentForm where
  /-- The fields of the label in the component `X`. -/
  Φ : Finset (C.pi n t.label.ord_le).Idx → Type
  /-- The σ-algebras of the fields of the components. -/
  [measurableSpace : ∀ X, MeasurableSpace (Φ X)]
  /-- The measure `τ_X` on the fields of the component `X`. -/
  τ : ∀ X, Measure (Φ X)
  [sigmaFinite : ∀ X, SigmaFinite (τ X)]
  /-- The splitting of the fields of the term. -/
  split : t.Field ≃ᵐ (t.haarBonds → G.carrier) × ((X : t.label.largeComponents) → Φ X)
  /-- The splitting carries the measure of the term to the product measure. -/
  measurePreserving_split : MeasurePreserving split t.measure
    ((Measure.pi fun _ ↦ haar G).prod (Measure.pi fun X : t.label.largeComponents ↦ τ X))
  /-- The field `V_n` off the Haar bonds as a function of the fields of the components. -/
  rest : ((X : t.label.largeComponents) → Φ X) → GField G (C.cellNum n)
  measurable_rest : Measurable rest
  /-- The map to `V_n` is the identity on the Haar bonds and `rest` off them. -/
  toBlock_eq : ∀ x, t.toBlock x = GField.glue t.haarBonds (split x).1 (rest (split x).2)
  /-- On the bonds of a component `X`, `V_n` is a function of the fields of `X` alone. -/
  rest_congr : ∀ (X : t.label.largeComponents) (φ φ' : (X : t.label.largeComponents) → Φ X),
    φ X = φ' X → ∀ b ∈ t.componentBonds X, rest φ b.1 b.2 = rest φ' b.1 b.2

attribute [instance] ComponentForm.measurableSpace ComponentForm.sigmaFinite

namespace ComponentForm

variable {t} (f : t.ComponentForm)

/-- On the Haar bonds the block field is the first component of the splitting. -/
theorem restrict_toBlock (x : t.Field) :
    GField.restrict t.haarBonds (t.toBlock x) = (f.split x).1 := by
  rw [f.toBlock_eq, GField.restrict_glue]

/-- On the bonds of a component `X` the block field depends on the fields of `X` only. -/
theorem toBlock_eq_of_mem_componentBonds {x y : t.Field} (X : t.label.largeComponents)
    (hxy : (f.split x).2 X = (f.split y).2 X) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ t.componentBonds X) : t.toBlock x b.1 b.2 = t.toBlock y b.1 b.2 := by
  have hb' : (b.1, b.2) ∉ t.haarBonds := disjoint_left.1 (t.componentBonds_disjoint_haarBonds X) hb
  rw [f.toBlock_eq, f.toBlock_eq, GField.glue_of_notMem hb', GField.glue_of_notMem hb']
  exact f.rest_congr X _ _ hxy b hb

include f in
/-- **A term with a component form is in local form off the relic regions**
(`DensityTerm.HasLocalFormOffRelics`, the form which `CoreTerm.IsDensityTerm` asks). -/
theorem hasLocalFormOffRelics : t.HasLocalFormOffRelics :=
  ⟨_, inferInstance, _, inferInstance, f.split, f.rest, f.measurePreserving_split,
    f.measurable_rest, f.toBlock_eq⟩

variable {t' : DensityTerm C G n} (f' : t'.ComponentForm)

/-- **The same measure on the same fields at a component** (Core, `def:local-density`(L): "the
measures `τ_X` of the components `X` of `Z_n` in `K` are the same measures on the same fields"):
`X` is a component of `Z_n` for both terms, and a measure-preserving equivalence of the fields of
`X` carries `τ_X` to `τ'_X` and commutes with the maps to `V_n` on the bonds of `X`. -/
structure SameOn (X : Finset (C.pi n t.label.ord_le).Idx) : Type where
  mem : X ∈ t.label.largeComponents
  mem' : X ∈ t'.label.largeComponents
  /-- The equivalence of the fields of the component. -/
  equiv : f.Φ X ≃ᵐ f'.Φ X
  measurePreserving : MeasurePreserving equiv (f.τ X) (f'.τ X)
  /-- The maps to `V_n` agree on the bonds of the component of both terms. -/
  rest_eq : ∀ φ φ', φ' ⟨X, mem'⟩ = equiv (φ ⟨X, mem⟩) →
    ∀ b ∈ t.componentBonds X ∩ t'.componentBonds X, f.rest φ b.1 b.2 = f'.rest φ' b.1 b.2

/-- A component form has the same measure on the same fields as itself at its components. -/
def SameOn.refl {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents) :
    f.SameOn f X where
  mem := hX
  mem' := hX
  equiv := MeasurableEquiv.refl _
  measurePreserving := MeasurePreserving.id _
  rest_eq φ φ' h b hb := f.rest_congr ⟨X, hX⟩ φ φ' h.symm b (mem_inter.1 hb).1

end ComponentForm

/-- **The component form of a term of the order `0`** whose fields are the gauge fields of
`T^{(0)}` with the product `dU` of the Haar measures, up to a measure-preserving equivalence `e`
which is the map to `V₀`: there are no components (`Z₀ = ∅`) and every bond is a Haar bond. -/
noncomputable def ComponentForm.ofOrdZero (t : DensityTerm C G 0)
    (e : t.Field ≃ᵐ GField G (C.cellNum 0)) (he : MeasurePreserving e t.measure (haarField G _))
    (hto : ∀ x, t.toBlock x = e x) : t.ComponentForm := by
  have hB := t.haarBonds_of_ord_zero
  have hZ := Label.largeComponents_eq_empty_of_Z_eq_empty t.label.Z_zero
  have : IsEmpty {b // b ∉ t.haarBonds} := ⟨fun ⟨b, hb⟩ ↦ hb (by rw [hB]; exact mem_univ b)⟩
  have : IsEmpty t.label.largeComponents := ⟨fun X ↦ by simpa [hZ] using X.2⟩
  let u : ({b // b ∉ t.haarBonds} → G.carrier) ≃ᵐ ((X : t.label.largeComponents) → PUnit) :=
    MeasurableEquiv.ofUniqueOfUnique _ _
  exact
  { Φ := fun _ ↦ PUnit
    τ := fun _ ↦ Measure.dirac PUnit.unit
    split := e.trans ((GField.splitEquiv t.haarBonds).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) u))
    measurePreserving_split := by
      refine ((MeasurePreserving.id _).prod ⟨u.measurable, ?_⟩).comp
        ((GField.measurePreserving_splitEquiv G _).comp he)
      rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac' u.measurable]
    rest := fun _ ↦ 1
    measurable_rest := measurable_const
    toBlock_eq := fun x ↦ by
      rw [hto]
      ext μ y
      have hb : (μ, y) ∈ t.haarBonds := by rw [hB]; exact mem_univ _
      rw [GField.glue_of_mem hb]
      rfl
    rest_congr := fun X ↦ isEmptyElim X }

end DensityTerm

end WilsonLoop

end CoreLean
