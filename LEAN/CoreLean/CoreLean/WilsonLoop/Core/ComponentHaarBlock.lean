module

public import CoreLean.WilsonLoop.Core.DataBonds
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactor

/-!
# Haar distributed bonds among the fields of a component

The operation of a term of a density (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-operation`) changes, in the stages of `lem:stage-coordinates`(iii), the data `V_j` on the
bonds of `𝖻(D_j)` into the coordinates `(w, B)`, integrating them against the Haar measure at fixed
values of the other fields.  For this the reference measure `τ_X` of the fields of a component `X`
of `Z_n` (`def:component-measure`) must have these data as Haar distributed variables, independent
of the other fields of `X`.  The product form read in the proof of `lem:step-term` gives it at a
step `j → j + 1`: the measure of a component of `Z_{j+1}` which a bond of `V^{out}_j` meets is the
Haar measure of that bond times the measures of the components of `Z_j` in it.  That the later steps
and operations keep these variables is the plan of the next steps of the construction.

`DensityTerm.ComponentForm.HaarBlock f X κ bond` records it: a product factor
(`MeasureTheory.Measure.PiFactor`) of the reference measure `τ_X` for the Haar measure, indexed by a
finite type `κ`, whose coordinate `k` is the datum of the label on the bond `bond k` at every field.
The densities of the term are in its integrand and its weight, not in `τ_X`.

The Haar bonds of a term carry the same structure on the whole measure of the term
(`DensityTerm.ComponentForm.haarFactor`), and the Haar and local forms of a term on a set of bonds
(`ExpansionTerm.IsHaarOn`, `ExpansionTerm.IsLocalOn`) are product factors
(`ExpansionTerm.isHaarOn_iff`, `ExpansionTerm.isLocalOn_iff`).

## Main definitions

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock`: Haar distributed data on a family of
  bonds among the fields of a component.
* `HaarBlock.empty`, `HaarBlock.reindex`, `HaarBlock.subtype`, `HaarBlock.comap`: the block
  without bonds, along an equivalence of the indices, on a part of the bonds, and along an injective
  map of the indices.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.haarFactor`: the Haar bonds of a term as a product
  factor of its measure.

## Main statements

* `CoreLean.WilsonLoop.ExpansionTerm.isHaarOn_iff`, `ExpansionTerm.isLocalOn_iff`: the Haar and
  local forms of a term on a set of bonds in terms of product factors.

## Implementation notes

* **The bonds are indexed by an abstract finite type** `κ` with a map `bond` to the bonds of all
  the scales (`Scales.Bond`), not by a set of bonds: the blocks of a step are indexed by the
  variables of the new term, and their bonds lie in several scales.  When `G` is not trivial two
  coordinates of a block cannot read the same bond (two independent Haar variables are not equal
  almost surely), but the structure does not ask that `bond` be injective.
* **The data agree with the coordinates at every field**, not almost everywhere: this is so for the
  blocks which the step builds (`Core/StepHaarBlock.lean`), where both are the same variable.
* **The rest of a block is σ-finite**, as the product of the blocks of a step needs
  (`MeasureTheory.Measure.PiFactor.pi`): this follows from the σ-finiteness of `τ_X`, the Haar
  measure being a probability measure (`MeasureTheory.Measure.PiFactor.sigmaFinite_restMeasure`).

## References

* Core, `def:step-operation`, `lem:stage-coordinates`(iii), `def:component-measure`,
  `def:density`(iv); the product form read in the proof of `lem:step-term`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ExpansionTerm

universe u

variable {G : GaugeGroup N} [CompactSpace G.carrier] {m : ℕ} {t : ExpansionTerm.{u} (GField G m)}
  {B : Finset (Fin 4 × Site m)}

/-- **A term is Haar on the bonds of `B` if and only if its measure has a product factor for the
Haar measure on these bonds** whose coordinates are the block field on them. -/
theorem isHaarOn_iff : t.IsHaarOn B ↔
    ∃ F : t.measure.PiFactor.{u} (haar G) B, ∀ x, GField.restrict B (t.toBlock x) = (F.equiv x).1 :=
  ⟨fun ⟨Φ, _, τ, _, e, he, h⟩ ↦ ⟨⟨Φ, τ, e, he⟩, h⟩,
    fun ⟨F, h⟩ ↦ ⟨F.Rest, inferInstance, F.restMeasure, inferInstance, F.equiv,
      F.measurePreserving_equiv, h⟩⟩

/-- **A term is in local form on the bonds of `B` if and only if its measure has a product factor
for the Haar measure on these bonds** whose coordinates are the block field on them, the block
field off them being a measurable function of the rest. -/
theorem isLocalOn_iff : t.IsLocalOn B ↔
    ∃ (F : t.measure.PiFactor.{u} (haar G) B) (g : F.Rest → GField G m), Measurable g ∧
      ∀ x, t.toBlock x = GField.glue B (F.equiv x).1 (g (F.equiv x).2) :=
  ⟨fun ⟨Φ, _, τ, _, e, g, he, hg, h⟩ ↦ ⟨⟨Φ, τ, e, he⟩, g, hg, h⟩,
    fun ⟨F, g, hg, h⟩ ↦ ⟨F.Rest, inferInstance, F.restMeasure, inferInstance, F.equiv, g,
      F.measurePreserving_equiv, hg, h⟩⟩

end ExpansionTerm

namespace DensityTerm.ComponentForm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The Haar bonds of a term -/

section haarFactor

variable {t : DensityTerm C G n} (f : t.ComponentForm)

/-- **The Haar bonds of a term as a product factor of its measure** (Core, `def:density`(iv)): the
splitting of a component form, with the product of the measures `τ_X` of the components as the
rest. -/
def haarFactor : t.measure.PiFactor.{0} (haar G) t.haarBonds where
  Rest := (X : t.label.largeComponents) → f.Φ X
  restMeasure := Measure.pi fun X ↦ f.τ X
  equiv := f.split
  measurePreserving_equiv := f.measurePreserving_split

@[simp]
theorem haarFactor_equiv : f.haarFactor.equiv = f.split :=
  rfl

end haarFactor

/-! ### Haar distributed data among the fields of a component -/

variable {t : CoreTerm C G n} (f : t.ComponentForm) (X : t.label.largeComponents)

/-- **Haar distributed data on a family of bonds among the fields of a component** `X` of `Z_n`
(Core, `lem:stage-coordinates`(iii), `def:component-measure`): a product factor of the reference
measure `τ_X` for the Haar measure, indexed by `κ`, whose coordinate `k` is, at every field `x` of
the term, the datum of the label on the bond `bond k`.  So `τ_X` is the product of the Haar
measures of these data and of a measure on the other fields of `X`. -/
structure HaarBlock (κ : Type) [Fintype κ] (bond : κ → C.toScales.Bond) where
  /-- The product factor of `τ_X`. -/
  factor : (f.τ X).PiFactor.{0} (haar G) κ
  /-- The coordinate `k` of the factor is the datum of the label on the bond `bond k`. -/
  data_eq : ∀ x k, (t.data x).toBond (bond k) = (factor.equiv ((f.split x).2 X)).1 k

namespace HaarBlock

variable {f X} {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The block without bonds.** -/
def empty : f.HaarBlock X PEmpty PEmpty.elim where
  factor := .empty (f.τ X) (haar G)
  data_eq _ k := k.elim

/-- **A block along an equivalence of the indices.** -/
@[simps factor]
def reindex (B : f.HaarBlock X κ bond) {κ' : Type} [Fintype κ'] (e : κ ≃ κ') :
    f.HaarBlock X κ' (bond ∘ e.symm) where
  factor := B.factor.reindex e
  data_eq x k := by
    rw [Function.comp_apply, B.data_eq, Measure.PiFactor.reindex_equiv_apply_fst]

/-- **A block on a part of its bonds**: the others join the rest of the fields of `X`. -/
@[simps factor]
def subtype (B : f.HaarBlock X κ bond) (p : κ → Prop) [DecidablePred p] :
    f.HaarBlock X {k // p k} (fun k ↦ bond k) where
  factor := B.factor.subtype p
  data_eq x k := B.data_eq x k

open Classical in
/-- **A block along an injective map of the indices** `e : κ' → κ`: the coordinates outside the
range of `e` join the rest of the fields of `X` (`subtype`), and the others are indexed by `κ'`
(`reindex`).  The bonds are given as `bond'`, equal to `bond ∘ e`. -/
def comap (B : f.HaarBlock X κ bond) {κ' : Type} [Fintype κ'] (e : κ' → κ)
    (he : Function.Injective e) {bond' : κ' → C.toScales.Bond} (h : ∀ k, bond (e k) = bond' k) :
    f.HaarBlock X κ' bond' where
  factor := (B.factor.subtype fun k ↦ ∃ k', e k' = k).reindex
    (Equiv.ofBijective (fun k ↦ (⟨e k, k, rfl⟩ : {k // ∃ k', e k' = k}))
      ⟨fun _ _ hk ↦ he (congrArg Subtype.val hk),
        fun k ↦ ⟨k.2.choose, Subtype.ext k.2.choose_spec⟩⟩).symm
  data_eq x k := by
    rw [← h, B.data_eq, Measure.PiFactor.reindex_equiv_apply_fst, Equiv.symm_symm,
      Measure.PiFactor.subtype_equiv_apply_fst]
    rfl

end HaarBlock

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
