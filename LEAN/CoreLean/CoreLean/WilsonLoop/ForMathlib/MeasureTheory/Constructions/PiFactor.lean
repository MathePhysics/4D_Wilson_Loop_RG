module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# Product factors of a measure

A measure `μ` on `α` has a *product factor* indexed by a finite type `κ`, for a measure `ν` on `β`,
if `α` splits measurably as `(κ → β) × R` so that `μ` becomes the product of `ν` on each of the
coordinates `κ → β` and of a σ-finite measure on the rest `R`.  The coordinates are then independent
of the rest and of each other, each with the law `ν`.  For `ν` the Haar measure of a compact group
this says that some of the variables of `μ` are Haar distributed and independent of the others.

Product factors are stable under finite products (`Measure.PiFactor.pi`, with the coordinates of
all the factors), under reindexing (`Measure.PiFactor.reindex`), under the restriction to a part of
the coordinates, the others joining the rest (`Measure.PiFactor.restrict`), and under
measure-preserving equivalences (`Measure.PiFactor.comp`).  The measure `ν` itself has the factor
with one coordinate (`Measure.PiFactor.unit`), and every σ-finite measure has the factor without
coordinates (`Measure.PiFactor.empty`).

## Main definitions

* `MeasureTheory.Measure.PiFactor μ ν κ`: a product factor of `μ` indexed by `κ`, as data.
* `MeasureTheory.Measure.PiFactor.empty`, `.unit`, `.comp`, `.reindex`, `.restrict`, `.pi`: the
  constructions above.

## Implementation notes

The factor is data, not a proposition: the users read the coordinates through the equivalence
(`Measure.PiFactor.equiv`), for instance to change the variables of some of them.  The rest lives
in its own universe, so that the restriction and the product, whose rests are built from the
coordinates, stay in the universe of the measured types.

Mathlib candidate (a new file under `Mathlib/MeasureTheory/Constructions/`).
-/

@[expose] public section

open Set

noncomputable section

namespace MeasureTheory

namespace Measure

universe u w

/-- **A product factor of a measure** `μ` on `α`, indexed by a finite type `κ`, for a measure `ν`
on `β`: a measurable equivalence of `α` with `(κ → β) × R` which carries `μ` to `(∏ ν) ⊗ ρ`, for
a σ-finite measure `ρ` on the rest `R`.  The coordinates `κ → β` are independent of the rest, each
with the law `ν`. -/
structure PiFactor {α : Type u} [MeasurableSpace α] (μ : Measure α) {β : Type*}
    [MeasurableSpace β] (ν : Measure β) (κ : Type*) [Fintype κ] where
  /-- The rest of the variables. -/
  Rest : Type w
  [measurableSpace : MeasurableSpace Rest]
  /-- The measure of the rest. -/
  restMeasure : Measure Rest
  [sigmaFinite : SigmaFinite restMeasure]
  /-- The splitting into the coordinates and the rest. -/
  equiv : α ≃ᵐ (κ → β) × Rest
  measurePreserving_equiv : MeasurePreserving equiv μ ((Measure.pi fun _ ↦ ν).prod restMeasure)

attribute [instance] PiFactor.measurableSpace PiFactor.sigmaFinite

namespace PiFactor

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {β : Type*} [MeasurableSpace β]
  {ν : Measure β} {κ : Type*} [Fintype κ]

/-- A measure with a product factor for a σ-finite measure is σ-finite. -/
theorem sigmaFinite_measure [SigmaFinite ν] (F : PiFactor μ ν κ) : SigmaFinite μ := by
  rw [← F.measurePreserving_equiv.symm.map_eq]
  exact F.equiv.symm.sigmaFinite_map

/-- **The factor without coordinates**: the rest is everything. -/
def empty (μ : Measure α) [SigmaFinite μ] (ν : Measure β) : PiFactor.{u, u} μ ν PEmpty where
  Rest := α
  restMeasure := μ
  equiv := MeasurableEquiv.punitProd.{u, 0}.symm.trans
    ((MeasurableEquiv.ofUniqueOfUnique Unit (PEmpty → β)).prodCongr (.refl α))
  measurePreserving_equiv := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [pi_of_empty, dirac_prod]
    exact congrArg (map · μ) (funext fun a ↦ Prod.ext (Subsingleton.elim _ _) rfl)

/-- **The factor of `ν` with one coordinate**, the variable itself. -/
def unit (ν : Measure β) [SigmaFinite ν] : PiFactor.{_, w} ν ν PUnit where
  Rest := PUnit
  restMeasure := dirac PUnit.unit
  equiv := MeasurableEquiv.prodPUnit.symm.trans
    ((MeasurableEquiv.funUnique PUnit β).symm.prodCongr (.refl _))
  measurePreserving_equiv := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [prod_dirac, ← (measurePreserving_funUnique ν PUnit).symm.map_eq,
      map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl

@[simp]
theorem unit_equiv_apply_fst [SigmaFinite ν] (x : β) (k : PUnit) :
    ((unit.{w} ν).equiv x).1 k = x :=
  rfl

/-- **A factor through a measure-preserving equivalence.** -/
def comp {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'} (F : PiFactor.{_, w} μ' ν κ)
    (e : α ≃ᵐ α') (he : MeasurePreserving e μ μ') : PiFactor.{_, w} μ ν κ where
  Rest := F.Rest
  restMeasure := F.restMeasure
  equiv := e.trans F.equiv
  measurePreserving_equiv := F.measurePreserving_equiv.comp he

@[simp]
theorem comp_equiv_apply {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    (F : PiFactor.{_, w} μ' ν κ) (e : α ≃ᵐ α') (he : MeasurePreserving e μ μ') (x : α) :
    (F.comp e he).equiv x = F.equiv (e x) :=
  rfl

/-- **Reindexing the coordinates of a factor.** -/
def reindex [SigmaFinite ν] {κ' : Type*} [Fintype κ'] (F : PiFactor.{_, w} μ ν κ) (e : κ ≃ κ') :
    PiFactor.{_, w} μ ν κ' where
  Rest := F.Rest
  restMeasure := F.restMeasure
  equiv := F.equiv.trans ((MeasurableEquiv.piCongrLeft (fun _ ↦ β) e).prodCongr (.refl _))
  measurePreserving_equiv :=
    ((measurePreserving_piCongrLeft (fun _ ↦ ν) e).prod (.id _)).comp F.measurePreserving_equiv

@[simp]
theorem reindex_equiv_apply_fst [SigmaFinite ν] {κ' : Type*} [Fintype κ']
    (F : PiFactor.{_, w} μ ν κ) (e : κ ≃ κ') (x : α) (k : κ) :
    ((F.reindex e).equiv x).1 (e k) = (F.equiv x).1 k :=
  MeasurableEquiv.piCongrLeft_apply_apply e _ k

/-- **The restriction of a factor to a part of its coordinates**: the coordinates outside `p` join
the rest. -/
def restrict [SigmaFinite ν] (F : PiFactor.{_, w} μ ν κ) (p : κ → Prop) [DecidablePred p] :
    PiFactor μ ν {k // p k} where
  Rest := ({k // ¬p k} → β) × F.Rest
  restMeasure := (Measure.pi fun _ ↦ ν).prod F.restMeasure
  equiv := F.equiv.trans (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ β) p).prodCongr
    (.refl _)).trans .prodAssoc)
  measurePreserving_equiv :=
    ((measurePreserving_prodAssoc _ _ _).comp
      ((measurePreserving_piEquivPiSubtypeProd (fun _ ↦ ν) p).prod (.id _))).comp
        F.measurePreserving_equiv

@[simp]
theorem restrict_equiv_apply_fst [SigmaFinite ν] (F : PiFactor.{_, w} μ ν κ) (p : κ → Prop)
    [DecidablePred p] (x : α) (k : {k // p k}) :
    ((F.restrict p).equiv x).1 k = (F.equiv x).1 k :=
  rfl

/-- **The product of factors** is a factor of the product measure, with the coordinates of all the
factors. -/
def pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    (F : ∀ i, PiFactor.{_, w} (μ i) ν (κ i)) : PiFactor (Measure.pi μ) ν (Σ i, κ i) where
  Rest := ∀ i, (F i).Rest
  restMeasure := Measure.pi fun i ↦ (F i).restMeasure
  equiv := ((MeasurableEquiv.piCongrRight fun i ↦ (F i).equiv).trans
    (MeasurableEquiv.piProd _ _)).trans
      ((MeasurableEquiv.piCurry fun i (_ : κ i) ↦ β).symm.prodCongr (.refl _))
  measurePreserving_equiv := by
    have := fun i ↦ (F i).sigmaFinite_measure
    exact ((((measurePreserving_piCurry fun i (_ : κ i) ↦ ν).symm).prod (.id _)).comp
      (measurePreserving_piProd (fun i ↦ Measure.pi fun _ : κ i ↦ ν)
        fun i ↦ (F i).restMeasure)).comp
      (measurePreserving_pi _ _ fun i ↦ (F i).measurePreserving_equiv)

@[simp]
theorem pi_equiv_apply_fst {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    (F : ∀ i, PiFactor.{_, w} (μ i) ν (κ i)) (x : ∀ i, α i) (k : Σ i, κ i) :
    ((pi F).equiv x).1 k = ((F k.1).equiv (x k.1)).1 k.2 :=
  rfl

end PiFactor

end Measure

end MeasureTheory
