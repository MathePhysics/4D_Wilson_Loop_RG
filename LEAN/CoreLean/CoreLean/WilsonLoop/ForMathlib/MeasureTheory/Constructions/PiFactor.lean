module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiComp

/-!
# Product factors of a measure

A measure `μ` on `α` has a *product factor* indexed by a finite type `κ`, for a measure `ν` on `β`,
if `α` splits measurably as `(κ → β) × R` so that `μ` becomes the product of `ν` on each of the
coordinates `κ → β` and of an s-finite measure on the rest `R`.  For probability measures the
coordinates are then independent of the rest and of each other, each with the law `ν`; in general
`μ` is a product measure in these variables.  For `ν` the Haar measure of a compact group this says
that some of the variables of `μ` are Haar distributed, independently of the others.

Product factors are stable under finite products (`Measure.PiFactor.pi`, with the coordinates of
all the factors), under reindexing (`Measure.PiFactor.reindex`), under the passage to a part of
the coordinates, the others joining the rest (`Measure.PiFactor.subtype`), under the product with
a further measure, whose variables join the rest (`Measure.PiFactor.prod`), and under
measure-preserving equivalences (`Measure.PiFactor.comp`).  The measure `ν` itself has the factor
with one coordinate (`Measure.PiFactor.unit`), and every s-finite measure has the factor without
coordinates (`Measure.PiFactor.empty`).

## Main definitions

* `MeasureTheory.Measure.PiFactor μ ν κ`: a product factor of `μ` indexed by `κ`, as data.
* `MeasureTheory.Measure.PiFactor.empty`, `.unit`, `.comp`, `.prod`, `.reindex`, `.subtype`,
  `.pi`: the constructions above, with instances that their rests are σ-finite when the given
  rests are.

## Main statements

* `MeasureTheory.Measure.sigmaFinite_of_prod_left`: a factor of a σ-finite product measure is
  σ-finite if the other factor is finite and not zero.
* `MeasureTheory.Measure.PiFactor.sigmaFinite_restMeasure`: so the rest of a factor of a σ-finite
  measure for a probability measure is σ-finite.

## Implementation notes

The factor is data, not a proposition: the users read the coordinates through the equivalence
(`Measure.PiFactor.equiv`), for instance to change the variables of some of them.  The rest lives
in its own universe, the first universe parameter, so that the passage to a part of the coordinates
and the product, whose rests are built from the coordinates, stay in the universe of the measured
types.  The rest is s-finite, as `Measure.prod` asks; the product of factors asks σ-finite rests,
as `Measure.pi` does.

Mathlib candidate (a new file under `Mathlib/MeasureTheory/Constructions/`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

namespace Measure

universe w u v x

/-- **A factor of a σ-finite product measure is σ-finite**, if the other factor is a finite measure
which is not zero.  For every set `S` of finite measure of the product the measures of its
sections are integrable, so that the points at which they exceed `1 / (m + 1)` have finite
measure, and every point lies in such a set since the sections of a cover cover. -/
theorem sigmaFinite_of_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [NeZero μ] [SFinite ν]
    [SigmaFinite (μ.prod ν)] : SigmaFinite ν := by
  let S := (μ.prod ν).toFiniteSpanningSetsIn
  let g (i : ℕ) (b : β) : ℝ≥0∞ := μ ((fun a ↦ (a, b)) ⁻¹' S.set i)
  have hg (i : ℕ) : Measurable (g i) := measurable_measure_prodMk_right (S.set_mem i)
  let T (p : ℕ × ℕ) : Set β := {b | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ g p.1 b}
  refine Measure.sigmaFinite_of_countable (S := Set.range T) (Set.countable_range T) ?_ ?_
  · rintro _ ⟨⟨i, m⟩, rfl⟩
    refine (meas_ge_le_lintegral_div (hg i).aemeasurable (by simp) (by simp)).trans_lt ?_
    rw [← Measure.prod_apply_symm (S.set_mem i)]
    exact ENNReal.div_lt_top (S.finite i).ne (by simp)
  · refine Set.eq_univ_of_forall fun b ↦ ?_
    obtain ⟨i, hi⟩ : ∃ i, g i b ≠ 0 := by
      by_contra! h
      have hU : ⋃ i, (fun a ↦ (a, b)) ⁻¹' S.set i = Set.univ := by
        rw [← Set.preimage_iUnion, S.spanning, Set.preimage_univ]
      exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 (hU ▸ measure_iUnion_null h))
    obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hi
    refine Set.mem_sUnion.2 ⟨T (i, m), ⟨_, rfl⟩, ?_⟩
    exact (ENNReal.inv_le_inv.2 le_self_add).trans hm.le

/-- **A product factor of a measure** `μ` on `α`, indexed by a finite type `κ`, for a measure `ν`
on `β`: a measurable equivalence of `α` with `(κ → β) × R` which carries `μ` to `(∏ ν) ⊗ ρ`, for
an s-finite measure `ρ` on the rest `R`.  For a probability measure `ν` and a probability measure
`μ` the coordinates `κ → β` are independent of the rest, each with the law `ν`; in general `μ` is a
product measure in these variables.  The universe of the rest comes first, so that it alone needs
to be given (`PiFactor.{0}`). -/
structure PiFactor {α : Type u} [MeasurableSpace α] (μ : Measure α) {β : Type v}
    [MeasurableSpace β] (ν : Measure β) (κ : Type x) [Fintype κ] where
  /-- The rest of the variables. -/
  Rest : Type w
  [measurableSpace : MeasurableSpace Rest]
  /-- The measure of the rest. -/
  restMeasure : Measure Rest
  [sFinite : SFinite restMeasure]
  /-- The splitting into the coordinates and the rest. -/
  equiv : α ≃ᵐ (κ → β) × Rest
  measurePreserving_equiv : MeasurePreserving equiv μ ((Measure.pi fun _ ↦ ν).prod restMeasure)

attribute [instance] PiFactor.measurableSpace PiFactor.sFinite

namespace PiFactor

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {β : Type v} [MeasurableSpace β]
  {ν : Measure β} {κ : Type x} [Fintype κ]

/-- A measure with a product factor for a σ-finite measure is s-finite. -/
theorem sFinite_measure [SigmaFinite ν] (F : PiFactor.{w} μ ν κ) : SFinite μ := by
  rw [← F.measurePreserving_equiv.symm.map_eq]
  infer_instance

/-- A measure with a product factor for a σ-finite measure, with a σ-finite rest, is σ-finite. -/
theorem sigmaFinite_measure [SigmaFinite ν] (F : PiFactor.{w} μ ν κ) [SigmaFinite F.restMeasure] :
    SigmaFinite μ := by
  rw [← F.measurePreserving_equiv.symm.map_eq]
  exact F.equiv.symm.sigmaFinite_map

/-- **The rest of a factor of a σ-finite measure for a probability measure is σ-finite**
(`sigmaFinite_of_prod_left`). -/
instance sigmaFinite_restMeasure [IsProbabilityMeasure ν] [SigmaFinite μ] (F : PiFactor.{w} μ ν κ) :
    SigmaFinite F.restMeasure := by
  have : SigmaFinite ((Measure.pi fun _ : κ ↦ ν).prod F.restMeasure) := by
    rw [← F.measurePreserving_equiv.map_eq]
    exact F.equiv.sigmaFinite_map
  exact sigmaFinite_of_prod_left (μ := Measure.pi fun _ : κ ↦ ν)

/-- **The factor without coordinates**: the rest is everything. -/
def empty (μ : Measure α) [SFinite μ] (ν : Measure β) : PiFactor.{u} μ ν PEmpty.{x + 1} where
  Rest := α
  restMeasure := μ
  equiv := MeasurableEquiv.punitProd.{u, 0}.symm.trans
    ((MeasurableEquiv.ofUniqueOfUnique Unit (PEmpty → β)).prodCongr (.refl α))
  measurePreserving_equiv := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [pi_of_empty, dirac_prod]
    exact congrArg (map · μ) (funext fun a ↦ Prod.ext (Subsingleton.elim _ _) rfl)

instance [SigmaFinite μ] (ν : Measure β) :
    SigmaFinite (empty μ ν : PiFactor μ ν PEmpty.{x + 1}).restMeasure :=
  inferInstanceAs (SigmaFinite μ)

/-- **The factor of `ν` with one coordinate**, the variable itself. -/
def unit (ν : Measure β) [SigmaFinite ν] : PiFactor.{w} ν ν PUnit.{x + 1} where
  Rest := PUnit
  restMeasure := dirac PUnit.unit
  equiv := MeasurableEquiv.prodPUnit.symm.trans
    ((MeasurableEquiv.funUnique PUnit β).symm.prodCongr (.refl _))
  measurePreserving_equiv := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [prod_dirac, ← (measurePreserving_funUnique ν PUnit).symm.map_eq,
      map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl

instance [SigmaFinite ν] : SigmaFinite (unit.{w, v, x} ν).restMeasure :=
  inferInstanceAs (SigmaFinite (dirac PUnit.unit.{w + 1}))

@[simp]
theorem unit_equiv_apply_fst [SigmaFinite ν] (y : β) (k : PUnit.{x + 1}) :
    ((unit.{w, v, x} ν).equiv y).1 k = y :=
  rfl

/-- **A factor through a measure-preserving equivalence.** -/
def comp {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'} (F : PiFactor.{w} μ' ν κ)
    (e : α ≃ᵐ α') (he : MeasurePreserving e μ μ') : PiFactor.{w} μ ν κ where
  Rest := F.Rest
  restMeasure := F.restMeasure
  equiv := e.trans F.equiv
  measurePreserving_equiv := F.measurePreserving_equiv.comp he

instance {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'} (F : PiFactor.{w} μ' ν κ)
    [SigmaFinite F.restMeasure] (e : α ≃ᵐ α') (he : MeasurePreserving e μ μ') :
    SigmaFinite (F.comp e he).restMeasure :=
  inferInstanceAs (SigmaFinite F.restMeasure)

@[simp]
theorem comp_equiv_apply {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    (F : PiFactor.{w} μ' ν κ) (e : α ≃ᵐ α') (he : MeasurePreserving e μ μ') (a : α) :
    (F.comp e he).equiv a = F.equiv (e a) :=
  rfl

/-- **A factor of a product measure** `μ ⊗ μ'` from a factor of `μ`: the variables of `μ'` join the
rest. -/
def prod [SigmaFinite ν] {α' : Type*} [MeasurableSpace α'] (F : PiFactor.{w} μ ν κ)
    (μ' : Measure α') [SFinite μ'] : PiFactor (μ.prod μ') ν κ where
  Rest := F.Rest × α'
  restMeasure := F.restMeasure.prod μ'
  equiv := (F.equiv.prodCongr (.refl α')).trans .prodAssoc
  measurePreserving_equiv :=
    have := F.sFinite_measure
    (measurePreserving_prodAssoc _ _ _).comp (F.measurePreserving_equiv.prod (.id μ'))

instance [SigmaFinite ν] {α' : Type*} [MeasurableSpace α'] (F : PiFactor.{w} μ ν κ)
    [SigmaFinite F.restMeasure] (μ' : Measure α') [SigmaFinite μ'] :
    SigmaFinite (F.prod μ').restMeasure :=
  inferInstanceAs (SigmaFinite (F.restMeasure.prod μ'))

@[simp]
theorem prod_equiv_apply_fst [SigmaFinite ν] {α' : Type*} [MeasurableSpace α']
    (F : PiFactor.{w} μ ν κ) (μ' : Measure α') [SFinite μ'] (a : α × α') :
    ((F.prod μ').equiv a).1 = (F.equiv a.1).1 :=
  rfl

/-- **Reindexing the coordinates of a factor.** -/
def reindex [SigmaFinite ν] {κ' : Type*} [Fintype κ'] (F : PiFactor.{w} μ ν κ) (e : κ ≃ κ') :
    PiFactor.{w} μ ν κ' where
  Rest := F.Rest
  restMeasure := F.restMeasure
  equiv := F.equiv.trans ((MeasurableEquiv.piCongrLeft (fun _ ↦ β) e).prodCongr (.refl _))
  measurePreserving_equiv :=
    ((measurePreserving_piCongrLeft (fun _ ↦ ν) e).prod (.id _)).comp F.measurePreserving_equiv

instance [SigmaFinite ν] {κ' : Type*} [Fintype κ'] (F : PiFactor.{w} μ ν κ)
    [SigmaFinite F.restMeasure] (e : κ ≃ κ') : SigmaFinite (F.reindex e).restMeasure :=
  inferInstanceAs (SigmaFinite F.restMeasure)

@[simp]
theorem reindex_equiv_apply_fst [SigmaFinite ν] {κ' : Type*} [Fintype κ']
    (F : PiFactor.{w} μ ν κ) (e : κ ≃ κ') (a : α) (k : κ') :
    ((F.reindex e).equiv a).1 k = (F.equiv a).1 (e.symm k) := by
  conv_lhs => rw [← e.apply_symm_apply k]
  exact MeasurableEquiv.piCongrLeft_apply_apply e _ (e.symm k)

/-- **A factor on a part of its coordinates**: the coordinates outside `p` join the rest. -/
def subtype [SigmaFinite ν] (F : PiFactor.{w} μ ν κ) (p : κ → Prop) [DecidablePred p] :
    PiFactor μ ν {k // p k} where
  Rest := ({k // ¬p k} → β) × F.Rest
  restMeasure := (Measure.pi fun _ ↦ ν).prod F.restMeasure
  equiv := F.equiv.trans (((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ β) p).prodCongr
    (.refl _)).trans .prodAssoc)
  measurePreserving_equiv :=
    ((measurePreserving_prodAssoc _ _ _).comp
      ((measurePreserving_piEquivPiSubtypeProd (fun _ ↦ ν) p).prod (.id _))).comp
        F.measurePreserving_equiv

instance [SigmaFinite ν] (F : PiFactor.{w} μ ν κ) [SigmaFinite F.restMeasure] (p : κ → Prop)
    [DecidablePred p] : SigmaFinite (F.subtype p).restMeasure :=
  inferInstanceAs (SigmaFinite ((Measure.pi fun _ ↦ ν).prod F.restMeasure))

@[simp]
theorem subtype_equiv_apply_fst [SigmaFinite ν] (F : PiFactor.{w} μ ν κ) (p : κ → Prop)
    [DecidablePred p] (a : α) (k : {k // p k}) :
    ((F.subtype p).equiv a).1 k = (F.equiv a).1 k :=
  rfl

/-- **The product of factors** is a factor of the product measure, with the coordinates of all the
factors; the rests are asked to be σ-finite, for their product measure. -/
def pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    (F : ∀ i, PiFactor.{w} (μ i) ν (κ i)) [∀ i, SigmaFinite (F i).restMeasure] :
    PiFactor (Measure.pi μ) ν (Σ i, κ i) where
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

instance {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    (F : ∀ i, PiFactor.{w} (μ i) ν (κ i)) [∀ i, SigmaFinite (F i).restMeasure] :
    SigmaFinite (pi F).restMeasure :=
  inferInstanceAs (SigmaFinite (Measure.pi fun i ↦ (F i).restMeasure))

@[simp]
theorem pi_equiv_apply_fst {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    (F : ∀ i, PiFactor.{w} (μ i) ν (κ i)) [∀ i, SigmaFinite (F i).restMeasure]
    (a : ∀ i, α i) (k : Σ i, κ i) :
    ((pi F).equiv a).1 k = ((F k.1).equiv (a k.1)).1 k.2 :=
  rfl

end PiFactor

end Measure

end MeasureTheory
