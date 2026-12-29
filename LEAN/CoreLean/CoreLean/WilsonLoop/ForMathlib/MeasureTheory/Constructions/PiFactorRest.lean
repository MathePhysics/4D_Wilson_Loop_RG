module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactor

/-!
# Product factors whose rests are of finite measure on a set

A product factor `F` of a measure `μ` on `α` (`MeasureTheory.Measure.PiFactor`) splits `α` as the
coordinates `κ → β` times a rest with its own measure.  The coordinates of a factor for a finite
measure `ν` (the Haar measure of a compact group) have finite measure; the rest need not
(Lebesgue measures of Lie algebra variables).  A set `s` of points has *rests of finite measure*
(`PiFactor.IsRestFiniteOn`) if the rests of its points lie in a measurable set of finite measure:
then integrals against `μ` of functions which vanish off `s` and are bounded on it are finite, and
the coordinates can be integrated out with a finite measure on the rests.

The property holds for every set where the rest measure is finite, and is stable under the
constructions of factors: the empty factor, whose rest is everything, on the sets of finite
measure; the passage through a measure-preserving equivalence; the product with a further measure,
on products with sets of finite measure; reindexing; the passage to a part of the coordinates, for
a finite measure `ν`; and finite products, on products of sets.

## Main definitions

* `MeasureTheory.Measure.PiFactor.IsRestFiniteOn F s`: the rests of the points of `s` lie in a
  measurable set of finite measure.

## Main statements

* `MeasureTheory.Measure.PiFactor.isRestFiniteOn_iff_measure_image_lt_top`: equivalently, the
  rests of the points of `s` form a set of finite outer measure.
* `MeasureTheory.Measure.PiFactor.isRestFiniteOn_empty_iff`, `.isRestFiniteOn_unit`,
  `.isRestFiniteOn_comp_iff`, `.IsRestFiniteOn.prod`, `.isRestFiniteOn_reindex_iff`,
  `.IsRestFiniteOn.subtype`, `.IsRestFiniteOn.pi`: the constructions of factors.

## Implementation notes

The property is stated with a measurable set, which is what integrals against the rest measure
use; `isRestFiniteOn_iff_measure_image_lt_top` gives the form without it, through
`MeasureTheory.toMeasurable`.

Mathlib candidate, with `MeasureTheory.Measure.PiFactor`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

namespace Measure

namespace PiFactor

universe w u v x

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {β : Type v} [MeasurableSpace β]
  {ν : Measure β} {κ : Type x} [Fintype κ]

/-- **The rests of the points of a set lie in a set of finite measure**: for a product factor `F`
of `μ` and a set `s` of points, the rests `(F.equiv a).2` of the points `a ∈ s` lie in a measurable
set of finite measure for the rest measure. -/
def IsRestFiniteOn (F : PiFactor.{w} μ ν κ) (s : Set α) : Prop :=
  ∃ R, MeasurableSet R ∧ F.restMeasure R < ∞ ∧ ∀ a ∈ s, (F.equiv a).2 ∈ R

variable {F : PiFactor.{w} μ ν κ} {s t : Set α}

/-- **The rests of the points of `s` lie in a set of finite measure iff they form a set of finite
outer measure** (`MeasureTheory.toMeasurable`). -/
theorem isRestFiniteOn_iff_measure_image_lt_top :
    F.IsRestFiniteOn s ↔ F.restMeasure ((fun a ↦ (F.equiv a).2) '' s) < ∞ := by
  refine ⟨fun ⟨R, _, hR, hs⟩ ↦ (measure_mono ?_).trans_lt hR, fun h ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hs a ha
  · refine ⟨toMeasurable F.restMeasure ((fun a ↦ (F.equiv a).2) '' s),
      measurableSet_toMeasurable _ _, ?_, fun a ha ↦ ?_⟩
    · rwa [measure_toMeasurable]
    · exact subset_toMeasurable _ _ ⟨a, ha, rfl⟩

/-- The property passes to smaller sets of points. -/
theorem IsRestFiniteOn.mono (h : F.IsRestFiniteOn t) (hst : s ⊆ t) : F.IsRestFiniteOn s :=
  let ⟨R, hRm, hR, ht⟩ := h
  ⟨R, hRm, hR, fun a ha ↦ ht a (hst ha)⟩

/-- The rests of the points of the empty set lie in the empty set. -/
@[simp]
theorem isRestFiniteOn_emptyset : F.IsRestFiniteOn ∅ :=
  ⟨∅, .empty, by simp, fun _ h ↦ h.elim⟩

/-- The property holds on a union if it holds on each part: the union of the sets of rests. -/
theorem IsRestFiniteOn.union (hs : F.IsRestFiniteOn s) (ht : F.IsRestFiniteOn t) :
    F.IsRestFiniteOn (s ∪ t) :=
  let ⟨R, hRm, hR, hsR⟩ := hs
  let ⟨R', hR'm, hR', htR'⟩ := ht
  ⟨R ∪ R', hRm.union hR'm, measure_union_lt_top hR hR', fun a ha ↦
    ha.elim (fun h ↦ .inl (hsR a h)) fun h ↦ .inr (htR' a h)⟩

/-- **A factor with a finite rest measure has rests of finite measure on every set.** -/
theorem isRestFiniteOn_of_isFiniteMeasure [IsFiniteMeasure F.restMeasure] (s : Set α) :
    F.IsRestFiniteOn s :=
  ⟨Set.univ, .univ, measure_lt_top _ _, fun _ _ ↦ Set.mem_univ _⟩

/-- **The factor without coordinates has rests of finite measure on exactly the sets of finite
outer measure**: its rest is the point itself. -/
theorem isRestFiniteOn_empty_iff [SFinite μ] [IsEmpty κ] :
    (empty μ ν : PiFactor μ ν κ).IsRestFiniteOn s ↔ μ s < ∞ := by
  rw [isRestFiniteOn_iff_measure_image_lt_top]
  exact Iff.of_eq (congrArg (· < ∞) (congrArg μ (Set.image_id' s)))

/-- The factor of `ν` with one coordinate has rests of finite measure on every set: its rest is a
point. -/
theorem isRestFiniteOn_unit [SigmaFinite ν] (s : Set β) :
    (unit.{w, v, x} ν).IsRestFiniteOn s :=
  ⟨Set.univ, .univ, measure_lt_top (dirac PUnit.unit) _, fun _ _ ↦ Set.mem_univ _⟩

/-- **Through a measure-preserving equivalence** `e`, the rests are those of the images under
`e`. -/
theorem isRestFiniteOn_comp_iff {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    {F : PiFactor.{w} μ' ν κ} {e : α ≃ᵐ α'} {he : MeasurePreserving e μ μ'} :
    (F.comp e he).IsRestFiniteOn s ↔ F.IsRestFiniteOn (e '' s) := by
  simp only [IsRestFiniteOn, Set.forall_mem_image]
  rfl

/-- **The factor of a product measure** `μ ⊗ μ'` has rests of finite measure on `s ×ˢ R'` if `F`
has them on `s` and `R'` has finite measure: the rest is the rest of `F` times the variable of
`μ'`. -/
theorem IsRestFiniteOn.prod [SigmaFinite ν] {α' : Type*} [MeasurableSpace α'] {μ' : Measure α'}
    [SFinite μ'] (h : F.IsRestFiniteOn s) {R' : Set α'} (hR' : μ' R' < ∞) :
    (F.prod μ').IsRestFiniteOn (s ×ˢ R') := by
  obtain ⟨R, hRm, hR, hs⟩ := h
  refine ⟨R ×ˢ toMeasurable μ' R', hRm.prod (measurableSet_toMeasurable _ _), ?_,
    fun a ha ↦ ⟨hs a.1 ha.1, subset_toMeasurable _ _ ha.2⟩⟩
  change (F.restMeasure.prod μ') _ < ∞
  rw [Measure.prod_prod, measure_toMeasurable]
  exact ENNReal.mul_lt_top hR hR'

/-- Reindexing the coordinates keeps the rests. -/
theorem isRestFiniteOn_reindex_iff [SigmaFinite ν] {κ' : Type*} [Fintype κ'] {e : κ ≃ κ'} :
    (F.reindex e).IsRestFiniteOn s ↔ F.IsRestFiniteOn s :=
  Iff.rfl

/-- **On a part of the coordinates**, for a finite measure `ν`, the rests are the other coordinates,
of finite measure, and the rests of `F`. -/
theorem IsRestFiniteOn.subtype [IsFiniteMeasure ν] (h : F.IsRestFiniteOn s) (p : κ → Prop)
    [DecidablePred p] : (F.subtype p).IsRestFiniteOn s := by
  obtain ⟨R, hRm, hR, hs⟩ := h
  refine ⟨Set.univ ×ˢ R, MeasurableSet.univ.prod hRm, ?_, fun a ha ↦ ⟨Set.mem_univ _, hs a ha⟩⟩
  change ((Measure.pi fun _ ↦ ν).prod F.restMeasure) _ < ∞
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) hR

/-- **The product of factors** has rests of finite measure on a product of sets on which the
factors have them: the rest is the family of the rests. -/
theorem IsRestFiniteOn.pi {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {μ : ∀ i, Measure (α i)} {κ : ι → Type*} [∀ i, Fintype (κ i)] [SigmaFinite ν]
    {F : ∀ i, PiFactor.{w} (μ i) ν (κ i)} [∀ i, SigmaFinite (F i).restMeasure]
    {S : ∀ i, Set (α i)} (h : ∀ i, (F i).IsRestFiniteOn (S i)) :
    (PiFactor.pi F).IsRestFiniteOn (Set.univ.pi S) := by
  choose R hRm hR hS using h
  refine ⟨Set.univ.pi R, MeasurableSet.univ_pi hRm, ?_, fun a ha i _ ↦ hS i (a i) (ha i trivial)⟩
  change (Measure.pi fun i ↦ (F i).restMeasure) _ < ∞
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top fun i _ ↦ hR i

end PiFactor

end Measure

end MeasureTheory
