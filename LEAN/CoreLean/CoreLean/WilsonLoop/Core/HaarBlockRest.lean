module

public import CoreLean.WilsonLoop.Core.StepHaarBlock
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiFactorRest
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# Haar blocks whose rests are of finite measure on a set of fields

A block of the Haar distributed data of a component `X` of a term
(`DensityTerm.ComponentForm.HaarBlock`) splits the reference measure `τ_X` of the fields of `X`
into Haar measures on the data of the block and a measure on the rest.  The rest carries the
outer variables `A'_j` of the steps with the Lebesgue measure, so its measure is infinite; the
integral of a component in the coordinates of the stages (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v)) is with respect to a finite measure
because on the support of the integrand the rests lie in a set of finite measure, the outer
variables in the balls `g_j ‖A'_j(b)‖ < 1/64` of the steps.

This file states the property for a block and a set of fields (`HaarBlock.IsRestFiniteOn`), as the
property `Measure.PiFactor.IsRestFiniteOn` of the factor of the block on the fields of `X` at the
fields of the set, and carries it through the constructions of blocks: the empty block, whose rest
is all of `τ_X`; reindexing; the passage to a part of the bonds, the other Haar distributed data
joining the rest with their probability measures; and a further factor of the integrand.

## Main definitions

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.HaarBlock.IsRestFiniteOn`: the rests of a block
  at the fields of a set lie in a measurable set of finite measure.

## Main statements

* `DensityTerm.ComponentForm.HaarBlock.isRestFiniteOn_empty_iff`: the empty block has the property
  on a set iff the fields of `X` at its fields have finite outer measure for `τ_X`.
* `DensityTerm.ComponentForm.HaarBlock.IsRestFiniteOn.comap`: a block along an injective map of the
  indices keeps the property.

## References

* Core, `def:density`(iv), `def:step-operation`, `thm:r-operation`(v), `lem:stage-coordinates`(iii).
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace DensityTerm.ComponentForm.HaarBlock

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}
  {t : CoreTerm C G n} {f : t.ComponentForm} {X : t.label.largeComponents} {κ : Type} [Fintype κ]
  {bond : κ → C.toScales.Bond}

/-- **The rests of a block lie in a set of finite measure on a set `s` of fields** (Core,
`def:step-operation`, `thm:r-operation`(v)): the rests of the fields of `X` at the fields of `s`
lie in a measurable set of finite measure (`Measure.PiFactor.IsRestFiniteOn`).  For `s` the support
of the integrand of a term of the construction, it is the restriction of the outer variables
`A'_j`, the coordinates of the rest with an infinite measure, to the balls `g_j ‖A'(b)‖ < 1/64`. -/
def IsRestFiniteOn (B : f.HaarBlock X κ bond) (s : Set t.Field) : Prop :=
  B.factor.IsRestFiniteOn ((fun y ↦ (f.split y).2 X) '' s)

variable {B : f.HaarBlock X κ bond} {s s' : Set t.Field}

/-- The rests of the fields of `s` lie in a measurable set `R'` of finite measure. -/
theorem isRestFiniteOn_iff : B.IsRestFiniteOn s ↔
    ∃ R', MeasurableSet R' ∧ B.factor.restMeasure R' < ∞ ∧
      ∀ y ∈ s, (B.factor.equiv ((f.split y).2 X)).2 ∈ R' := by
  simp only [IsRestFiniteOn, Measure.PiFactor.IsRestFiniteOn, Set.forall_mem_image]

/-- The property passes to smaller sets of fields. -/
theorem IsRestFiniteOn.mono (h : B.IsRestFiniteOn s') (hs : s ⊆ s') : B.IsRestFiniteOn s :=
  Measure.PiFactor.IsRestFiniteOn.mono h (Set.image_mono hs)

/-- The rests of a block whose rest measure is finite lie in a set of finite measure on every set
of fields. -/
theorem isRestFiniteOn_of_isFiniteMeasure [IsFiniteMeasure B.factor.restMeasure]
    (s : Set t.Field) : B.IsRestFiniteOn s :=
  Measure.PiFactor.isRestFiniteOn_of_isFiniteMeasure _

/-- **The block without bonds has rests of finite measure on a set of fields iff the fields of `X`
at these fields have finite outer measure for `τ_X`**: its rest is all of the fields of `X`. -/
theorem isRestFiniteOn_empty_iff [IsEmpty κ] :
    (empty : f.HaarBlock X κ bond).IsRestFiniteOn s ↔ f.τ X ((fun y ↦ (f.split y).2 X) '' s) < ∞ :=
  Measure.PiFactor.isRestFiniteOn_empty_iff

/-- Reindexing the bonds of a block keeps its rests. -/
theorem IsRestFiniteOn.reindex (h : B.IsRestFiniteOn s) {κ' : Type} [Fintype κ'] (e : κ ≃ κ') :
    (B.reindex e).IsRestFiniteOn s :=
  Measure.PiFactor.isRestFiniteOn_reindex_iff.2 h

/-- **A block on a part of its bonds keeps the property**: the other Haar distributed data join the
rest, with their probability measures. -/
theorem IsRestFiniteOn.subtype (h : B.IsRestFiniteOn s) (p : κ → Prop) [DecidablePred p] :
    (B.subtype p).IsRestFiniteOn s :=
  Measure.PiFactor.IsRestFiniteOn.subtype h p

/-- **A block along an injective map of the indices keeps the property** (`subtype`, `reindex`). -/
theorem IsRestFiniteOn.comap (h : B.IsRestFiniteOn s) {κ' : Type} [Fintype κ'] (e : κ' → κ)
    (he : Function.Injective e) {bond' : κ' → C.toScales.Bond} (hb : ∀ k, bond (e k) = bond' k) :
    (B.comap e he hb).IsRestFiniteOn s := by
  classical
  exact Measure.PiFactor.isRestFiniteOn_reindex_iff.2 (h.subtype _)

/-- **A further factor in the integrand keeps the property**: it changes neither the fields nor
the block. -/
theorem IsRestFiniteOn.mulIntegrand (h : B.IsRestFiniteOn s) (W : t.Field → ℂ)
    (hW : Measurable W) : (B.mulIntegrand W hW).IsRestFiniteOn s :=
  h

end DensityTerm.ComponentForm.HaarBlock

end WilsonLoop

end CoreLean
