module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The unique points of the sections of a closed relation

Let `Γ ⊆ X × Y` be closed, with `Y` compact and metrizable.  The parameters `x` whose section
`{y | (x, y) ∈ Γ}` is a single point form a Borel set, and a map which picks that point where it is
unique, and agrees with a Borel map elsewhere, is Borel: on the set of uniqueness its preimages of
closed sets are projections of closed sets along the compact space `Y`.  No selection theorem is
needed.

## Main statements

* `isClosed_setOf_exists_mem_of_isClosed`: the parameters with a nonempty section form a closed set.
* `measurableSet_setOf_existsUnique_of_isClosed`: the parameters whose section is a single point
  form a Borel set (the difference of a closed set and of an `F_σ`).
* `measurable_of_existsUnique_of_isClosed`: a map which picks the unique point of the section where
  there is one, and is a Borel map elsewhere, is Borel.

## Implementation notes

Mathlib candidates, next to `isClosedMap_fst_of_compactSpace`.  The set of parameters with at
least two points in the section is the union, over the closed sets `F n` whose union is the
complement of the diagonal of `Y` (`IsClosed.isGδ` in the metrizable space `Y × Y`), of the
projections of the closed sets `{(x, y, y') | (y, y') ∈ F n, (x, y), (x, y') ∈ Γ}`.  Compare
`measurable_of_unique_mem_measurableSet` (ForMathlib/MeasureTheory/BorelGraph.lean), which asks
the set of uniqueness to be measurable and the spaces to be standard Borel.

In the project this gives the measurability of the background of the box `V^r_Λ`
(`CubeTestParams.measurable_boxBackground_of_isClosed`).
-/

@[expose] public section

open Set Function TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {Γ : Set (X × Y)}

/-- **The parameters with a nonempty section of a closed relation form a closed set**, the
projection of the relation along the compact space `Y`. -/
theorem isClosed_setOf_exists_mem_of_isClosed (hΓ : IsClosed Γ) :
    IsClosed {x | ∃ y, (x, y) ∈ Γ} := by
  convert isClosedMap_fst_of_compactSpace (X := X) (Y := Y) _ hΓ using 1
  ext x
  simp

/-- The parameters whose section of a closed relation meets a closed set form a closed set. -/
theorem isClosed_setOf_exists_mem_inter_of_isClosed (hΓ : IsClosed Γ) {F : Set Y}
    (hF : IsClosed F) : IsClosed {x | ∃ y ∈ F, (x, y) ∈ Γ} := by
  convert isClosed_setOf_exists_mem_of_isClosed (hΓ.inter (isClosed_univ.prod hF))
  simp [and_comm]

variable [MetrizableSpace Y]

/-- The parameters whose section of a closed relation has at least two points form an `F_σ`,
hence a Borel set. -/
theorem measurableSet_setOf_exists_ne_of_isClosed [MeasurableSpace X] [OpensMeasurableSpace X]
    (hΓ : IsClosed Γ) :
    MeasurableSet {x | ∃ y y', y ≠ y' ∧ (x, y) ∈ Γ ∧ (x, y') ∈ Γ} := by
  obtain ⟨U, hU, hΔ⟩ := (isClosed_diagonal (X := Y)).isGδ.eq_iInter_nat
  have hΓ₂ : IsClosed {p : X × Y × Y | (p.1, p.2.1) ∈ Γ ∧ (p.1, p.2.2) ∈ Γ} :=
    (hΓ.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
      (hΓ.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have h : {x | ∃ y y', y ≠ y' ∧ (x, y) ∈ Γ ∧ (x, y') ∈ Γ} =
      ⋃ n, {x | ∃ q ∈ (U n)ᶜ, (x, q) ∈ {p : X × Y × Y | (p.1, p.2.1) ∈ Γ ∧ (p.1, p.2.2) ∈ Γ}} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_compl_iff, Prod.exists]
    constructor
    · rintro ⟨y, y', hne, hy, hy'⟩
      have : (y, y') ∉ ⋂ n, U n := hΔ ▸ hne
      obtain ⟨n, hn⟩ := by simpa using this
      exact ⟨n, y, y', hn, hy, hy'⟩
    · rintro ⟨n, y, y', hn, hy, hy'⟩
      refine ⟨y, y', fun he ↦ hn ?_, hy, hy'⟩
      have : (y, y') ∈ diagonal Y := he
      rw [hΔ] at this
      exact mem_iInter.1 this n
  rw [h]
  exact .iUnion fun n ↦
    (isClosed_setOf_exists_mem_inter_of_isClosed hΓ₂ (hU n).isClosed_compl).measurableSet

/-- **The parameters whose section of a closed relation is a single point form a Borel set.** -/
theorem measurableSet_setOf_existsUnique_of_isClosed [MeasurableSpace X] [OpensMeasurableSpace X]
    (hΓ : IsClosed Γ) : MeasurableSet {x | ∃! y, (x, y) ∈ Γ} := by
  have h : {x | ∃! y, (x, y) ∈ Γ} =
      {x | ∃ y, (x, y) ∈ Γ} \ {x | ∃ y y', y ≠ y' ∧ (x, y) ∈ Γ ∧ (x, y') ∈ Γ} := by
    ext x
    simp only [mem_ofPred_eq, mem_sdiff, not_exists, not_and]
    refine ⟨fun ⟨y, hy, hu⟩ ↦ ⟨⟨y, hy⟩, fun z z' hne hz hz' ↦ hne ((hu z hz).trans
      (hu z' hz').symm)⟩, fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, fun z hz ↦ ?_⟩⟩
    by_contra hne
    exact h z y hne hz hy
  rw [h]
  exact (isClosed_setOf_exists_mem_of_isClosed hΓ).measurableSet.diff
    (measurableSet_setOf_exists_ne_of_isClosed hΓ)

/-- **A map which picks the unique point of the section of a closed relation is Borel**, if it is
a Borel map `g` where the section is not a single point: its preimage of a closed set `F` is the
set of the parameters of uniqueness whose section meets `F`, a closed set, together with the
preimage under `g`, off the set of uniqueness. -/
theorem measurable_of_existsUnique_of_isClosed [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (hΓ : IsClosed Γ) {f g : X → Y} (hg : Measurable g)
    (hf : ∀ x, (∃! y, (x, y) ∈ Γ) → (x, f x) ∈ Γ) (hfg : ∀ x, ¬(∃! y, (x, y) ∈ Γ) → f x = g x) :
    Measurable f := by
  set E := {x | ∃! y, (x, y) ∈ Γ}
  have hE : MeasurableSet E := measurableSet_setOf_existsUnique_of_isClosed hΓ
  refine measurable_of_isClosed fun F hF ↦ ?_
  have h : f ⁻¹' F = (E ∩ {x | ∃ y ∈ F, (x, y) ∈ Γ}) ∪ (Eᶜ ∩ g ⁻¹' F) := by
    ext x
    by_cases hx : x ∈ E
    · simp only [mem_preimage, mem_union, mem_inter_iff, hx, mem_ofPred_eq, true_and,
        mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨f x, h, hf x hx⟩, fun ⟨y, hyF, hy⟩ ↦ (hx.unique hy (hf x hx)) ▸ hyF⟩
    · simp [hx, hfg x hx]
  rw [h]
  exact (hE.inter (isClosed_setOf_exists_mem_inter_of_isClosed hΓ hF).measurableSet).union
    (hE.compl.inter (hg hF.measurableSet))
