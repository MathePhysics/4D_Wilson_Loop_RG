module

public import CoreLean.WilsonLoop.Core.MatchedTerms
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The term without large fields under one step of a run

[WL] `sec:reference-gas` and `prop:interior-groups` use the term `ℓ₀` with every small-field
region equal to the torus. This file follows its label through `𝐑 F T` for any run data.

## Main statements

* `RunData.isSome_stepData_and_nonempty_of_next` recovers the existence of step data and a
  parent from an index after the operation.
* `DensityTerm.ComponentForm.HasROperationData.of_noLargeFields` gives the operation data of
  a term without large fields, even if other terms are dropped.
* `RunData.exists_noLargeFields_next` carries a flat term through a step with data.

## Implementation notes

When the step has data, each flat parent has exactly one flat child in the fresh density
(`Label.existsUnique_stepTermIndex_newΛ_eq_univ`). The operation can also produce the same
label from other terms, so the conclusion concerns existence only.

## References

* [WL] `sec:reference-gas`, `prop:interior-groups`.
* Core `def:step-regions`(vi), `def:r-operation`, `thm:r-operation`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- A term without large fields has operation data for any selection of small and old
components (Core `thm:r-operation`(i)). There are no such components, and the trivial block
field gives a field of the term by the splitting of its component form. -/
theorem DensityTerm.ComponentForm.HasROperationData.of_noLargeFields
    {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}
    {S : Finset (Finset (C.pi n t.label.ord_le).Idx)} (f : t.ComponentForm)
    (ht : t.label.NoLargeFields) (hS : S ⊆ t.label.smallOldComponents P.toOperationParams) :
    f.HasROperationData P S hL 𝔫 s := by
  have hZ := Label.noLargeFields_iff_Z_eq_empty.1 ht
  have : Nonempty t.Field := ⟨(t.blockEquiv hZ ⟨f⟩).symm 1⟩
  apply of_eq_empty f
  exact Finset.subset_empty.1 (hS.trans (Label.smallOldComponents_eq_empty_of_Z_eq_empty hZ).subset)

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
  {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}

/-- A term after the operation comes from a fresh term (Core `thm:r-operation`(i)).
Its index gives both the existence of step data and a parent in the old density.
Without step data the fresh density has no indices. -/
theorem isSome_stepData_and_nonempty_of_next (i : (𝔇.next f hk 𝔥 a).Index) :
    (𝔇.stepData f hk).isSome ∧ Nonempty ϱ.Index :=
  Density.forall_stepOpt (o := 𝔇.stepData f hk)
    (p := fun o _ ↦ o.isSome ∧ Nonempty ϱ.Index) (fun _ _ j ↦ ⟨rfl, ⟨j.1⟩⟩) i.1.1

/-- A flat term has a flat child in `𝐑 F T ϱ` whenever the step has data
([WL] `sec:reference-gas`, Core `def:step-regions`(vi), `thm:r-operation`(i)).
The step takes the index `(𝕋, ∅, 𝕋)` and the operation keeps the resulting label. -/
theorem exists_noLargeFields_next (hσ : (𝔇.stepData f hk).isSome) {i : ϱ.Index}
    (hi : (ϱ.term i).label.NoLargeFields) :
    ∃ p, ((𝔇.next f hk 𝔥 a).term p).label.NoLargeFields := by
  obtain ⟨j, hj⟩ := Density.exists_label_term_stepOpt_eq_top hσ a
    (Label.noLargeFields_iff_eq_top.1 hi)
  have hJ : (𝔇.freshForm f hk a j).HasROperationData (𝔇.op (n + 1))
      (𝔇.oldComponents f hk 𝔥 a j) 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s :=
    DensityTerm.ComponentForm.HasROperationData.of_noLargeFields _
      (Label.noLargeFields_iff_eq_top.2 hj) (Density.markedOldComponents_subset j)
  let p : (𝔇.next f hk 𝔥 a).Index := ⟨⟨j, hJ⟩, fun _ ↦ 1, default⟩
  refine ⟨p, Label.noLargeFields_iff_eq_top.2 ?_⟩
  apply Density.label_term_rCoreMeanOn_of_eq_top
  exact hj

end RunData

end CoreLean.WilsonLoop
