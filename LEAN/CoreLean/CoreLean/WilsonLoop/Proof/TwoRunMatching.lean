module

public import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# The matching of the labelled terms of two runs from their labels

[WL] `lem:matched-decomposition` (with Supplement `S-lem:matched-terms`) matches the terms of run A
at its stopping step `K'` with those of run B at `K' + 1` whose choices at the extra step are
trivial, by the choices at the shared scales; matched terms have the same labels at the shared
scales (`Label.AgreeShifted`, `Core/LabelShift.lean`).  The labels determine the terms of a
density (`Density.labelledTerms`), and two labels which agree at the shared scales determine each
other (`Label.AgreeShifted.left_unique`, and `Label.AgreeShifted.right_unique` when the extra step
of run B is trivial, `Proof/SharedScales.lean`): agreement at the shared scales is the graph of
the shift of a label of run A to a label of run B with a trivial extra step.  So the matching of
the terms of two runs is a statement about their labels alone, in two halves:

* every label of run A has a shift among the labels of run B (`StoppingTerms.HasShiftedLabels`):
  the first half of `lem:matched-decomposition`, Supplement `S-lem:matched-terms` at the order `K'`;
* every label of run B with no large field at the extra step is the shift of a label of run A
  (`StoppingTerms.HasUnshiftedLabels`): the last sentence of `lem:matched-decomposition`, in
  contrapositive, **tentatively** (`StoppingTerms.Matching`, Core `lem:relic-reach`(i)).

## Main definitions

* `StoppingTerms.HasShiftedLabels A B`, `StoppingTerms.HasUnshiftedLabels A B`: the two halves.

## Main statements

* `StoppingTerms.Matching.hasShiftedLabels`, `StoppingTerms.Matching.hasUnshiftedLabels`: a
  matching gives both halves.
* `StoppingTerms.nonempty_matching_iff`: when the cube system of run B is a shift of that of run A
  and the labels of each run determine its terms, there is a matching iff both halves hold.

## References

* [WL] `sec:matched-decomposition`, `lem:matched-decomposition`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* Core `lem:relic-reach`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L K' : ℕ} (A : StoppingTerms W L K') (B : StoppingTerms W' L (K' + 1))

/-- **Every label of run A has a shift among the labels of run B** ([WL]
`lem:matched-decomposition`, first sentence, with Supplement `S-lem:matched-terms` at the order
`K'`): for every term of run A there is a term of run B with no large field at the extra step,
`Z^B_1 = ∅`, whose label agrees with that of the term of run A at the shared scales
(`Label.AgreeShifted`).  The term of run B is unique when the labels of run B determine its terms
(`Label.AgreeShifted.right_unique`). -/
def HasShiftedLabels : Prop :=
  ∀ ℓ, ∃ ℓ', (A.label ℓ).AgreeShifted (B.label ℓ') ∧ (B.label ℓ').Z 1 = ∅

/-- **Every label of run B with no large field at the extra step is the shift of a label of run
A** ([WL] `lem:matched-decomposition`, last sentence, in contrapositive: "every other term of run B
has a component of its region of large fields at the stopping step which contains a region born at
the shared scale `0`").  **Tentative**: an operation sets `Λ_j ∪ 𝒵` at the scales `j < n`
(Core `lem:relic-reach`(i)), so that a term of run B whose extra step was not trivial may have
`Z^B_1 = ∅` at the stopping step (see `StoppingTerms.Matching`). -/
def HasUnshiftedLabels : Prop :=
  ∀ ℓ', (B.label ℓ').Z 1 = ∅ → ∃ ℓ, (A.label ℓ).AgreeShifted (B.label ℓ')

variable {A B}

/-- A matching shifts every label of run A to a label of run B. -/
theorem Matching.hasShiftedLabels (M : A.Matching B) : A.HasShiftedLabels B :=
  fun ℓ ↦ ⟨M ℓ, M.label_agree ℓ, M.Z_one_eq_empty ℓ⟩

/-- A matching has every label of run B with no large field at the extra step in its range. -/
theorem Matching.hasUnshiftedLabels (M : A.Matching B) : A.HasUnshiftedLabels B := fun ℓ' h ↦
  let ⟨ℓ, hℓ⟩ := M.mem_range_of_Z_one_eq_empty ℓ' h
  ⟨ℓ, hℓ ▸ M.label_agree ℓ⟩

/-- **The matching of the terms of two runs from their labels** ([WL]
`lem:matched-decomposition`): if the cube system of run B is a shift of that of run A
(`lem:shared-parameters`(i)) and the labels of each run determine its terms, the term of run B
whose label is the shift of the label of a term of run A (`HasShiftedLabels`) is a matching once
every label of run B with no large field at the extra step is such a shift
(`HasUnshiftedLabels`).  It is injective because the label of run A is fixed by that of run B
(`Label.AgreeShifted.left_unique`), and sends `ℓ₀` to `ℓ₀` because the shift of a label without
large fields has none (`Label.AgreeShifted.Z_eq_empty`). -/
def Matching.ofLabels (hC : A.cubeSystem.IsShift B.cubeSystem) (hA : Function.Injective A.label)
    (hB : Function.Injective B.label) (h : A.HasShiftedLabels B) (h' : A.HasUnshiftedLabels B) :
    A.Matching B where
  toFun ℓ := (h ℓ).choose
  injective' ℓ₁ ℓ₂ h₁₂ := hA <| Label.AgreeShifted.left_unique hC (h ℓ₁).choose_spec.1 <| by
    simp only at h₁₂
    exact h₁₂ ▸ (h ℓ₂).choose_spec.1
  label_agree' ℓ := (h ℓ).choose_spec.1
  map_trivialTerm' := (B.Z_eq_empty_iff _).1 <| (h A.trivialTerm).choose_spec.1.Z_eq_empty
    (h A.trivialTerm).choose_spec.2 ((A.Z_eq_empty_iff _).2 rfl)
  Z_one_eq_empty' ℓ := (h ℓ).choose_spec.2
  mem_range_of_Z_one_eq_empty' ℓ' h₁ :=
    let ⟨ℓ, hℓ⟩ := h' ℓ' h₁
    ⟨ℓ, hB <| (h ℓ).choose_spec.1.right_unique hℓ (h ℓ).choose_spec.2 h₁⟩

/-- **There is a matching of the terms of two runs iff the labels of each run are the shifts of
those of the other** ([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`), when the
cube system of run B is a shift of that of run A and the labels of each run determine its terms
(as for the runs of a construction,
`ZeroCouplingSetting.WLConstruction.label_stoppingTerms_injective`). -/
theorem nonempty_matching_iff (hC : A.cubeSystem.IsShift B.cubeSystem)
    (hA : Function.Injective A.label) (hB : Function.Injective B.label) :
    Nonempty (A.Matching B) ↔ A.HasShiftedLabels B ∧ A.HasUnshiftedLabels B :=
  ⟨fun ⟨M⟩ ↦ ⟨M.hasShiftedLabels, M.hasUnshiftedLabels⟩,
    fun h ↦ ⟨.ofLabels hC hA hB h.1 h.2⟩⟩

end StoppingTerms

end WilsonLoop

end CoreLean
