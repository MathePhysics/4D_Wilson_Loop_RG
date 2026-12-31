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
  it gives the matching (`StoppingTerms.Matching.ofLabels`);
* every label of run B with no large field at the scale `e` of run B is the shift of a label of
  run A (`StoppingTerms.HasUnshiftedLabels A B e`). This is the coverage condition
  `StoppingTerms.Matching.Covers` for the label version of `lem:matched-decomposition`.

The second half is false at `e = 1` for these labels. A treatment of the second class can erase
the large field at the extra step while preserving its history in a relic
(Supplement `S-def:matched-terms`(iii)). For a construction one can take `e` one more than the
largest depth of the operations of run B (`ZeroCouplingSetting.WLConstruction.hasUnshiftedLabels`).

## Main definitions

* `StoppingTerms.HasShiftedLabels A B`, `StoppingTerms.HasUnshiftedLabels A B e`: the two halves.

## Main statements

* `StoppingTerms.Matching.hasShiftedLabels`, `StoppingTerms.Matching.Covers.hasUnshiftedLabels`:
  a matching gives the first half, and the second when it covers the labels.
* `StoppingTerms.Matching.ofLabels`, `StoppingTerms.Matching.covers_ofLabels`: when the cube system
  of run B is a shift of that of run A and the labels of run A determine its terms, the shifts
  of the labels are a matching, which covers the labels of the second half.
* `StoppingTerms.exists_covers_iff`: there is a matching which covers the terms without large
  fields at the scale `e ≥ 1` iff both halves hold.

## References

* [WL] `sec:matched-decomposition`, `lem:matched-decomposition`.
* Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
* Core `lem:relic-reach`, `lem:operation-gluing`, `thm:r-operation`.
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

/-- **Every label of run B with no large field at the scale `e` is the shift of a label of
run A.** In [WL] `lem:matched-decomposition`, every unmatched term has a component at the
stopping step which "descends from a region born at the shared scale `0`". This is birth by
descent through relics (Supplement `S-def:matched-terms`(iii)).

The assertion for labels is false at `e = 1` (`StoppingTerms.Matching.Covers`). For a
construction it holds at `e` one more than the largest depth of run B's operations
(`ZeroCouplingSetting.WLConstruction.hasUnshiftedLabels`). -/
def HasUnshiftedLabels (e : ℕ) : Prop :=
  ∀ ℓ', (B.label ℓ').Z e = ∅ → ∃ ℓ, (A.label ℓ).AgreeShifted (B.label ℓ')

variable {A B}

/-- The second half for a scale gives it for every larger scale (`Label.Z_mono`). -/
theorem HasUnshiftedLabels.mono {e e' : ℕ} (h : A.HasUnshiftedLabels B e) (he : e ≤ e') :
    A.HasUnshiftedLabels B e' :=
  fun ℓ' hℓ' ↦ h ℓ' (Finset.subset_empty.1 (((B.label ℓ').Z_mono he).trans hℓ'.subset))

/-- A matching shifts every label of run A to a label of run B. -/
theorem Matching.hasShiftedLabels (M : A.Matching B) : A.HasShiftedLabels B :=
  fun ℓ ↦ ⟨M ℓ, M.label_agree ℓ, M.Z_one_eq_empty ℓ⟩

/-- A matching which covers the terms of run B without large fields at the scale `e` has every
label of run B without large fields there in its range. -/
theorem Matching.Covers.hasUnshiftedLabels {M : A.Matching B} {e : ℕ} (h : M.Covers e) :
    A.HasUnshiftedLabels B e := fun ℓ' h' ↦
  let ⟨ℓ, hℓ⟩ := h ℓ' h'
  ⟨ℓ, hℓ ▸ M.label_agree ℓ⟩

/-- **The matching of the terms of two runs from their labels** ([WL]
`lem:matched-decomposition`): if the cube system of run B is a shift of that of run A
(`lem:shared-parameters`(i)) and the labels of run A determine its terms, the term of run B whose
label is the shift of the label of a term of run A (`HasShiftedLabels`) is a matching.  It is
injective because the label of run A is fixed by that of run B
(`Label.AgreeShifted.left_unique`), and sends `ℓ₀` to `ℓ₀` because the shift of a label without
large fields has none (`Label.AgreeShifted.Z_eq_empty`). -/
def Matching.ofLabels (hC : A.cubeSystem.IsShift B.cubeSystem) (hA : Function.Injective A.label)
    (h : A.HasShiftedLabels B) : A.Matching B where
  toFun ℓ := (h ℓ).choose
  injective' ℓ₁ ℓ₂ h₁₂ := hA <| Label.AgreeShifted.left_unique hC (h ℓ₁).choose_spec.1 <| by
    simp only at h₁₂
    exact h₁₂ ▸ (h ℓ₂).choose_spec.1
  label_agree' ℓ := (h ℓ).choose_spec.1
  map_trivialTerm' := (B.Z_eq_empty_iff _).1 <| (h A.trivialTerm).choose_spec.1.Z_eq_empty
    (h A.trivialTerm).choose_spec.2 ((A.Z_eq_empty_iff _).2 rfl)
  Z_one_eq_empty' ℓ := (h ℓ).choose_spec.2

/-- **The matching from the labels covers the labels of the second half** when the labels of run B
determine its terms: a label of run B without large fields at the scale `e ≥ 1` has none at the
extra step, and the shift of a label of run A with this property is unique
(`Label.AgreeShifted.right_unique`). -/
theorem Matching.covers_ofLabels (hC : A.cubeSystem.IsShift B.cubeSystem)
    (hA : Function.Injective A.label) (hB : Function.Injective B.label) (h : A.HasShiftedLabels B)
    {e : ℕ} (he : 1 ≤ e) (h' : A.HasUnshiftedLabels B e) : (Matching.ofLabels hC hA h).Covers e :=
  fun ℓ' h₁ ↦
    let ⟨ℓ, hℓ⟩ := h' ℓ' h₁
    ⟨ℓ, hB <| (h ℓ).choose_spec.1.right_unique hℓ (h ℓ).choose_spec.2
      (Finset.subset_empty.1 (((B.label ℓ').Z_mono he).trans h₁.subset))⟩

/-- **There is a matching of the terms of two runs which covers the terms of run B without large
fields at the scale `e ≥ 1` iff the labels of each run are the shifts of those of the other**
([WL] `lem:matched-decomposition`, Supplement `S-lem:matched-terms`), when the cube system of run B
is a shift of that of run A and the labels of each run determine its terms (as for the runs of a
construction, `ZeroCouplingSetting.WLConstruction.label_stoppingTerms_injective`). -/
theorem exists_covers_iff (hC : A.cubeSystem.IsShift B.cubeSystem)
    (hA : Function.Injective A.label) (hB : Function.Injective B.label) {e : ℕ} (he : 1 ≤ e) :
    (∃ M : A.Matching B, M.Covers e) ↔ A.HasShiftedLabels B ∧ A.HasUnshiftedLabels B e :=
  ⟨fun ⟨M, hM⟩ ↦ ⟨M.hasShiftedLabels, hM.hasUnshiftedLabels⟩,
    fun h ↦ ⟨.ofLabels hC hA h.1, Matching.covers_ofLabels hC hA hB h.1 he h.2⟩⟩

end StoppingTerms

end WilsonLoop

end CoreLean
