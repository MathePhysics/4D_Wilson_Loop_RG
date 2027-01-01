module

public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# Deleting groups of a dressed loop — [WL] `eq:dressed-loop`

## Main definitions

`FullDressedLoopForm.keepGroups` replaces the group set by a set `S`, keeping the ambient
incompatibility relation of [WL] `def:groups-of-step` and all evaluation data.

## Main statements

* `FullDressedLoopForm.familyTerm_keepGroups` identifies the new summands with the old
  summands restricted to finite subsets of `S` when the activities of the deleted groups made
  at the current step vanish.
* `FullDressedLoopForm.value_keepGroups` gives equality of the values at the fields where the
  deleted insertions vanish.
* `FullDressedLoopForm.keepGroups_interaction_and_value` gives equality of the interactions
  and, at fields where the deleted insertions vanish, equality of the values.

## Implementation notes

Use the activities extended by zero on the ambient type of groups for the reference gas
([WL] `sec:reference-gas`, `eq:interaction-ratio`). Multilinearity of the words
([WL] `sec:dressed-loops`(c)) gives equality term by term at the specified fields.
No rearrangement of the family sum is needed.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ}

namespace DressedLoopForm

variable (F : DressedLoopForm t γ (d := d)) [Fintype κ] (π : ∀ i, UnitaryRep G (d i))
  (a : ℂ) (hG : G.LieInput) (x : t.Field)

/-- The word of a family vanishes if any member has zero insertion at the given field
([WL] `sec:dressed-loops`(c)). -/
theorem word_eq_zero_of_insertionAt_eq_zero {B : Finset (TermGroup C γ t.label.ord_le)}
    (hB : F.IsFamily B) {W} (hW : W ∈ B) (hzero : F.insertionAt a hG x W = 0) :
    F.word π a hG x hB = 0 := by
  unfold word
  exact ContinuousMultilinearMap.map_coord_zero _ (⟨W, hW⟩ : B) hzero

/-- In [WL] `eq:dressed-loop`, if the insertions outside `S` vanish at `x`, only families
contained in `S` contribute at `x`. This also holds for the term of the empty family. -/
theorem indicator_familyTerm_eq_self (S : Set (TermGroup C γ t.label.ord_le))
    (hzero : ∀ W ∈ F.groups, W ∉ S → F.insertionAt a hG x W = 0) :
    {B : Finset _ | (B : Set _) ⊆ S}.indicator (F.familyTerm π a hG x) =
      F.familyTerm π a hG x := by
  apply Set.indicator_eq_self.mpr
  intro B hB W hW
  by_contra hWS
  apply hB
  unfold familyTerm
  split_ifs with h
  · rw [F.word_eq_zero_of_insertionAt_eq_zero π a hG x h hW (hzero W (h.1 hW) hWS),
      mul_zero]
  · rfl

end DressedLoopForm

namespace FullDressedLoopForm

variable (F : FullDressedLoopForm t γ (d := d)) (S : Set (TermGroup C γ t.label.ord_le))

/-- Replace only the set of groups in [WL] `sec:dressed-loops`(a). All group data, including
compatibility on the ambient type, stay fixed. -/
def keepGroups : FullDressedLoopForm t γ (d := d) :=
  { F with groups := S }

@[simp]
theorem groups_keepGroups : (F.keepGroups S).groups = S :=
  rfl

/-- A family survives restriction exactly when all its members do
([WL] `sec:dressed-loops`(a), `def:groups-of-step`). -/
theorem isFamily_keepGroups_iff (hS : S ⊆ F.groups) {B : Finset (TermGroup C γ t.label.ord_le)} :
    (F.keepGroups S).IsFamily B ↔ F.IsFamily B ∧ (B : Set _) ⊆ S :=
  ⟨fun h ↦ ⟨⟨h.1.trans hS, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩

/-- The groups of the reference gas after restriction are the surviving groups made
at the current step ([WL] `sec:reference-gas`). -/
theorem madeGroups_keepGroups (hS : S ⊆ F.groups) :
    (F.keepGroups S).madeGroups = S ∩ F.madeGroups := by
  ext W
  rw [DressedLoopForm.mem_madeGroups, F.groups_keepGroups, Set.mem_inter_iff,
    DressedLoopForm.mem_madeGroups]
  exact ⟨fun h ↦ ⟨h.1, hS h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

section

variable (hS : S ⊆ F.groups) (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0)
include hS hc

/-- Deleting groups, those made at the current step having zero activity, leaves the activities
extended by zero unchanged ([WL] `sec:reference-gas`). -/
theorem madeGroups_indicator_keepGroups :
    (F.keepGroups S).madeGroups.indicator (F.keepGroups S).subtracted =
      F.madeGroups.indicator F.subtracted := by
  rw [F.madeGroups_keepGroups S hS, ← Set.indicator_indicator]
  apply Set.indicator_eq_self.mpr
  intro W hW
  obtain ⟨hm, hne⟩ := Set.indicator_apply_ne_zero.mp hW
  exact by_contra fun h ↦ hne (hc W hm h)

/-- All cluster numbers in [WL] `eq:interaction-ratio` agree after deletion of groups, if the
deleted groups made at the current step have zero activity, on the same ambient type of
multisets. -/
theorem clusterNumber_keepGroups :
    (F.keepGroups S).clusterNumber = F.clusterNumber := by
  funext Γ
  unfold DressedLoopForm.clusterNumber
  rw [F.madeGroups_indicator_keepGroups S hS hc]
  rfl

/-- Deleting groups, those made at the current step having zero activity, preserves the
interaction of [WL] `eq:interaction-ratio` on every finite set of groups. -/
theorem interaction_keepGroups :
    (F.keepGroups S).interaction = F.interaction := by
  funext B
  unfold DressedLoopForm.interaction
  rw [F.clusterNumber_keepGroups S hS hc]
  rfl

end

variable [Fintype κ] (π : ∀ i, UnitaryRep G (d i)) (a : ℂ) (hG : G.LieInput)
  (hS : S ⊆ F.groups) (hc : ∀ W ∈ F.madeGroups, W ∉ S → F.subtracted W = 0)
include hS hc

/-- Deleting groups, those made at the current step having zero activity, restricts the
summands of [WL] `eq:dressed-loop` to finite subsets of `S`, at every field and for arbitrary
insertions. -/
theorem familyTerm_keepGroups (x : t.Field) :
    (F.keepGroups S).familyTerm π a hG x =
      {B : Finset _ | (B : Set _) ⊆ S}.indicator (F.familyTerm π a hG x) := by
  funext B
  unfold DressedLoopForm.familyTerm
  by_cases h : (F.keepGroups S).IsFamily B
  · obtain ⟨hB, hBS⟩ := (F.isFamily_keepGroups_iff S hS).mp h
    rw [dite_eq_left h, Set.indicator_of_mem hBS, dite_eq_left hB,
      F.interaction_keepGroups S hS hc]
    rfl
  · rw [dite_eq_right h, eq_comm, Set.indicator_apply_eq_zero]
    exact fun hBS ↦ dite_eq_right fun hB ↦
      h ((F.isFamily_keepGroups_iff S hS).mpr ⟨hB, hBS⟩)

/-- Deleting groups preserves the value of [WL] `eq:dressed-loop` at a field where the deleted
insertions vanish, if the deleted groups made at the current step have zero activity. -/
theorem value_keepGroups {x : t.Field}
    (hzero : ∀ W ∈ F.groups, W ∉ S → F.insertionAt a hG x W = 0) (κ₀ : ℂ) :
    (F.keepGroups S).value π a hG κ₀ x = F.value π a hG κ₀ x := by
  have heq := (F.familyTerm_keepGroups S π a hG hS hc x).trans
    (F.indicator_familyTerm_eq_self π a hG x S hzero)
  unfold DressedLoopForm.value DressedLoopForm.familySum
  rw [heq]
  rfl

/-- Restriction to `S` preserves the cluster numbers and interactions of [WL]
`eq:interaction-ratio` when the activities of the deleted groups made at the current step
vanish. The indicator formula holds at every field. The value in `eq:dressed-loop` agrees at
each field where the deleted insertions vanish, for all normalisations. -/
theorem keepGroups_interaction_and_value :
    (F.keepGroups S).clusterNumber = F.clusterNumber ∧
    (F.keepGroups S).interaction = F.interaction ∧
    ∀ x, (F.keepGroups S).familyTerm π a hG x =
      {B : Finset _ | (B : Set _) ⊆ S}.indicator (F.familyTerm π a hG x) ∧
    ((∀ W ∈ F.groups, W ∉ S → F.insertionAt a hG x W = 0) →
      ∀ κ₀, (F.keepGroups S).value π a hG κ₀ x = F.value π a hG κ₀ x) :=
  ⟨F.clusterNumber_keepGroups S hS hc, F.interaction_keepGroups S hS hc, fun x ↦
    ⟨F.familyTerm_keepGroups S π a hG hS hc x, F.value_keepGroups S π a hG hS hc⟩⟩

end FullDressedLoopForm

end CoreLean.WilsonLoop
