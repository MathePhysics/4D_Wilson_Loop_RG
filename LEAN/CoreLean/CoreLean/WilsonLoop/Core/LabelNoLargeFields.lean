module

public import CoreLean.WilsonLoop.Core.Label

/-!
# The labels without large-field regions

[WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:localisation-expansion`, "The term and the domain of
a member"; `sec:identity`, the term `ℓ₀`) singles out the *term without large-field regions* of a
density of the order `k`, "for which `Ω_j = Λ_j` is the whole torus for every `j ≤ k` and there
are no outer variables".  On this term the operators of the step `k` are those of one domain, and
the expansion of the words in the localisation parameters is made with the operators with
parameters of Core `def:parameter-operators` for the sequence whose domains are the torus.

This file defines the predicate on a label (Core `def:label`) and derives the rest of [WL]'s
description from the nesting of the sets of a label.

## Main definitions

* `CoreLean.WilsonLoop.Label.NoLargeFields`: the region `Z_n` of large fields of a label of the
  order `n` is empty, `Λ_n = 𝕋`.

## Main statements

* `CoreLean.WilsonLoop.Label.noLargeFields_iff`: [WL]'s wording, `Ω_j = Λ_j = 𝕋` for every
  `j ≤ n`.
* `CoreLean.WilsonLoop.Label.NoLargeFields.Z_eq_empty`, `NoLargeFields.S_eq_empty`,
  `NoLargeFields.relics_eq_empty`: there are no regions of large fields at any scale, no sets
  `S_j`, and no relic regions.
* `CoreLean.WilsonLoop.Label.NoLargeFields.support_eq_univ`, `NoLargeFields.supportPlus_eq_univ`:
  the support `W` and the set `W⁺` of the background are the torus.

## Implementation notes

The predicate asks `Λ_n = 𝕋` at the order `n` of the label only, the least the definition can ask:
the sets of a label are nested, `Ω_{j+1} ⊆ Λ_j ⊆ Ω_j`, so that `Λ_n = 𝕋` gives `Ω_j = Λ_j = 𝕋` for
all `j ≤ n`.  It is the condition `Z_n = ∅` (`noLargeFields_iff_Z_eq_empty`); it replaces the
former `DensityTerm.NoLargeFields` of `Core/DensityExpansion.lean`, which had no users: for a term
`t` the predicate is `t.label.NoLargeFields`.

## References

* [WL], `sec:localisation-expansion`, `sec:identity`.
* Core (`BALABAN_CORE.tex`), `def:label`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord)

/-- **The label has no large-field regions** ([WL] `sec:localisation-expansion`: "the term without
large-field regions, for which `Ω_j = Λ_j` is the whole torus for every `j ≤ k`"): the region of
small fields of the order of the label is the torus, `Λ_n = 𝕋`, so that the region `Z_n` of large
fields is empty.  The other sets follow by nesting (`noLargeFields_iff`). -/
def NoLargeFields : Prop := ℓ.Λ ord = univ

variable {ℓ}

/-- **No large-field regions is `Z_k = ∅`**: the region of large fields `Z_k = 𝕋 \ Λ_k` of the
order of the label is empty (the form in which [WL] `sec:identity` states it for the term `ℓ₀`). -/
theorem noLargeFields_iff_Z_eq_empty : ℓ.NoLargeFields ↔ ℓ.Z ord = ∅ := by
  rw [NoLargeFields, Z, compl_eq_empty_iff]

namespace NoLargeFields

variable (h : ℓ.NoLargeFields)
include h

/-- Without large-field regions, `Λ_j = 𝕋` for every `j ≤ n`. -/
theorem Λ_eq_univ {j : ℕ} (hj : j ≤ ord) : ℓ.Λ j = univ :=
  eq_univ_of_forall fun x ↦ ℓ.Λ_anti hj (h ▸ mem_univ x)

/-- Without large-field regions, `Ω_j = 𝕋` for every `j ≤ n`. -/
theorem Ω_eq_univ {j : ℕ} (hj : j ≤ ord) : ℓ.Ω j = univ :=
  eq_univ_of_forall fun x ↦ ℓ.Λ_subset_Ω j (h.Λ_eq_univ hj ▸ mem_univ x)

/-- Without large-field regions, the regions `Z_j` of large fields are empty for every `j ≤ n`. -/
theorem Z_eq_empty {j : ℕ} (hj : j ≤ ord) : ℓ.Z j = ∅ := by
  rw [Z, h.Λ_eq_univ hj, compl_univ]

/-- Without large-field regions, the sets `S_j` are empty: they lie in `Z_j`. -/
theorem S_eq_empty (j : ℕ) : ℓ.S j = ∅ := by
  rcases le_or_gt j ord with hj | hj
  · have hd := ℓ.disjoint_S_Λ j
    rwa [h.Λ_eq_univ hj, ← top_eq_univ, disjoint_top] at hd
  · exact ℓ.S_of_lt j hj

/-- Without large-field regions, there are no relic regions: their sets are nonempty and lie in
`Z_m`, `m ≤ n`. -/
theorem relics_eq_empty : ℓ.relics = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp ↦ ?_
  have hd := ℓ.relic_disjoint_Λ p hp
  rw [h.Λ_eq_univ (ℓ.relic_scale p hp).2, ← top_eq_univ, disjoint_top] at hd
  exact (ℓ.relic_box p hp).nonempty.ne_empty hd

/-- Without large-field regions, the support `W = Ω₁^∼` is the torus: it contains `Ω₁ = 𝕋`. -/
theorem support_eq_univ : ℓ.support = univ := by
  rcases Nat.eq_zero_or_pos ord with h0 | h1
  · exact ℓ.support_of_ord_eq_zero h0
  · exact Finset.univ_subset_iff.1 (h.Ω_eq_univ h1 ▸ ℓ.Ω_one_subset_support h1)

/-- Without large-field regions, the set `W⁺` on which the background is formed is the torus. -/
theorem supportPlus_eq_univ : ℓ.supportPlus = univ :=
  Finset.univ_subset_iff.1 (h.support_eq_univ ▸ ℓ.support_subset_supportPlus)

end NoLargeFields

/-- **[WL]'s description of the term without large-field regions**: `Ω_j = Λ_j = 𝕋` for every
`j ≤ n`. -/
theorem noLargeFields_iff : ℓ.NoLargeFields ↔ ∀ j ≤ ord, ℓ.Ω j = univ ∧ ℓ.Λ j = univ :=
  ⟨fun h _ hj ↦ ⟨h.Ω_eq_univ hj, h.Λ_eq_univ hj⟩, fun h ↦ (h ord le_rfl).2⟩

end Label

end CoreLean.WilsonLoop
