module

public import CoreLean.WilsonLoop.Core.Label

/-!
# The labels without large fields at a scale

The sets of a label (Core `def:label`) are nested, `Ω_{j+1} ⊆ Λ_j ⊆ Ω_j`, and `S_j` lies in the
region `Z_j = Λ_jᶜ` of large fields.  So a label with no large field at a scale `j`, `Z_j = ∅`, has
`Ω_i = Λ_i = 𝕋`, `Z_i = ∅` and `S_i = ∅` at every scale `i ≤ j`.

[WL] reads this at the extra step of run B (`lem:matched-decomposition`, Supplement
`S-def:matched-terms`(i)): a term of run B with `Z_1 = ∅` has the trivial regions `Ω = Λ = 𝕋` and
no set `S` at the scales `0` and `1`, so that its label is fixed by its sets at the shared scales
`j ≥ 1` (`Label.AgreeShifted.right_unique`, `Proof/SharedScales.lean`).

## Main statements

* `Label.Λ_eq_univ_iff_Z_eq_empty`: `Λ_j = 𝕋` iff `Z_j = ∅`.
* `Label.Z_eq_empty_of_le`, `Label.Λ_eq_univ_of_Z_eq_empty`, `Label.Ω_eq_univ_of_Z_eq_empty`,
  `Label.S_eq_empty_of_Z_eq_empty`: if `Z_j = ∅`, then `Z_i = ∅`, `Λ_i = Ω_i = 𝕋` and `S_i = ∅` for
  every `i ≤ j`.

## Implementation notes

The lemmas `Label.NoLargeFields.Λ_eq_univ`, `NoLargeFields.Ω_eq_univ` and `NoLargeFields.Z_eq_empty`
(`Core/LabelNoLargeFields.lean`) are the case `j = ord` of these.  They are not yet derived from
them, because that file is imported by about 300 modules.

## References

* Core `def:label`.
* [WL] `lem:matched-decomposition`; Supplement `S-def:matched-terms`, `S-lem:matched-terms`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace Label

variable {C : CubeSystem} {ord : ℕ} {ℓ : Label C ord} {i j : ℕ}

/-- **No large field at a scale is `Λ_j = 𝕋`**: `Z_j = 𝕋 \ Λ_j`. -/
theorem Λ_eq_univ_iff_Z_eq_empty : ℓ.Λ j = univ ↔ ℓ.Z j = ∅ := by
  rw [Z, compl_eq_empty_iff]

/-- Without large fields at the scale `j`, there are none at the scales `i ≤ j`: the regions of
large fields grow. -/
theorem Z_eq_empty_of_le (h : ℓ.Z j = ∅) (hij : i ≤ j) : ℓ.Z i = ∅ :=
  subset_empty.1 (h ▸ ℓ.Z_mono hij)

/-- Without large fields at the scale `j`, `Λ_i = 𝕋` for every `i ≤ j`. -/
theorem Λ_eq_univ_of_Z_eq_empty (h : ℓ.Z j = ∅) (hij : i ≤ j) : ℓ.Λ i = univ :=
  Λ_eq_univ_iff_Z_eq_empty.2 (Z_eq_empty_of_le h hij)

/-- Without large fields at the scale `j`, `Ω_i = 𝕋` for every `i ≤ j`: `Λ_i ⊆ Ω_i`. -/
theorem Ω_eq_univ_of_Z_eq_empty (h : ℓ.Z j = ∅) (hij : i ≤ j) : ℓ.Ω i = univ :=
  eq_univ_of_forall fun x ↦ ℓ.Λ_subset_Ω i (Λ_eq_univ_of_Z_eq_empty h hij ▸ mem_univ x)

/-- Without large fields at the scale `j`, `S_i = ∅` for every `i ≤ j`: `S_i` is disjoint from
`Λ_i = 𝕋`. -/
theorem S_eq_empty_of_Z_eq_empty (h : ℓ.Z j = ∅) (hij : i ≤ j) : ℓ.S i = ∅ := by
  have hd := ℓ.disjoint_S_Λ i
  rwa [Λ_eq_univ_of_Z_eq_empty h hij, ← top_eq_univ, disjoint_top] at hd

end Label

end CoreLean.WilsonLoop
