module

public import CoreLean.WilsonLoop.Core.BoundaryChangeRegion

/-!
# The index of the new terms of a step — `def:step-operation`, `eq:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`) forms the new terms of a
step by inserting `1 = Σ_{Λ_{n+1}} 𝟏_{Λ_{n+1}}`, the sum over the unions `Λ_{n+1}` of cubes of
`𝗋_{n+1}`, where `𝟏_{Λ_{n+1}}(A')` is one if the region of `def:step-regions`(vi) formed with `A'`,
the final value of the cascade, is `Λ_{n+1}`.  For a union which the cascade gives for no set of
failing bonds the factor `𝟏_{Λ_{n+1}}` is zero, and so is the term; the label of a term with the
region `Λ_{n+1}`, on the other hand, exists only for the regions which the cascade does give.  So
the new terms are indexed by the triples `(Ω_{n+1}, 𝖱, Λ_{n+1})` whose `Λ_{n+1}` is a region of the
cascade (`CubeSystem.cascadeRegions`, `Core/BoundaryChangeRegion.lean`).

## Main definitions

* `Label.StepTermIndex ℓ hk`: the triples `(Ω_{n+1}, 𝖱, Λ_{n+1})` which index the new terms, with
  the components `StepTermIndex.region`, `StepTermIndex.R` and `StepTermIndex.newΛ`.
* `Label.StepTermIndex.choice`: the choice of the step of the new term, `Label.StepChoice.ofCascade`
  at the three components.

* `Label.StepTermIndex.answers`: which of the three sets contain a cube of `𝗌_{n+1}`.

## Main statements

* `Label.StepTermIndex.newΛ_choice`, `Label.StepTermIndex.R_choice`: the region `Λ_{n+1}` and the
  set `𝖱` of the choice of an index are those of the index.
* `Label.sum_stepTermIndex`: a sum over the index is a triple sum, with `Λ_{n+1}` over
  `cascadeRegions`; `Label.sum_stepTermIndex_eq_sum_univ`: it is the triple sum over all the unions
  `Λ_{n+1}`, as in `eq:step-term`, for a summand which vanishes at the others.  The new terms do:
  `CoreTerm.stepTermIntegrand_eq_zero_of_notMem_cascadeRegions` (`Core/StepTermDensity.lean`).

## References

* Core, `def:step-operation` and the remark after it, `def:step-regions`(vi), `eq:step-term`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {C : CubeSystem} {n : ℕ}

/-- **The indices of the new terms of a step** (Core, `def:step-operation`, `eq:step-term`): the
regions `Ω_{n+1}` (`newRegions`), the unions `𝖱` of cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`
(`regionInnerCubes`) and the regions `Λ_{n+1}` which the cascade of `def:step-regions`(vi) gives
for `Ω_{n+1}`, `𝖱` and some set of failing bonds (`CubeSystem.cascadeRegions`).

The Core's sum runs over all the unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`.  Those which are not
regions of the cascade are left out: their factor `𝟏_{Λ_{n+1}}`, hence their term, is zero
(`CoreTerm.stepTermIntegrand_eq_zero_of_notMem_cascadeRegions`), so that the sum is the same
(`sum_stepTermIndex_eq_sum_univ`), and no label of a step has such a region `Λ_{n+1}`
(`StepChoice.newΛ_mem_cascadeRegions`).  At every index the label of the new term has the region
`Λ_{n+1}` of the index (`StepTermIndex.newΛ_choice`). -/
abbrev StepTermIndex (ℓ : Label C n) (hk : n < C.k) : Type :=
  Σ Ω : ℓ.newRegions hk, Σ R : (ℓ.regionInnerCubes Ω).powerset, C.cascadeRegions hk Ω R

namespace StepTermIndex

variable {ℓ : Label C n} {hk : n < C.k} (q : ℓ.StepTermIndex hk)

/-- The region `Ω_{n+1}` of an index `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the new terms. -/
abbrev region : ℓ.newRegions hk := q.1

/-- The set `𝖱` of cubes of `𝗌_{n+1}` of an index `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the new terms. -/
abbrev R : Finset (C.s (n + 1) hk).Idx := q.2.1

/-- The region `Λ_{n+1}` of an index `(Ω_{n+1}, 𝖱, Λ_{n+1})` of the new terms. -/
abbrev newΛ : Finset (C.r (n + 1) hk).Idx := q.2.2

/-- The cubes of `𝖱` lie in `Ω^{∼-1}_{n+1}`. -/
theorem R_subset : q.R ⊆ ℓ.regionInnerCubes q.region :=
  mem_powerset.1 q.2.1.2

/-- The region `Λ_{n+1}` of an index is a region of the cascade of its `Ω_{n+1}` and `𝖱`. -/
theorem newΛ_mem_cascadeRegions : q.newΛ ∈ C.cascadeRegions hk q.region q.R :=
  q.2.2.2

/-- **The choice of the step of the new term of an index** `(Ω_{n+1}, 𝖱, Λ_{n+1})` (Core,
`def:step-operation`): `StepChoice.ofCascade`. -/
abbrev choice : ℓ.StepChoice hk := .ofCascade q.region q.R q.newΛ

/-- **The region `Λ_{n+1}` of the choice of an index is that of the index** (Core,
`def:step-operation`): it is a region of the cascade. -/
@[simp]
theorem newΛ_choice : q.choice.newΛ = q.newΛ :=
  StepChoice.newΛ_ofCascade_of_mem_cascadeRegions q.R_subset q.newΛ_mem_cascadeRegions

/-- The set `𝖱` of the choice of an index is that of the index.  The priority is above that of
`StepChoice.ofCascade_R`, which would give `𝖱 ∩ Ω^{∼-1}_{n+1}`. -/
@[simp high]
theorem R_choice : q.choice.R = q.R :=
  StepChoice.ofCascade_R_of_subset q.R_subset

/-- An index of a new term is determined by its three sets. -/
protected theorem ext {q q' : ℓ.StepTermIndex hk}
    (hΩ : (q.region : Finset (C.r (n + 1) hk).Idx) = q'.region) (hR : q.R = q'.R)
    (hΛ : q.newΛ = q'.newΛ) : q = q' := by
  obtain ⟨⟨Ω, _⟩, ⟨R, _⟩, Λ, _⟩ := q
  obtain ⟨⟨Ω', _⟩, ⟨R', _⟩, Λ', _⟩ := q'
  obtain rfl : Ω = Ω' := hΩ
  obtain rfl : R = R' := hR
  obtain rfl : Λ = Λ' := hΛ
  rfl

/-- **The answers of a cube `□` of `𝗌_{n+1}`** for the three sets of an index: whether
`□ ⊆ Ω_{n+1}`, `□ ∈ 𝖱`, and `□ ⊆ Λ_{n+1}` (the marks of a step, `def:local-density`). -/
def answers (b : (C.s (n + 1) hk).Idx) : Bool × Bool × Bool :=
  (decide (CubeGrid.parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈
      (q.region : Finset (C.r (n + 1) hk).Idx)), decide (b ∈ q.R),
    decide (CubeGrid.parent (C.s (n + 1) hk) (C.r (n + 1) hk) b ∈ q.newΛ))

end StepTermIndex

variable {M : Type*} [AddCommMonoid M] (ℓ : Label C n) (hk : n < C.k)
  (g : ℓ.newRegions hk → Finset (C.s (n + 1) hk).Idx → Finset (C.r (n + 1) hk).Idx → M)

/-- **The sum over the new terms is a triple sum**, over the regions `Ω_{n+1}`, the sets
`𝖱 ⊆ Ω^{∼-1}_{n+1}` and the regions `Λ_{n+1}` of their cascade. -/
theorem sum_stepTermIndex :
    ∑ q : ℓ.StepTermIndex hk, g q.region q.R q.newΛ =
      ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset,
        ∑ Λ ∈ C.cascadeRegions hk Ω R, g Ω R Λ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun Ω _ ↦ ?_
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (ℓ.regionInnerCubes Ω).powerset]
  exact Finset.sum_congr rfl fun R _ ↦ Finset.sum_coe_sort (C.cascadeRegions hk Ω R) (g Ω R)

variable {g} in
/-- **The sum over the new terms is the triple sum of `eq:step-term`**, over the regions
`Ω_{n+1}`, the sets `𝖱 ⊆ Ω^{∼-1}_{n+1}` and all the unions `Λ_{n+1}` of cubes of `𝗋_{n+1}`, for a
summand which vanishes at the unions which are not regions of the cascade. -/
theorem sum_stepTermIndex_eq_sum_univ
    (hg : ∀ Ω : ℓ.newRegions hk, ∀ R ⊆ ℓ.regionInnerCubes Ω, ∀ Λ ∉ C.cascadeRegions hk Ω R,
      g Ω R Λ = 0) :
    ∑ q : ℓ.StepTermIndex hk, g q.region q.R q.newΛ =
      ∑ Ω : ℓ.newRegions hk, ∑ R ∈ (ℓ.regionInnerCubes Ω).powerset, ∑ Λ, g Ω R Λ := by
  rw [sum_stepTermIndex]
  exact Finset.sum_congr rfl fun Ω _ ↦ Finset.sum_congr rfl fun R hR ↦
    Finset.sum_subset (subset_univ _) fun Λ _ ↦ hg Ω R (mem_powerset.1 hR) Λ

end Label

end WilsonLoop

end CoreLean
