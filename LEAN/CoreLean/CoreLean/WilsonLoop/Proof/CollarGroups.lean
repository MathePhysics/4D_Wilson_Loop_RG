module

public import CoreLean.WilsonLoop.Proof.RegionAttachment

/-!
# The groups at the collar: decay with the distance to the new region

## Main statements

* `StepGroup.tsum_isAttachedToRegion_le` sums the groups made at a traversal which are attached to
  a set `Z`. The bound decays with the distance of the traversal to `Z`.
* `StepGroup.IsAtCollar.isAttachedToRegion`: a group at the collar is attached to the collar.
* `StepGroup.tsum_isAtCollar_le` and `StepGroup.tsum_isAtCollar_le_of_le` bound the sum over the
  groups at the collar, before and after the total of the count is estimated.

## Implementation notes

Nothing is subtracted from the insertion of a group at the collar, so the size `S` is compared with
the product majorant `B` itself. The cube estimate `SizeBound` (expected from `prop:collar-count`)
and `S ≤ B` (expected from `eq:group-sup`) are hypotheses. The groups are those of `StepGroup`.
Collar occurrences (`eq:collar-occurrences`) can be read among the links of a marked polymer, by
expanding at the reference data of the term without large-field regions. Exterior tensors are not
covered.

## References

[WL] `def:interior-groups`, `prop:collar-count`, `prop:collar-groups`(iii), `eq:collar-bound`.
-/

public section

open Finset CoreLean.Blocks
open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop.StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- The pointwise step of [WL] `eq:collar-bound`. For a group attached to `Z`, a quarter of the
extent weight pays the decay, and `θ + ν σ ≤ (5/2) ν σ` leaves the summand of
`eq:size-bound-new`. -/
theorem weightedSize_le_attachmentDecay_mul {ν νe θ B : ℝ} {S : ℝ≥0∞} {p : κ × ℕ}
    {Z : Finset (Site C.size)} (A : StepGroup hk F P) (hν : 0 ≤ ν) (hνe : 0 ≤ νe)
    (hA : A.IsMadeAt (.inl p))
    (hZ : A.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M) Z)
    (hθ : θ ≤ ν * A.toInsertionGroup.size C.M / 16) (hS : S ≤ ENNReal.ofReal B) :
    A.weightedSize θ ν (3 / 4 * νe) S ≤
      ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M νe p Z) *
        A.weightedSize 0 (5 / 2 * ν) νe (ENNReal.ofReal B) := by
  set σ := A.toInsertionGroup.size C.M
  set ext := A.toInsertionGroup.extent C.M (boxConstant * C.M)
  set D := attachmentDecay γ (C.L ^ (k + 1)) C.M νe p Z
  have hside : (C.pi (k + 1) hk).side / C.M ∣ C.L ^ (k + 1) := by
    rw [C.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]
  have hD : 0 ≤ D := expDecay_nonneg _ _
  have hσ : 0 ≤ ν * σ :=
    mul_nonneg hν (zero_le_one.trans (A.toInsertionGroup.one_le_size C.M))
  have hexp : Real.exp (θ + ν * σ + 3 / 4 * νe * ext) ≤
      D * Real.exp (0 + 5 / 2 * ν * σ + νe * ext) := by
    rw [mul_comm D]
    refine (hZ.exp_le_mul_attachmentDecay (pow_pos C.L_pos (k + 1)) hside hA.2 hνe _).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hD)
    linarith
  rw [weightedSize, weightedSize, ← mul_assoc, ← ENNReal.ofReal_mul hD, ← mul_assoc D]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))) hS

variable {m : ℕ} [NeZero m] {h : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}
  {ν νe T : ℝ} {B θ : StepGroup hk F P → ℝ} {S : StepGroup hk F P → ℝ≥0∞}

/-- [WL] `eq:collar-bound` for the groups made at the traversal `p` which are attached to an
arbitrary set `Z`, with the total `T` of the count. The cube estimate `hB` is assumed here
(expected from `prop:collar-count`), and so is `hS` (expected from `eq:group-sup`). -/
theorem tsum_isAttachedToRegion_le (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a)
    (hB : SizeBound ν νe T B) (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (p : κ × ℕ) (Z : Finset (Site C.size))
    (hθ : ∀ A, A.IsMadeAt (.inl p) → θ A ≤ ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt (.inl p) →
      A.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M) Z →
        S A ≤ ENNReal.ofReal (B A)) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl p) ∧
        A.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M) Z}.indicator
      (fun A ↦ A.weightedSize (θ A) ν (3 / 4 * νe) (S A)) A ≤
        ENNReal.ofReal (2 * Real.exp (2 * ν) / ν * T) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M νe p Z) := by
  refine hB.tsum_indicator_le_of_isMadeAt hγ (.inl p) ?_ ?_
  · exact fun _ hA ↦ hA.1
  · rintro A ⟨hA, hZ⟩
    exact A.weightedSize_le_attachmentDecay_mul hν hνe hA hZ (hθ A hA) (hS A hA hZ)

/-- A group at the collar is attached to the collar ([WL] `def:interior-groups`, used in
`prop:collar-groups`(iii)). A cube of its domain lies there, and every comparison region contains
the domain. -/
theorem IsAtCollar.isAttachedToRegion {A : StepGroup hk F P} {Λ : Finset (Site C.size)} {q : ℕ}
    (h : A.IsAtCollar Λ q) :
    A.toInsertionGroup.IsAttachedToRegion C.M (boxConstant * C.M)
      ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λᶜ (2 * q))) := by
  obtain ⟨c, hc, hc'⟩ := isAtCollar_iff.1 h
  obtain ⟨x, -, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hc'
  obtain ⟨𝔫, h𝔫⟩ : (A.toInsertionGroup.traversals C.M).Nonempty :=
    A.toInsertionGroup.places_nonempty.image _
  have hR : 0 < boxConstant * C.M * ((C.pi (k + 1) hk).side / C.M) := by
    have := C.L_pos
    rw [C.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]
    unfold boxConstant
    positivity
  exact ⟨𝔫, h𝔫, x, InsertionGroup.unionSites_domain_subset_comparisonRegion h𝔫 hR
    (CubeGrid.mem_unionSites.2 hc), CubeGrid.mem_unionSites.2 hc'⟩

/-- [WL] `eq:collar-bound` with the total `T` of the count: the groups at the collar of `Λ'` made at
the traversal `p`, with the decay in the distance of `p` to the collar. The cube estimate `hB` is
assumed here (expected from `prop:collar-count`), and so is `hS` (expected from `eq:group-sup`). -/
theorem tsum_isAtCollar_le (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a)
    (hB : SizeBound ν νe T B) (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (p : κ × ℕ)
    (Λ' : Finset (Site C.size)) (q : ℕ)
    (hθ : ∀ A, A.IsMadeAt (.inl p) → θ A ≤ ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt (.inl p) → A.IsAtCollar Λ' q → S A ≤ ENNReal.ofReal (B A)) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl p) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) ν (3 / 4 * νe) (S A)) A ≤
        ENNReal.ofReal (2 * Real.exp (2 * ν) / ν * T) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M νe p
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) := by
  refine hB.tsum_indicator_le_of_isMadeAt hγ (.inl p) ?_ ?_
  · exact fun _ hA ↦ hA.1
  · rintro A ⟨hA, hcoll⟩
    exact A.weightedSize_le_attachmentDecay_mul hν hνe hA hcoll.isAttachedToRegion (hθ A hA)
      (hS A hA hcoll)

/-- [WL] `eq:collar-bound` with the constant `8 e^{2ν} E' / ν`. Here `E'` stands for the total of
the polymer vertices at the collar (`eq:collar-total`), with the factor `3⁴` for the possible
centres if exterior tensors are to be counted. The estimate `hT` is assumed (expected from the
remark after `prop:collar-count`, for small coupling), as are `hB` (expected from
`prop:collar-count`) and `hS` (expected from `eq:group-sup`). -/
theorem tsum_isAtCollar_le_of_le {E' : ℝ} (hγ : IsStepLoops γ (C.L ^ (k + 1)) m h ℓ Λ a)
    (hB : SizeBound ν νe T B) (hT : T ≤ 4 * E') (hν : 0 ≤ ν) (hνe : 0 ≤ νe) (p : κ × ℕ)
    (Λ' : Finset (Site C.size)) (q : ℕ)
    (hθ : ∀ A, A.IsMadeAt (.inl p) → θ A ≤ ν * A.toInsertionGroup.size C.M / 16)
    (hS : ∀ A, A.IsMadeAt (.inl p) → A.IsAtCollar Λ' q → S A ≤ ENNReal.ofReal (B A)) :
    ∑' A : StepGroup hk F P, {A | A.IsMadeAt (.inl p) ∧ A.IsAtCollar Λ' q}.indicator
      (fun A ↦ A.weightedSize (θ A) ν (3 / 4 * νe) (S A)) A ≤
        ENNReal.ofReal (8 * Real.exp (2 * ν) * E' / ν) *
          ENNReal.ofReal (attachmentDecay γ (C.L ^ (k + 1)) C.M νe p
            ((C.pi (k + 1) hk).unionSites (collarCubes (C.pi (k + 1) hk) Λ'ᶜ (2 * q)))) := by
  refine (tsum_isAtCollar_le hγ hB hν hνe p Λ' q hθ hS).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
  calc
    _ ≤ 2 * Real.exp (2 * ν) / ν * (4 * E') := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

end CoreLean.WilsonLoop.StepGroup
