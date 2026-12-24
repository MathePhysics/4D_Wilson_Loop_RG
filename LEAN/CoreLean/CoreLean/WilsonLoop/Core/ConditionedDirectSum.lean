module

public import CoreLean.WilsonLoop.Core.ConditionedTerm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiSumSplitInl
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussianTilted
public import CoreLean.WilsonLoop.ForMathlib.Probability.StdGaussianPi

@[expose] public section

/-!
# The conditioned integral of a direct sum of operators — `lem:fluctuation-identity`(iii)

The proof of the Core's `lem:fluctuation-identity`(iii)
(`Continuum Limit Drafts/BALABAN_CORE.tex`) factorises the function `f(Z₀; s)` of
`def:fluctuation-activities`(iv) for a union `Z₀ = Z₀¹ ∪ Z₀²` of separated parts: "the set
`S₀(Z₀)` is the disjoint union of the sets `S₀(Z₀ⁱ)`; `Q(s)` is the direct sum of the
corresponding operators and `ν_{Q(s)}` the product of their measures; and the component of
`v(s; X)` on `S₀(Z₀ⁱ)` depends on `X` only at the bonds whose first ends lie in the sets `X(ω)` of
the terms in `Cⁱ`, which are disjoint for different `i`, the standard Gaussian measure being the
product over the bonds.  Hence `f(Z₀; s) = ⊗ᵢ f(Z₀ⁱ; sⁱ)`."

This file proves that step at one point, for any conditioning operators
(`ConditioningOperators`, `Core/ConditionedTerm.lean`): no grid and no parameters enter.

## Main definitions

* `ConditioningOperators.IsDirectSum`: the form `Q` and the source of `O` on the bonds `S` are
  the direct sums of those of `O₁` on `S₁` and of `O₂` on `S₂`, and the two sources read the
  Gaussian variable `X` on disjoint sets of bonds.

## Main statements

* `ConditioningOperators.IsDirectSum.condTerm_eq`: **`𝖦` factorises**: for `S = S₁ ⊔ S₂`, an
  integrand `Φ = J(Φ₁, Φ₂)` with `Φᵢ` a function of the field on `Sᵢ`, and invertible forms,
  `𝖦(X) = J(𝖦₁(X), 𝖦₂(X))`.
* `ConditioningOperators.IsDirectSum.condIntegral_eq`: **`f` factorises**:
  `f = J(f₁, f₂)`, where the integrals of the factors converge.
* `ConditioningOperators.IsDirectSum.isCondIntegrable`: the integrals of `f` converge, so that
  the factorisation can be iterated.

## Implementation notes

* **No identification of `S` with `S₁ ⊕ S₂` enters the statements.**  The fields on `S`, `S₁` and
  `S₂` are compared as restrictions of the fields on all the bonds (`Finset.restrict`):
  `Q(A|S, A'|S) = Q₁(A|S₁, A'|S₁) + Q₂(A|S₂, A'|S₂)`.  The proofs split the fields on
  `S₁ ∪ S₂` by `ContinuousLinearEquiv.piSumSplit`, which preserves the volume.
* **A mean** (`def:data-mean`(ii)) is allowed: its source `Q ã` splits with the form.
* **The forms are invertible**, not in `𝒬`: the inverse form of a direct sum is the sum of the
  inverse forms for invertible forms
  (`ContinuousLinearMap.complexInvForm_blockDiagonal_of_isInvertible`).

## References

* Core, `lem:fluctuation-identity`(iii), `def:fluctuation-activities`(iv), `eq:conditioned-term`.
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Function

noncomputable section

namespace CoreLean.WilsonLoop

namespace ConditioningOperators

variable {T F W : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The form and the source of `O` on `S` are the direct sums of those of `O₁` on `S₁` and of
`O₂` on `S₂`** (Core, the proof of `lem:fluctuation-identity`(iii)): with the fields on `S`, `S₁`
and `S₂` the restrictions of a field on all the bonds,

* `Q(A, A') = Q₁(A|S₁, A'|S₁) + Q₂(A|S₂, A'|S₂)` ("`Γ₀(s)` has no entries between bonds of
  different sets `S₀(Z₀ⁱ)`, so that `Q(s)` is the direct sum of the corresponding operators");
* `⟨A, v(X)⟩ = ⟨A|S₁, v₁(X)⟩ + ⟨A|S₂, v₂(X)⟩` (the component of `v(s; X)` on `S₀(Z₀ⁱ)` is that of
  the operators of `Z₀ⁱ`);
* the sources of `O₁` and of `O₂` read `X` on disjoint sets of bonds ("the component of
  `v(s; X)` on `S₀(Z₀ⁱ)` depends on `X` only at the bonds whose first ends lie in the sets
  `X(ω)` of the terms in `Cⁱ`, which are disjoint for different `i`").

The statement is used for `S = S₁ ∪ S₂` with `S₁`, `S₂` disjoint; for the operators of the
activities it is the conclusion of `IsClassLocal` (`Core/ActivityFactorisation.lean`). -/
structure IsDirectSum (O O₁ O₂ : ConditioningOperators T W) (c : FibrePairing F W)
    (S S₁ S₂ : Finset T) : Prop where
  /-- `Q` is the direct sum of `Q₁` and `Q₂`. -/
  condForm_restrict : ∀ A A' : T → F, O.condForm c S (S.restrict A) (S.restrict A') =
    O₁.condForm c S₁ (S₁.restrict A) (S₁.restrict A') +
      O₂.condForm c S₂ (S₂.restrict A) (S₂.restrict A')
  /-- The source is the direct sum of the sources. -/
  source_restrict : ∀ X A : T → F, O.source c S X (S.restrict A) =
    O₁.source c S₁ X (S₁.restrict A) + O₂.source c S₂ X (S₂.restrict A)
  /-- The two sources read `X` on disjoint sets of bonds. -/
  exists_dependsOn : ∃ B₁ B₂ : Set T, Disjoint B₁ B₂ ∧
    DependsOn (fun X ↦ O₁.source c S₁ X) B₁ ∧ DependsOn (fun X ↦ O₂.source c S₂ X) B₂

/-- The direct sum is symmetric in its two summands. -/
theorem IsDirectSum.symm {O O₁ O₂ : ConditioningOperators T W} {c : FibrePairing F W}
    {S S₁ S₂ : Finset T} (h : O.IsDirectSum O₁ O₂ c S S₁ S₂) : O.IsDirectSum O₂ O₁ c S S₂ S₁ where
  condForm_restrict A A' := (h.condForm_restrict A A').trans (add_comm _ _)
  source_restrict X A := (h.source_restrict X A).trans (add_comm _ _)
  exists_dependsOn :=
    let ⟨B₁, B₂, hd, h₁, h₂⟩ := h.exists_dependsOn
    ⟨B₂, B₁, hd.symm, h₂, h₁⟩

omit [Fintype T] in
/-- **A pair of fields on disjoint sets `S₁`, `S₂` of bonds is the pair of the restrictions of a
field on all the bonds**, whose restriction to `S₁ ∪ S₂` is the field with these two parts
(`ContinuousLinearEquiv.piSumSplit` along `Equiv.Finset.union`). -/
theorem exists_restrict_eq_piSumSplit_symm {S₁ S₂ : Finset T} (hd : Disjoint S₁ S₂)
    (x : (S₁ → F) × (S₂ → F)) :
    ∃ A : T → F, (S₁ ∪ S₂).restrict A =
        (ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ F).symm x ∧
      S₁.restrict A = x.1 ∧ S₂.restrict A = x.2 := by
  refine ⟨fun b ↦ if h : b ∈ S₁ then x.1 ⟨b, h⟩ else if h : b ∈ S₂ then x.2 ⟨b, h⟩ else 0, ?_,
    funext fun b ↦ by simp [Finset.restrict, b.2], funext fun b ↦ by
      simp [Finset.restrict, b.2, Finset.disjoint_right.1 hd b.2]⟩
  refine ((ContinuousLinearEquiv.piSumSplit _ ℝ F).symm_apply_eq.2 (Prod.ext ?_ ?_)).symm
  · exact funext fun b ↦ by simp [Finset.restrict, b.2]
  · exact funext fun b ↦ by simp [Finset.restrict, b.2, Finset.disjoint_right.1 hd b.2]

variable {O O₁ O₂ : ConditioningOperators T W} {c : FibrePairing F W} {S S₁ S₂ : Finset T}

namespace IsDirectSum

/-- The source with a mean of a direct sum, in the splitting of the fields on `S₁ ∪ S₂`, is the
pair of the sources with the mean of the two parts. -/
theorem source_add_complexDualMap_comp_piSumSplit_symm
    (h : O.IsDirectSum O₁ O₂ c (S₁ ∪ S₂) S₁ S₂) (hd : Disjoint S₁ S₂) (a : (T → F) × (T → F))
    (X : T → F) :
    (O.source c (S₁ ∪ S₂) X + (O.condForm c (S₁ ∪ S₂)).complexDualMap
        (Prod.map (S₁ ∪ S₂).restrict (S₁ ∪ S₂).restrict a)) ∘L
        (ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ
          F).symm.toContinuousLinearMap =
      (O₁.source c S₁ X + (O₁.condForm c S₁).complexDualMap
          (Prod.map S₁.restrict S₁.restrict a)).coprod
        (O₂.source c S₂ X + (O₂.condForm c S₂).complexDualMap
          (Prod.map S₂.restrict S₂.restrict a)) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨A, hA, hA₁, hA₂⟩ := exists_restrict_eq_piSumSplit_symm hd x
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, comp_apply, add_apply,
    complexDualMap_apply, Prod.map_fst, Prod.map_snd, coprod_apply]
  rw [← hA, h.source_restrict, h.condForm_restrict, h.condForm_restrict, hA₁, hA₂]
  ring

/-- The form of a direct sum, in the splitting of the fields on `S₁ ∪ S₂`, is the block-diagonal
form of the forms of the two parts. -/
theorem condForm_bilinearComp_piSumSplit_symm (h : O.IsDirectSum O₁ O₂ c (S₁ ∪ S₂) S₁ S₂)
    (hd : Disjoint S₁ S₂) :
    (O.condForm c (S₁ ∪ S₂)).bilinearComp
        (ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ
          F).symm.toContinuousLinearMap
        (ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ
          F).symm.toContinuousLinearMap =
      (O₁.condForm c S₁).blockDiagonal (O₂.condForm c S₂) := by
  refine ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ ?_
  obtain ⟨A, hA, hA₁, hA₂⟩ := exists_restrict_eq_piSumSplit_symm hd x
  obtain ⟨A', hA', hA'₁, hA'₂⟩ := exists_restrict_eq_piSumSplit_symm hd y
  simp only [bilinearComp_apply, ContinuousLinearEquiv.coe_coe, blockDiagonal_apply]
  rw [← hA, ← hA', h.condForm_restrict, hA₁, hA₂, hA'₁, hA'₂]

end IsDirectSum

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E₁ E₂ E' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- The conditioned term reads `X` through the source only. -/
theorem dependsOn_condTerm {B : Set T} (hB : DependsOn (fun X ↦ O.source c S X) B)
    (a : (S → F) × (S → F)) (Φ : (S → F) → E') : DependsOn (O.condTerm c S a Φ) B :=
  fun X Y hXY ↦ by
    have := hB hXY
    simp only at this
    rw [condTerm_def, condTerm_def, this]

namespace IsDirectSum

variable [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace E']

/-- **The conditioned term of a direct sum factorises** (Core, the proof of
`lem:fluctuation-identity`(iii): "`Q(s)` is the direct sum of the corresponding operators and
`ν_{Q(s)}` the product of their measures"): for `S = S₁ ⊔ S₂`, operators whose form and source
on `S` are the direct sums of those of `O₁` on `S₁` and of `O₂` on `S₂` with invertible forms, a
continuous bilinear `J`, and an integrand `Φ = J(Φ₁, Φ₂)` whose factors are functions of the
fields on `S₁` and on `S₂` integrable against the tilted densities,
`𝖦(X) = J(𝖦₁(X), 𝖦₂(X))`, with any mean (`def:data-mean`(ii)). -/
theorem condTerm_eq (h : O.IsDirectSum O₁ O₂ c S S₁ S₂) (hS : S = S₁ ∪ S₂)
    (hd : Disjoint S₁ S₂) (hQ₁ : (O₁.condForm c S₁).complexDualMap.IsInvertible)
    (hQ₂ : (O₂.condForm c S₂).complexDualMap.IsInvertible) (J : E₁ →L[ℂ] E₂ →L[ℂ] E')
    (a : (T → F) × (T → F)) {Φ : (S → F) → E'} {Φ₁ : (S₁ → F) → E₁} {Φ₂ : (S₂ → F) → E₂}
    (hΦ : ∀ A : T → F, Φ (S.restrict A) = J (Φ₁ (S₁.restrict A)) (Φ₂ (S₂.restrict A)))
    (X : T → F)
    (h₁ : ComplexGaussianIntegrable volume (O₁.condForm c S₁) fun A ↦
      Complex.exp (-(O₁.source c S₁ X + (O₁.condForm c S₁).complexDualMap
        (Prod.map S₁.restrict S₁.restrict a)) A) • Φ₁ A)
    (h₂ : ComplexGaussianIntegrable volume (O₂.condForm c S₂) fun A ↦
      Complex.exp (-(O₂.source c S₂ X + (O₂.condForm c S₂).complexDualMap
        (Prod.map S₂.restrict S₂.restrict a)) A) • Φ₂ A) :
    O.condTerm c S (Prod.map S.restrict S.restrict a) Φ X =
      J (O₁.condTerm c S₁ (Prod.map S₁.restrict S₁.restrict a) Φ₁ X)
        (O₂.condTerm c S₂ (Prod.map S₂.restrict S₂.restrict a) Φ₂ X) := by
  subst hS
  set ε := ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ F
  have hε : MeasurePreserving ε.symm volume volume :=
    (volume_measurePreserving_piSumSplit (Equiv.Finset.union S₁ S₂ hd) (α := F)).symm
  have hΦ' : Φ ∘ ε.symm = fun x ↦ J (Φ₁ x.1) (Φ₂ x.2) := funext fun x ↦ by
    obtain ⟨A, hA, hA₁, hA₂⟩ := exists_restrict_eq_piSumSplit_symm hd x
    rw [comp_apply, ← hA, hΦ, hA₁, hA₂]
  rw [condTerm_def, ← hε.complexGaussianTiltedIntegral_comp,
    h.condForm_bilinearComp_piSumSplit_symm hd,
    h.source_add_complexDualMap_comp_piSumSplit_symm hd, hΦ']
  exact complexGaussianTiltedIntegral_blockDiagonal_bilin_of_isInvertible volume volume J hQ₁ hQ₂
    _ _ h₁ h₂

/-- **`f` of a direct sum factorises** (Core, the proof of `lem:fluctuation-identity`(iii):
"hence `f(Z₀; s) = ⊗ᵢ f(Z₀ⁱ; sⁱ)`"): for `S = S₁ ⊔ S₂`, operators whose form and source on `S`
are the direct sums of those of `O₁` on `S₁` and of `O₂` on `S₂` with invertible forms, the two
sources reading the Gaussian variable on disjoint sets of bonds, a continuous bilinear `J`, and
an integrand `Φ = J(Φ₁, Φ₂)` whose factors are functions of the fields on `S₁` and on `S₂` for
which the integrals of `f₁`, `f₂` converge, `f = J(f₁, f₂)`, with any mean
(`def:data-mean`(ii)). -/
theorem condIntegral_eq (h : O.IsDirectSum O₁ O₂ c S S₁ S₂) (hS : S = S₁ ∪ S₂)
    (hd : Disjoint S₁ S₂) (hQ₁ : (O₁.condForm c S₁).complexDualMap.IsInvertible)
    (hQ₂ : (O₂.condForm c S₂).complexDualMap.IsInvertible) (J : E₁ →L[ℂ] E₂ →L[ℂ] E')
    (a : (T → F) × (T → F)) {Φ : (S → F) → E'} {Φ₁ : (S₁ → F) → E₁} {Φ₂ : (S₂ → F) → E₂}
    (hΦ : ∀ A : T → F, Φ (S.restrict A) = J (Φ₁ (S₁.restrict A)) (Φ₂ (S₂.restrict A)))
    (h₁ : O₁.IsCondIntegrable c S₁ (Prod.map S₁.restrict S₁.restrict a) Φ₁)
    (h₂ : O₂.IsCondIntegrable c S₂ (Prod.map S₂.restrict S₂.restrict a) Φ₂) :
    O.condIntegral c S (Prod.map S.restrict S.restrict a) Φ =
      J (O₁.condIntegral c S₁ (Prod.map S₁.restrict S₁.restrict a) Φ₁)
        (O₂.condIntegral c S₂ (Prod.map S₂.restrict S₂.restrict a) Φ₂) := by
  obtain ⟨B₁, B₂, hB, hB₁, hB₂⟩ := h.exists_dependsOn
  simp_rw [condIntegral_def, h.condTerm_eq hS hd hQ₁ hQ₂ J a hΦ _ (h₁.1 _) (h₂.1 _)]
  exact integral_stdGaussian_bilin_of_dependsOn J hB h₁.2 h₂.2 (dependsOn_condTerm hB₁ _ _)
    (dependsOn_condTerm hB₂ _ _)

/-- **The integrals of `f` of a direct sum converge** if those of the two factors do, so that
`condIntegral_eq` can be applied to a union of several parts. -/
theorem isCondIntegrable (h : O.IsDirectSum O₁ O₂ c S S₁ S₂) (hS : S = S₁ ∪ S₂)
    (hd : Disjoint S₁ S₂) (hQ₁ : (O₁.condForm c S₁).complexDualMap.IsInvertible)
    (hQ₂ : (O₂.condForm c S₂).complexDualMap.IsInvertible) (J : E₁ →L[ℂ] E₂ →L[ℂ] E')
    (a : (T → F) × (T → F)) {Φ : (S → F) → E'} {Φ₁ : (S₁ → F) → E₁} {Φ₂ : (S₂ → F) → E₂}
    (hΦ : ∀ A : T → F, Φ (S.restrict A) = J (Φ₁ (S₁.restrict A)) (Φ₂ (S₂.restrict A)))
    (h₁ : O₁.IsCondIntegrable c S₁ (Prod.map S₁.restrict S₁.restrict a) Φ₁)
    (h₂ : O₂.IsCondIntegrable c S₂ (Prod.map S₂.restrict S₂.restrict a) Φ₂) :
    O.IsCondIntegrable c S (Prod.map S.restrict S.restrict a) Φ := by
  obtain ⟨B₁, B₂, hB, hB₁, hB₂⟩ := h.exists_dependsOn
  refine ⟨fun X ↦ ?_, ?_⟩
  · subst hS
    set ε := ContinuousLinearEquiv.piSumSplit (Equiv.Finset.union S₁ S₂ hd) ℝ F
    have hε : MeasurePreserving ε.symm volume volume :=
      (volume_measurePreserving_piSumSplit (Equiv.Finset.union S₁ S₂ hd) (α := F)).symm
    rw [← hε.complexGaussianIntegrable_comp_iff, h.condForm_bilinearComp_piSumSplit_symm hd]
    refine ((h₁.1 X).blockDiagonal_bilin J (h₂.1 X)).congr (.of_forall fun x ↦ ?_)
    obtain ⟨A, hA, hA₁, hA₂⟩ := exists_restrict_eq_piSumSplit_symm hd x
    have hw := congrArg (fun w ↦ w x) (h.source_add_complexDualMap_comp_piSumSplit_symm hd a X)
    simp only [coe_comp, ContinuousLinearEquiv.coe_coe, comp_apply] at hw
    simp only [comp_apply]
    rw [hw, ← cexp_neg_coprod_smul_bilin, ← hA, hΦ, hA₁, hA₂]
  · simp_rw [h.condTerm_eq hS hd hQ₁ hQ₂ J a hΦ _ (h₁.1 _) (h₂.1 _)]
    exact integrable_stdGaussian_bilin_of_dependsOn J hB h₁.2 h₂.2 (dependsOn_condTerm hB₁ _ _)
      (dependsOn_condTerm hB₂ _ _)

end IsDirectSum

end ConditioningOperators

end CoreLean.WilsonLoop
