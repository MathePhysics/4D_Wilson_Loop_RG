module

public import CoreLean.WilsonLoop.Core.TorusNewTerms
public import CoreLean.WilsonLoop.Proof.CoreRunFirstFamilyTotal

/-!
# The first family of a step from the families of the step theorem

Core `thm:step-density`(ii) gives the new families of a step as those of a step on the torus, over
a world with given constants (`StepFrame.IsStepFamilies`). Here we show that the first of them is
a first family in the sense of `StepFrame.IsFirstStepFamily`, and read on it the level identity
(Core `eq:step-torus-identity`) and the coefficient of [WL] `eq:beta-definition`.

## Main statements

* `StepWorld.hasStepData`, `TorusStep.isTrivialFull`: every world has the data of steps, and every
  torus step has trivial data and the torus as its domain of cells.
* `TorusStep.isFirstStepFamily`: the first family of a torus step of a density is a first family
  of the density.
* `StepFrame.IsStepFamilies.isFirstStepFamily`: so is the first of the families of a step.
* `StepFrame.IsStepFamilies.hasLevelStepFamilies`: the uniform level identity at the numbers of
  the constants `K` of the step.
* `StepFrame.IsStepFamilies.exists_familyCoeff_eq_stepCoeff`: the coefficient of the first family
  is that of the step functional, in a setting which matches the world of the step.
* `StepFrame.IsStepFamilies.isReferenceNumbers` and `inv_M_le`: the facts on the reference
  coefficients, at the constants `K`.

## Implementation notes

`step_density_tori` gives one `K` for the steps of an order on all tori, so the statements about
`K` and the blocking factor are the same on every torus. The match of the world with a
setting of the chain (`StepWorld.IsLevelSetting`) and the identities of the earlier families
(`StepFrame.HasOldLevelFamilies`) are hypotheses of the comparison of the coefficients.

## References

* Core `thm:small-field-step`, `thm:step-density`(ii), (iii), `def:reference-coefficient`.
* [WL] `thm:densities`, `def:construction`, `eq:beta-definition`.
-/

public section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- **The data of steps exist at the numbers of every world**, and its constant of the
localisation is positive (Core `thm:small-field-step`). -/
theorem StepWorld.hasStepData (𝒲 : StepWorld Φ) : 𝒲.HasStepData where
  stepDataExist := by
    rw [𝒲.L_eq]
    exact 𝒲.stepData
  cloc_pos := 𝒲.cloc_pos

/-- **The data of every torus step are trivial and its domain of cells is the torus** (Core
`thm:step-density`(ii)). -/
theorem TorusStep.isTrivialFull {𝒲 : StepWorld Φ} {Dc : DensityCouplings N C}
    (𝒯 : TorusStep 𝒲 hk Rf Dc) : 𝒯.IsTrivialFull :=
  ⟨𝒯.ε₁_eq, 𝒯.ΩD_eq⟩

/-- **The first family of a torus step with the couplings of `ϱ_n` is a first family of the step of
`ϱ_n`** (Core `thm:step-density`(ii)), over a world of the frame with the torus sequence of the
scale `n + 1`. -/
theorem TorusStep.isFirstStepFamily (ϱ : Density C G n) (𝒲 : StepWorld (Φ.torusFrame hk))
    (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings) : Φ.IsFirstStepFamily hk Rf ϱ 𝒯.E :=
  ⟨𝒲, 𝒯, 𝒲.hasStepData, 𝒯.isTrivialFull, rfl⟩

namespace StepFrame.IsStepFamilies

variable {K : StepConsts G} {Dc : DensityCouplings N C} {ϱ : Density C G n}
  {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)}
  {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- **The first of the families of a step of `ϱ_n` is a first family of this step** (Core
`thm:step-density`(ii)). -/
theorem isFirstStepFamily (h : Φ.IsStepFamilies hk Rf K ϱ.couplings E Ec Rf') :
    Φ.IsFirstStepFamily hk Rf ϱ (E hk) := by
  obtain ⟨𝒲, -, 𝒯, hE, -⟩ := h
  exact hE hk ▸ 𝒯.isFirstStepFamily ϱ 𝒲

/-- **The level identity at the constants of a step** (Core `thm:small-field-step`(iii),
`eq:step-torus-identity`). The statement reads only the blocking factor and numbers of `K`. So for
a setting `P`, a regularity `ρ` and the radius `r_M` of `K`, its thresholds are common to the steps
with the constants `K` on all tori. -/
theorem hasLevelStepFamilies (h : Φ.IsStepFamilies hk Rf K Dc E Ec Rf') :
    TorusStep.HasLevelStepFamilies G C.L K.a₀v K.a₁v K.B₃ K.εBF := by
  obtain ⟨𝒲, rfl, -⟩ := h
  exact 𝒲.hasStepData.hasLevelStepFamilies

/-- **The coefficient of the first family of a step** (Core `def:polarisation`, [WL]
`eq:beta-definition`): there is a world with the constants `K` such that, in every setting `P`
which matches it (`StepWorld.IsLevelSetting`), if the earlier first families give their level
functionals (`StepFrame.HasOldLevelFamilies`), then the coefficient of the first family is that of
the step functional. These two conditions are assumed here (expected
from the choice of the constants in Core `thm:step-density`, and from Core
`thm:small-field-step`(iii), `eq:step-torus-identity`, at the earlier orders, by induction on the
step as for [WL] `eq:beta-definition`). -/
theorem exists_familyCoeff_eq_stepCoeff (h : Φ.IsStepFamilies hk Rf K ϱ.couplings E Ec Rf') :
    ∃ 𝒲 : StepWorld (Φ.torusFrame hk), 𝒲.consts = K ∧
      ∀ {n' m : ℕ} {hn : n ≤ n'} {P : ZeroCouplingSetting G C.L}
        {H : TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF}
        {ρ : ℝ} {g ϑ : ℕ → ℝ} {T : Fin n → TermFamily (N := N) (P.levelSeqDom n' m n hn)}
        (hs : 𝒲.IsLevelSetting hk ϱ.couplings P m hn H ρ g ϑ),
        (Φ.torusFrame hk).HasOldLevelFamilies ϱ.couplings P m hn hs.sequence ρ g ϑ T →
        Φ.c.familyCoeff hk (E hk) =
          Φ.c.stepCoeff ϱ.couplings.coupling ϱ.couplings.β n hk := by
  obtain ⟨𝒲, hK, 𝒯, hE, -⟩ := h
  exact ⟨𝒲, hK, fun hs ho ↦ IsFirstStepFamily.familyCoeff_eq_stepCoeff 𝒲 𝒯 (hE hk)
    𝒯.isTrivialFull hs ho⟩

/-- **The numbers of the reference coefficients at the constants of a step** (Core
`def:reference-coefficient`): among them the convergence of the coefficients along a chain of
tori, `cor:infinite-volume-coefficient`, for one choice of numbers on all tori. -/
theorem isReferenceNumbers (h : Φ.IsStepFamilies hk Rf K Dc E Ec Rf') :
    IsReferenceNumbers K.hG K.R₀ K.P₀ K.ref := by
  obtain ⟨𝒲, rfl, -⟩ := h
  exact 𝒲.reference

/-- The block size `M = L^e` of a step has `M⁻¹ ≤ δ₆` (Core `def:block-size`), so that the rate
`¼ min{δ₆, M⁻¹}` of `cor:infinite-volume-coefficient` is `(4M)⁻¹`. -/
theorem inv_M_le (h : Φ.IsStepFamilies hk Rf K Dc E Ec Rf') :
    ((C.L ^ C.eM : ℕ) : ℝ)⁻¹ ≤ K.ref.δ₆ := by
  obtain ⟨𝒲, rfl, -⟩ := h
  exact 𝒲.inv_M_le

end StepFrame.IsStepFamilies

end CoreLean.WilsonLoop
