module

public import CoreLean.WilsonLoop.Core.LevelSmallFieldStep
import CoreLean.WilsonLoop.Core.FluctuationConstants

/-!
# A uniform bound for the fluctuation constant of a level

The estimate of the first family in [WL] `prop:coefficients`(i) uses the bound
`C₇ C₁₁ εᶠ exp (-κ d(X))` for the fluctuation term of Core `eq:step-family`.
The constant multiplying `εᶠ` must be uniform in the level, the torus and the couplings.

## Main statements

* `exists_saturating_coupling` finds a positive coupling at which the Gaussian threshold
  condition holds with equality and determines the largest admissible denominator.
* `IsLevelStep.exists_fluctStep_le` gives the step with the cut-off of the construction and
  bounds its `C₁₁` by the constant `C` of `IsLevelStep`.

## Implementation notes

`IsLevelStep.exists_potentials` chooses the fluctuation numbers and potentials for a given
level and threshold before the torus, the data and the coupling. The numbers can therefore
vary with the level and threshold. To bound the resulting `C₁₁`, we use the same choice twice,
once at the prescribed coupling and once at the coupling giving equality for `C`.
Only the prescribed coupling has to come from an `IsStepRegime`.

## References

* [WL] `eq:beta-split`, `prop:coefficients`(i).
* Core `thm:fluctuation-integral`(iii), `thm:small-field-step`, `eq:step-family`.
-/

public section

namespace CoreLean.WalkFamilies.FluctStep

open Lattices RetainedSmallField RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom}
  {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ}
  {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- The constant `C₁₁` in Core `thm:fluctuation-integral` is at least one, by the
last term in its defining maximum. -/
theorem one_le_C₁₁ (X : FluctStep 𝔫 𝒢 𝒞) : 1 ≤ X.C₁₁ := by
  have hκ : 0 ≤ κ := le_trans (by unfold kappaL; positivity) X.hκ
  have hL : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hM : (1 : ℝ) ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := one_le_pow₀ hL
  refine le_max_of_le_right (le_max_of_le_right ?_)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL hM)))
    (Real.one_le_exp (by positivity))

/-- The first threshold condition of Core `thm:fluctuation-integral` forces the
threshold below one, as needed to saturate the Gaussian condition. -/
theorem εf_lt_one (X : FluctStep 𝔫 𝒢 𝒞) : 𝔫.εf < 1 := by
  have hκ : 0 ≤ κ := le_trans (by unfold kappaL; positivity) X.hκ
  calc
    𝔫.εf ≤ X.C₁₁ * 𝔫.εf := le_mul_of_one_le_left X.εf_pos.le X.one_le_C₁₁
    _ ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) := X.thr₁
    _ ≤ PolymerGrid.c7 := mul_le_of_le_one_right PolymerGrid.c7_pos.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
    _ < 1 := PolymerGrid.c7_lt_one

end CoreLean.WalkFamilies.FluctStep

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

/-- For a threshold `0 < t < 1` and `C > 0`, there is a positive coupling at which
`exp (-(t/g)²/C) = t`. At this coupling, every denominator satisfying the Gaussian condition
of Core `thm:fluctuation-integral` is at most `C`. -/
theorem exists_saturating_coupling {t C : ℝ} (ht : 0 < t) (ht' : t < 1) (hC : 0 < C) :
    ∃ g : ℝ, 0 < g ∧ Real.exp (-(t / g) ^ 2 / C) = t ∧
      ∀ D : ℝ, Real.exp (-(t / g) ^ 2 / D) ≤ t → D ≤ C := by
  have hpos : 0 < C * -Real.log t := mul_pos hC (neg_pos.mpr (Real.log_neg ht ht'))
  let g := t / Real.sqrt (C * -Real.log t)
  have hg : 0 < g := div_pos ht (Real.sqrt_pos.mpr hpos)
  have hsq : (t / g) ^ 2 = C * -Real.log t := by
    unfold g
    rw [div_div_cancel₀ ht.ne', Real.sq_sqrt hpos.le]
  have heq : Real.exp (-(t / g) ^ 2 / C) = t := by
    rw [hsq, neg_div, mul_div_cancel_left₀ _ hC.ne', neg_neg, Real.exp_log ht]
  refine ⟨g, hg, heq, ?_⟩
  intro D hD
  -- For D > C the weight at D would be strictly greater than the weight at C.
  refine le_of_not_gt fun hCD ↦ ?_
  have hle := Real.exp_le_exp.mp (hD.trans_eq heq.symm)
  rw [neg_div, neg_div, neg_le_neg_iff, hsq] at hle
  exact (div_lt_div_of_pos_left hpos hC hCD).not_ge hle

open RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The step of Core `thm:small-field-step` with the cut-off `stepCutoff ϑ j` and
`C₁₁ ≤ C`, for the fluctuation estimate of [WL] `prop:coefficients`(i).

Assume `IsLevelStep` at the setting and `0 < ϑ j ≤ γ`. The numbers and potentials
work on every torus, for every admissible datum and every coupling of the regime
with full old families. The step has the prescribed radii and constant `E₀`, and satisfies
`StepTheorem` when `D.ε₁ = 0`. -/
theorem IsLevelStep.exists_fluctStep_le {P : ZeroCouplingSetting G L} {𝔰 : LevelStepNumbers G L}
    {hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e} {α : RegularFamilyConstants} {cJ γJ cloc γ C : ℝ}
    (h : P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C) {ϑ : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n)
    (hϑ : 0 < ϑ j) (hϑγ : ϑ j ≤ γ) :
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc
      (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
      𝔫.εf = ϑ j ∧ 𝔫.rM = 𝔰.rM ∧ 𝔫.F.cGam ≤ cJ ∧ 𝔫.γ ≤ γJ ∧
      ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
          𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
        (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
          α.α₀ α.α₁ α.E₀) {g : ℕ → ℝ}, IsStepRegime γ C ϑ g → 𝒞.g = g j →
        (∀ i, (𝒞.T i).IsFull) →
        ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
          X.C₁₁ ≤ C ∧ X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧
          (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧ (D.ε₁ = 0 → StepTheorem X 𝒱) := by
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, H⟩ := h.exists_potentials (ϑ j) hϑ hϑγ n j hj
  refine ⟨𝔫, 𝒱, hε, hr, hF, hγ, ?_⟩
  intro m D hD 𝒞 g hg hgj hfull
  -- Construct the step at the given coupling with the cut-off of the first family.
  obtain ⟨hex, hstep⟩ := H m D hD 𝒞
  have hcut : IsStepCutoff (stepCutoff ϑ j) 𝔫.εf := by
    rw [hε]
    exact isStepCutoff_stepCutoff hϑ
  obtain ⟨X, hX⟩ := hex hfull (hcut.toStepCut (stepCutoff_mem_Icc ϑ j) _)
    (by
      rw [hgj]
      exact hg.exp_le j)
  have hχ (b) : X.cut.χ b = stepCutoff ϑ j := by
    rw [hX]
    rfl
  -- Change only the coupling. Both steps use the same numbers, so their C₁₁ agree by definition.
  have hC : X.C₁₁ ≤ C := by
    have ht : ϑ j < 1 := hε ▸ X.εf_lt_one
    obtain ⟨g₀, hg₀, heq, hmax⟩ := exists_saturating_coupling hϑ ht h.C_pos
    obtain ⟨Y, -⟩ := (H m D hD { 𝒞 with g := g₀, g_pos := hg₀ }).1 hfull X.cut heq.le
    apply hmax
    rw [← hε]
    exact Y.thr₂
  obtain ⟨hradii, hE, htheorem⟩ := hstep X
  exact ⟨X, hχ, hC, hradii, hE, fun hzero ↦ htheorem hfull hzero ⟨_, hχ⟩⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
