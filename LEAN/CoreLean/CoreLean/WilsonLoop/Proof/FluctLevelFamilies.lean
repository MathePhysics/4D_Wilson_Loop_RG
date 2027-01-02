module

public import CoreLean.WilsonLoop.Core.LevelFamilyAssembly

/-!
# The whole family, its order-zero part and the fluctuation terms of a level

## Main definitions

`HasFluctSteps` records the local bound for the fluctuation terms of the very step that
produces the first family in Core `eq:step-family`. Its projection to `HasLevelSteps` lets
the induction on the earlier levels use the same numbers and potentials.

## Main statements

`eventually_exists_fluct_triple` gives the two total identities on the regular minimal
configurations of a torus and the termwise difference needed for [WL] `eq:beta-split`.
The small bound on this difference is the input to the polarisation estimate in the
proof of [WL] `prop:coefficients`(i).

## Implementation notes

The old families enter both totals through the same couplings. At trivial data we
obtain all three families from a single step. At a regular configuration we change
only the data, matching the cut-offs to evaluate the whole family. The order-zero
identity works for the changed data without any restriction on the old families.

## References

* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`, `eq:beta-split`,
  `eq:polarisation-coefficient`, `prop:coefficients`(i).
* Core `thm:small-field-step`(i),(iii), `eq:step-family`, `thm:fluctuation-integral`(iii),
  `prop:polarisation`(i).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open RetainedSmallField RetainedUnit WalkFamilies GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- Steps on every torus of the level, with the local regularity and small bound of the
fluctuation part of Core `eq:step-family` assumed here (expected from
`thm:fluctuation-integral`(iii)). Only at data with `ε₁ = 0` do we require the bound and
`StepTheorem`. The difference is taken before summing over polymers or base points. -/
def HasFluctSteps (P : ZeroCouplingSetting G L) (𝔰 : LevelStepNumbers G L)
    (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e) (α : RegularFamilyConstants) (cloc γ C : ℝ) (ϑ : ℕ → ℝ)
    {n j : ℕ} (hj : j ≤ n) (𝔫 : FluctNums)
    (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν
      𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀) : Prop :=
  ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
      𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
    (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
      α.α₀ α.α₁ α.E₀) {g : ℕ → ℝ}, IsStepRegime γ C ϑ g → 𝒞.g = g j →
    (∀ i, (𝒞.T i).IsFull) → ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
      (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧ X.ZeroOrderStep ∧
      X.OldSpaceRegion ∧ (D.ε₁ = 0 → StepTheorem X 𝒱 ∧
        ∃ F : LocalRegularTerms (P.levelPairSetting 𝔰.K.A hM n m j hj)
          (j + 1) α.α₀ α.α₁ (PolymerGrid.C7 * (C * ϑ j)) 𝔰.K.κ,
          F.E = X.newE 𝒱 𝔰.K.A.Br 𝔰.K.A.one_le_Br - X.zeroE 𝔰.K.A.Br 𝔰.K.A.one_le_Br)

/-- Forget the bound on the difference, retaining the same steps for the induction of
[WL] `lem:infinite-volume`. -/
theorem HasFluctSteps.hasLevelSteps {P : ZeroCouplingSetting G L} (𝔰 : LevelStepNumbers G L)
    (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e) (α : RegularFamilyConstants) (cloc γ C : ℝ) (ϑ : ℕ → ℝ)
    {n j : ℕ} (hj : j ≤ n) (𝔫 : FluctNums)
    (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν
      𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀)
    (h : P.HasFluctSteps 𝔰 hM α cloc γ C ϑ hj 𝔫 𝒱) :
    P.HasLevelSteps 𝔰 hM α cloc γ C ϑ hj 𝔫 𝒱 := by
  intro m D hD 𝒞 g hg hgj hfull
  obtain ⟨X, hχ, hE, hz, ho, hs⟩ := h m D hD 𝒞 hg hgj hfull
  exact ⟨X, hχ, hE, hz, ho, fun h₀ ↦ (hs h₀).1⟩

/-- The same steps suffice for a smaller upper bound on couplings and thresholds in
Core `thm:small-field-step`. -/
theorem HasFluctSteps.mono {P : ZeroCouplingSetting G L} {𝔰 : LevelStepNumbers G L}
    {hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e} {α : RegularFamilyConstants} {cloc γ γ' C : ℝ}
    {ϑ : ℕ → ℝ} {n j : ℕ} {hj : j ≤ n} {𝔫 : FluctNums}
    {𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν
      𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀}
    (h : P.HasFluctSteps 𝔰 hM α cloc γ C ϑ hj 𝔫 𝒱) (hγ : γ' ≤ γ) :
    P.HasFluctSteps 𝔰 hM α cloc γ' C ϑ hj 𝔫 𝒱 := by
  intro m D hD 𝒞 g hg
  exact h m D hD 𝒞 (hg.mono hγ)

/-- On each torus the whole family and its order-zero part realise the two identities
of Core `thm:small-field-step`(iii) and [WL] `lem:zero-coupling-family` on the same regular
minimal configurations. Their termwise difference has the local bound used in [WL]
`prop:coefficients`(i). The radius and then the threshold bound are chosen before the level.

We assume the steps with the local fluctuation estimate (`HasFluctSteps`, expected from
Core `thm:small-field-step` and `thm:fluctuation-integral`(iii)), the trivial and regular
data (`HasLevelData`), and the old families and limit coefficients of the induction in
[WL] `lem:infinite-volume`. -/
theorem eventually_exists_fluct_triple [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] (hL : Odd L) (h49 : 49 ≤ L)
    (𝔰 : LevelStepNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
      (α : RegularFamilyConstants), ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ ε > (0 : ℝ),
      ∀ {cloc γ C : ℝ} {ϑ : ℕ → ℝ} {n : ℕ} {j : Fin (n + 1)} {𝔫 : FluctNums}
        {𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀
          𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀},
        P.HasFluctSteps 𝔰 hM α cloc γ C ϑ j.is_le 𝔫 𝒱 → 𝔫.εf = ϑ j → 𝔫.rM = 𝔰.rM → γ ≤ ε →
        0 < cloc → P.HasLevelData 𝔰 cloc ρ j → ∀ {g β : ℕ → ℝ},
        IsStepRegime γ C ϑ g → P.HasLimitCoefficients ϑ g β j →
        ∀ (m : ℕ) (U : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le) (i + 1)
            α.α₀ α.α₁ α.E₀ 𝔰.K.κ), IsOldFamilyChain ρ g β (stepCutoff ϑ) U →
        ∃ (T : RegularTerms (P.levelPairSetting 𝔰.K.A hM n m j j.is_le)
              (j + 1) α.α₀ α.α₁ α.E₀ 𝔰.K.κ)
          (Z : LocalRegularTerms (P.levelPairSetting 𝔰.K.A hM n m j j.is_le)
              (j + 1) α.α₀ α.α₁ α.E₀ 𝔰.K.κ)
          (F : LocalRegularTerms (P.levelPairSetting 𝔰.K.A hM n m j j.is_le)
              (j + 1) α.α₀ α.α₁ (PolymerGrid.C7 * (C * ϑ j)) 𝔰.K.κ)
          (z z₀ : ℂ), F.E = T.E - Z.E ∧
          P.IsStepFamilyOn g β (stepCutoff ϑ) (P.regularLevelSets ρ j m) T.E z ∧
          P.IsNormalisationFamilyOn (P.regularLevelSets ρ j m) Z.E z₀ := by
  filter_upwards [(eventually_levelFluctuationStep_blockRegime hL (by omega) 𝔰.K
    𝔰.stepDataExist 𝔰.one_le_B₃).filter_mono (regime_le_blockRegime G L)] with P hstep hM α
  obtain ⟨ρ₁, hρ₁, hstep⟩ := hstep hM α.α₀_pos α.α₁_pos
  obtain ⟨ρ₂, hρ₂, hzero⟩ := P.exists_levelNormalisationStep
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ ↦ ?_⟩
  obtain ⟨hρs, hρz⟩ := le_min_iff.mp hρ₀
  obtain ⟨ε, hε, hstep⟩ := hstep ρ hρ hρs 𝔰.rM 𝔰.rM_pos
  refine ⟨ε, hε, ?_⟩
  intro cloc γ C ϑ n j 𝔫 𝒱 hX hεf hrM hγ hcloc hD g β hg hβ m U hU
  -- At the first torus of the given chain, use the actual old terms also for order zero.
  obtain ⟨D, hD₀⟩ := hD.trivial m
  have hDc : 𝔰.B₃ * D.ε₁ ≤ cloc := by
    rw [hD₀, mul_zero]
    exact hcloc.le
  have href := 𝔰.isRefCoefficient α.α₀_pos α.α₁_pos α.E₀_pos hU hβ 0
  let 𝒞 := P.levelStepCouplings 𝔰.hasNumbers hM α.α₀_pos n m j j.is_le D hDc
    (hg.g_pos j) α.E₀_pos.le (fun i ↦ U i 0) href
  obtain ⟨X, hχ, hE, hz, -, hs⟩ := hX m D hDc 𝒞 hg rfl (fun _ ↦ RegularTerms.isFull _)
  obtain ⟨hs, F, hF⟩ := hs hD₀
  have hE₀ := hE (P.levelPairSetting 𝔰.K.A hM n m j j.is_le).one_le_Br
  have hT := hE₀ ▸ hs.terms
  obtain ⟨Z, hZ⟩ := hE₀ ▸ hz.terms
  let z₀ : ℂ := P.levelZeroConstant n m j j.is_le 𝔫.F.γr
  refine ⟨hT.toRegularTerms, Z, F, Complex.exp (-z₀), z₀, ?_⟩
  rw [hZ]
  refine ⟨hF, ?_⟩
  -- Evaluate both identities at the same new datum. Only X needs the step theorem.
  unfold IsStepFamilyOn IsNormalisationFamilyOn
  refine forall_and.mp fun V ↦ forall_and.mp fun hV ↦ ?_
  obtain ⟨D', hD', hDV⟩ := hD.regular m V hV
  obtain ⟨Y, hY, -⟩ := hX m D' hD' (𝒞.withD D' hD') hg rfl (fun _ ↦ RegularTerms.isFull _)
  have hcut : Y.cut = X.cut := StepCut.ext fun b ↦ (hY b).trans (hχ b).symm
  constructor
  · exact ((hstep g β (stepCutoff ϑ) ϑ hg.g_pos
      (fun i ↦ ⟨hg.isStepCutoff i, (hg.ϑ_le i).trans hγ⟩) hU 0 V hV X 𝒱 rfl rfl rfl _ rfl
      rfl rfl (fun i ↦ congrArg (·.E)
        (oldRegularTerms_succ (hE₀ := α.E₀_pos.le) (T := fun i ↦ U i 0) i))
      hrM hεf hχ _ rfl D' hD' Y hcut hDV _ rfl).2 hs).step
  · exact (hzero j.is_le hρ.le hρz V hV Y rfl rfl rfl hDV _ (hz.identity D' hD' Y)).total

end CoreLean.WilsonLoop.ZeroCouplingSetting
