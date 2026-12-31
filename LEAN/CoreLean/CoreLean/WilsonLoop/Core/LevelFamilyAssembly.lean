module

public import CoreLean.WilsonLoop.Core.LevelFluctuationStep
public import CoreLean.WilsonLoop.Core.LevelOrderZeroStep
public import CoreLean.WilsonLoop.Core.ZeroCouplingAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Topology.Sequences

/-!
# The families of a level from the steps on its tori

The first family of a step on a torus of the chain is that of upstream's `thm:small-field-step` with
data `ε₁ = 0` and the old families of the level (`ZeroCouplingSetting.exists_levelStep`).  This file
reads the clauses of our families along the chain from it, on the regular minimal configurations of
the level, for the family of order zero and for the whole family.

## Main definitions

* `ZeroCouplingSetting.HasLevelData`: the data of the steps at a level exist.

## Main statements

* `ZeroCouplingSetting.exists_hasNormalisationFamilyChainOn_of_hasLevelSteps`: **the families of
  order zero** give the normalisations of the level.
* `ZeroCouplingSetting.eventually_hasStepFamilyChainOver_of_hasLevelSteps`: **the whole families**
  give the step functional of the level, and are continuous in a parameter of the couplings.

## Implementation notes

* **Two sets of data.**  The families are formed at data with `ε₁ = 0`.  At a regular minimal
  configuration `U` the identities are read at a second step, whose data have the configuration `U`
  and which has the same couplings, numbers and cut-off (Core `thm:small-field-step`(iii)).
* **The order zero** depends on neither the couplings nor the old families, so it is formed for the
  old families `0`, with the coefficients `0` (upstream's `isRefCoefficient_zero`).
* **The order of the choices**: the constant `ρ` of the configurations after the constants `α`; then
  the bound `ε` of the thresholds, for the radius `r_M` of the numbers `𝔰`; both before the level.
* **The parameter.**  Upstream's clause (v) is for metric spaces in `Type`.  It gives the clause for
  a metric space in any universe along its convergent sequences
  (`continuous_of_forall_comp_metricSpace`).

## References

* Core `thm:small-field-step`(i)–(iii), (v), `eq:step-torus-identity`, `eq:small-domain-agreement`.
* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The data of the steps at a level**: on every torus there are data with `ε₁ = 0`, and every
regular minimal configuration with the constant `ρ` is the configuration of data of the step. -/
structure HasLevelData (P : ZeroCouplingSetting G L) (𝔰 : LevelStepNumbers G L) (cloc ρ : ℝ)
    {n : ℕ} (j : Fin (n + 1)) : Prop where
  trivial : ∀ m, ∃ D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)
    𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF, D.ε₁ = 0
  regular : ∀ m, ∀ U ∈ P.regularLevelSets ρ j m,
    ∃ D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le)
      𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF, 𝔰.B₃ * D.ε₁ ≤ cloc ∧
      D.U = U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)

/-- **The families of order zero of a level** ([WL] `lem:zero-coupling-family` with
`lem:infinite-volume`(ii)), from the steps on its tori.  The old families of the steps are `0`. -/
theorem exists_hasNormalisationFamilyChainOn_of_hasLevelSteps [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (P : ZeroCouplingSetting G L) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ {𝔰 : LevelStepNumbers G L}
      {hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e} {α : RegularFamilyConstants} {cloc γ C : ℝ}
      {ϑ g : ℕ → ℝ} {n : ℕ} {j : Fin (n + 1)} {𝔫 : FluctNums}
      {𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν
        𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀},
      P.HasLevelSteps 𝔰 hM α cloc γ C ϑ j.is_le 𝔫 𝒱 → IsStepRegime γ C ϑ g → 0 < cloc →
      P.HasLevelData 𝔰 cloc ρ j →
        P.HasNormalisationFamilyChainOn 𝔰.K α j (P.regularLevelSets ρ j) := by
  have := hsimple.nontrivial_lieSpace G.lieInput_of_compactSpace
  obtain ⟨ρ₀, hρ₀, hZ⟩ := P.exists_levelNormalisationStep
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' 𝔰 hM α cloc γ C ϑ g n j 𝔫 𝒱 hX hg hcloc hD _ m ↦ ?_⟩
  choose D hD₀ using fun l ↦ hD.trivial (m + l)
  have hDc (l) : 𝔰.B₃ * (D l).ε₁ ≤ cloc := by rw [hD₀, mul_zero]; exact hcloc.le
  have href (l i : ℕ) (_ : 1 ≤ i) (hij : i ≤ j)
      (hi : i ≤ (P.levelSeqDom n (m + l) j j.is_le).k)
      (c : ZoneChart (P.levelSeqDom n (m + l) j j.is_le)
        (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le) univ i hi) :
      IsRefCoefficient 𝔰.ρ.a₆ 𝔰.ρ.C₂₀ 𝔰.ρ.δ₆ 𝔰.ρ.Ct 𝔰.ρ.Cs (P.levelSeqDom n (m + l) j j.is_le)
        (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le) hi c
        (oldRegularTerms (α₀ := α.α₀) (α₁ := α.α₁) (κ := 𝔰.K.κ) α.E₀_pos.le
          (fun _ : Fin j ↦ .zero α.E₀_pos.le) i).toOldFamily ((0 : ℕ → ℝ) i / N)
        (32 * gridSide (P.levelSeqDom n (m + l) j j.is_le) (L ^ P.e) j) := by
    rw [oldRegularTerms_zero, Pi.zero_apply, zero_div]
    exact isRefCoefficient_zero (hsimple.simpleLie _) _ hi c 𝔰.Ct_pos.le
      (zero_le_one.trans 𝔰.one_le_Cs) α.E₀_pos.le _ rfl
      (P.thirtyTwo_mul_gridSide_le_ellT n (m + l) j j.is_le)
  choose X hχ hE hz hsp hs using fun l ↦ hX (m + l) (D l) (hDc l)
    (P.levelStepCouplings 𝔰.hasNumbers hM α.α₀_pos n (m + l) j j.is_le (D l) (hDc l) (hg.g_pos j)
      α.E₀_pos.le (fun _ ↦ .zero α.E₀_pos.le) (href l)) hg rfl
      fun _ ↦ RegularTerms.isFull _
  have hterms (l) := (hE l (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le).one_le_Br) ▸
    (hz l).terms
  choose T hT using hterms
  refine ⟨T, fun l ↦ ⟨P.levelZeroConstant n (m + l) j j.is_le 𝔫.F.γr,
    fun U hU ↦ ?_⟩, fun l ↦ ?_⟩
  · obtain ⟨D', hD', hDU⟩ := hD.regular (m + l) U hU
    obtain ⟨Y, -⟩ := hX (m + l) D' hD' ((P.levelStepCouplings 𝔰.hasNumbers hM α.α₀_pos n (m + l) j
      j.is_le (D l) (hDc l) (hg.g_pos j) α.E₀_pos.le (fun _ ↦ .zero α.E₀_pos.le)
      (href l)).withD D' hD') hg rfl (fun _ ↦ RegularTerms.isFull _)
    rw [hT]
    exact (hZ j.is_le hρ.le hρ' U hU Y rfl rfl rfl hDU _ ((hz l).identity D' hD' Y)).total
  · rw [hT, hT]
    exact FluctStep.ZeroRegion.agreeOnSmallDomains (X := X l) (hz (l + 1)).region
      (P.isCover_levelSeqDom n (m + l) j j.is_le) rfl rfl

/-- **The whole families of a level** (Core `thm:small-field-step`(i)–(iii), (v); [WL]
`lem:infinite-volume`(ii)), from the steps on its tori, for couplings which depend on a
parameter. -/
theorem eventually_hasStepFamilyChainOver_of_hasLevelSteps [ConnectedSpace G.carrier]
    [Nontrivial (LieSpace G.lieInput_of_compactSpace)] (hL : Odd L) (h49 : 49 ≤ L)
    (𝔰 : LevelStepNumbers G L) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
      (α : RegularFamilyConstants), ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ ε > (0 : ℝ),
      ∀ {cloc γ C : ℝ} {ϑ : ℕ → ℝ} {n : ℕ} {j : Fin (n + 1)} {𝔫 : FluctNums}
        {𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀
          𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀},
        P.HasLevelSteps 𝔰 hM α cloc γ C ϑ j.is_le 𝔫 𝒱 → 𝔫.εf = ϑ j → 𝔫.rM = 𝔰.rM → γ ≤ ε →
        0 < cloc → P.HasLevelData 𝔰 cloc ρ j → ∀ {Pm : Type*} [MetricSpace Pm] {g β : Pm → ℕ → ℝ},
        (∀ h, IsStepRegime γ C ϑ (g h)) → (∀ h, P.HasLimitCoefficients ϑ (g h) (β h) j) →
        (Continuous fun h ↦ g h j) → (∀ i ≤ (j : ℕ), 1 ≤ i → Continuous fun h ↦ β h i) →
        (∀ m, ∃ T : Pm → ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le) (i + 1)
            α.α₀ α.α₁ α.E₀ 𝔰.K.κ,
          (∀ h, IsOldFamilyChain ρ (g h) (β h) (stepCutoff ϑ) (T h)) ∧
          ∀ (i : Fin j) (l : ℕ), ContinuousAtRealPairs
            (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le) (i + 1) α.α₀ α.α₁
            fun h ↦ (T h i l).E) →
          P.HasStepFamilyChainOver 𝔰.K α g β (stepCutoff ϑ) j (P.regularLevelSets ρ j) := by
  filter_upwards [(eventually_levelFluctuationStep_blockRegime hL (by omega) 𝔰.K
    𝔰.stepDataExist 𝔰.one_le_B₃).filter_mono (regime_le_blockRegime G L),
    analyticAt_levelFunction] with P hU hZ hM α
  obtain ⟨ρ₀, hρ₀, hU⟩ := hU hM α.α₀_pos α.α₁_pos
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' ↦ ?_⟩
  obtain ⟨ε, hε, hU⟩ := hU ρ hρ hρ' 𝔰.rM 𝔰.rM_pos
  refine ⟨ε, hε, ?_⟩
  intro cloc γ C ϑ n j 𝔫 𝒱 hX hεf hrM hγ hcloc hD Pm _ g β hg hβ hgc hβc hold
  obtain _ | ⟨⟨h₀⟩⟩ := isEmpty_or_nonempty Pm
  · exact hasStepFamilyChainOver_iff.2 isEmptyElim
  intro _ m
  obtain ⟨T, hT, hTc⟩ := hold m
  choose D hD₀ using fun l ↦ hD.trivial (m + l)
  have hDc (l) : 𝔰.B₃ * (D l).ε₁ ≤ cloc := by rw [hD₀, mul_zero]; exact hcloc.le
  have href (h) := 𝔰.isRefCoefficient α.α₀_pos α.α₁_pos α.E₀_pos (hT h) (hβ h)
  choose X hχ hE _ hsp hs using fun h l ↦ hX (m + l) (D l) (hDc l)
    (P.levelStepCouplings 𝔰.hasNumbers hM α.α₀_pos n (m + l) j j.is_le (D l) (hDc l)
      ((hg h).g_pos j) α.E₀_pos.le (fun i ↦ T h i l) (href h l)) (hg h) rfl
      fun _ ↦ RegularTerms.isFull _
  have hs' (h l) := hs h l (hD₀ l)
  have hterms (h l) := (hE h l (P.levelPairSetting 𝔰.K.A hM n (m + l) j j.is_le).one_le_Br) ▸
    (hs' h l).terms
  refine ⟨fun h l ↦ (hterms h l).toRegularTerms, fun h l ↦ ?_, fun h l ↦ ?_, fun l ↦ ?_⟩
  · have hstep : P.IsStepFamilyOn (g h) (β h) (stepCutoff ϑ) (P.regularLevelSets ρ j (m + l))
        (hterms h l).toRegularTerms.E
        (Complex.exp (-(P.levelZeroConstant n (m + l) j j.is_le 𝔫.F.γr : ℂ))) := by
      intro U hUρ
      obtain ⟨D', hD', hDU⟩ := hD.regular (m + l) U hUρ
      obtain ⟨Y, hY, -⟩ := hX (m + l) D' hD' ((P.levelStepCouplings 𝔰.hasNumbers hM α.α₀_pos n
        (m + l) j j.is_le (D l) (hDc l) ((hg h).g_pos j) α.E₀_pos.le (fun i ↦ T h i l)
        (href h l)).withD D' hD') (hg h) rfl (fun _ ↦ RegularTerms.isFull _)
      exact ((hU (g h) (β h) (stepCutoff ϑ) ϑ (hg h).g_pos
        (fun i ↦ ⟨isStepCutoff_stepCutoff ((hg h).ϑ_pos i), ((hg h).ϑ_le i).trans hγ⟩)
        (hT h) l U hUρ (X h l) 𝒱 rfl rfl rfl _ rfl rfl rfl
        (fun i ↦ congrArg (·.E)
          (oldRegularTerms_succ (hE₀ := α.E₀_pos.le) (T := fun i ↦ T h i l) i))
        hrM hεf (hχ h l) _ rfl D' hD' Y
        (StepCut.ext fun b ↦ (hY b).trans (hχ h l b).symm) hDU _ rfl).2 (hs' h l)).step
    exact ⟨⟨_, hstep⟩, hstep.exists_isFamilyOf hL 𝔰.K.isAdmissible hM hρ α.α₀_pos α.α₁_pos
      (hZ n (m + l) j).continuousAt⟩
  · refine (hs' h (l + 1)).agreeOnSmallDomains (X := X h l) (hsp h (l + 1))
      (fun _ ↦ RegularTerms.isFull _) (P.isCover_levelSeqDom n (m + l) j j.is_le) rfl rfl rfl
      (fun _ _ _ ↦ rfl)
      (fun _ _ ↦ (hχ h l _).trans (hχ h (l + 1) _).symm) fun i h1 hij ↦ ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 h1)
    have h' := (hT h).agree ⟨i, hij⟩ l
    rwa [← oldRegularTerms_succ (hE₀ := α.E₀_pos.le) (T := fun i ↦ T h i l) ⟨i, hij⟩,
      ← oldRegularTerms_succ (hE₀ := α.E₀_pos.le) (T := fun i ↦ T h i (l + 1)) ⟨i, hij⟩] at h'
  · intro Z hZ z _ q hq hq₁ hq₂
    -- upstream's clause (v), along the continuous maps from the metric spaces in `Type`
    refine continuous_of_forall_comp_metricSpace fun φ hφ ↦ ?_
    refine (hs' h₀ l).cont _ (fun h ↦ X (φ h) l) (fun _ _ ↦ RegularTerms.isFull _)
      (P.cont_levelStepCouplings 𝔰.hasNumbers hM
      α.α₀_pos n (m + l) j j.is_le (D l) (hDc l) (fun h ↦ (hg (φ h)).g_pos j) α.E₀_pos.le
      (fun h i ↦ T (φ h) i l) (fun h ↦ href (φ h) l) (hgc.comp hφ)
      (fun i hi h1 ↦ (hβc i hi h1).comp hφ) fun i ↦ (hTc i l).comp hφ) (fun h ↦ ?_) (fun b ↦ ?_)
      Z hZ q hq hq₁ hq₂ z
    · exact StepCut.ext fun b ↦ (hχ (φ h) l b).trans (hχ h₀ l b).symm
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (ϑ j))] with t ht _
      rw [hχ]
      exact continuousAt_stepCutoff ht

end CoreLean.WilsonLoop.ZeroCouplingSetting
