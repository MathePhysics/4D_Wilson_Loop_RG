module

public import CoreLean.WilsonLoop.Core.CloseTransports
public import CoreLean.WilsonLoop.Core.PreparatoryNumbers
public import CoreLean.WilsonLoop.Core.StageBoundaryDeviation
public import CoreLean.WilsonLoop.Core.StageCascadeStep
public import CoreLean.WilsonLoop.Core.StageCubeTests
public import CoreLean.WilsonLoop.Core.StageDataTests

/-!
# The tests of a stage imply the earlier ones: the proof — `prop:preparatory-tests`

This file proves `prop:preparatory-tests` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
from `lem:two-minimisers`(ii).  The statement is formed in `Core/PreparatoryTests.lean`
(`MinimiserConstants.IsPreparatoryConstants`).

## Main statements

* `Label.IsSmallOld.StageNewBackground.earlierTestsPass`: the conclusions (i)–(vi) of the
  proposition from the properties of the new background `Û = U^{(m+1)}_{n,X}` and the smallness
  conditions of the stage.
* `MinimiserConstants.eventually_exists_isPreparatoryConstants`: **`prop:preparatory-tests`**.

## Implementation notes

* **What it rests on.**  The proof uses one statement without proof,
  `MinimiserConstants.eventually_exists_twoMinimisersComparison` (`lem:two-minimisers`(ii)).
  `lem:two-averages` and `lem:cube-comparison` are derived.
* **The constants.**  For numbers `K` of `thm:minimiser`, the rates `δ₂` of
  `lem:localised-background` and `δ'` of `lem:two-averages` are chosen before the block
  size `M_c`. The proposition uses `½ min(δ₂, δ')`. After `M_c` come the numbers `Q` of
  `lem:localised-background`, the bound `a₀` of `a_⋆`, `K_pr` and `c_pr`.  They depend on these
  numbers and on `G`, `r_G` and `L`, and none of them on `a_⋆`, on which the Core lets `c_pr`
  depend. The Core chooses `K_pr` before `M_c`. Here `Q.preparatoryConstant` uses `Q.Cc` and
  `Q.K₃`, for which `eventually_exists_twoMinimisersComparison` gives no uniform bound in `M_c`.

## References

* Core, `prop:preparatory-tests` and its proof, `eq:preparatory-conditions`, `lem:two-minimisers`,
  `lem:two-averages`, `lem:cube-comparison`, `lem:cascade-factor`, `def:minimal-sequence`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator ENNReal

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L eMc : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {Cs cs cA t cr Ar : ℝ}

namespace Label.IsSmallOld

variable {S : ParameterSystem} {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
  {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ S.L}
  {𝔫 : StageNumbers S.toCubeSystem G} {m : ℕ} {α ν : ℝ} {hm : P.oldOrder n + m < n}
  {W : Data G S.toScales}

/-- **The conclusions of `prop:preparatory-tests`** (Core) from the properties of the new
background `Û = U^{(m+1)}_{n,X}` (`StageNewBackground`), the smallness of the bounds `α` and `ν`
(`MinimiserConstants.IsPreparatoryFieldSmall`), the conditions of the stage on the thresholds
(`LocalisedBackgroundConstants.IsPreparatoryStageSmall`) and the regime of the cascade, for the
number `δ̄_j ≤ 2 c₂`.  The data of `U_{𝖸_X}` are regular by `hreg`. -/
theorem StageNewBackground.earlierTestsPass (hU : hX.StageNewBackground hL 𝔫 α ν m hm W)
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    (hnum : 𝔫.HasSystemNumbers n)
    -- the lemmas on two minimisers
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h' : K.TwoAveragesComparison hr hG eMc Kd Q cA) (hs : IsAxialStraightConstants hr hG Cs cs)
    (ht : 𝔫.𝔱.HasCloseTransports t) (hδ₂ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc)
    -- the numbers
    (hκβ : S.κs ≤ P.β / 4) (hsm : K.IsPreparatoryFieldSmall Kd eMc Q Cs cs cA t cr Ar α ν)
    {a : AdmissibleConstants} {ĝ : ℕ → ℝ}
    (hreg : S.IsCascadeRegime a ĝ (P.startDepth S.toCubeSystem n) n)
    (hst : Q.IsPreparatoryStageSmall Cs S P.β α ν (a.cascadeThreshold S.L ĝ (P.oldOrder n + m))
      (P.oldOrder n + m))
    (hδbar : a.cascadeThreshold S.L ĝ (P.oldOrder n + m) ≤ 2 * regAvgSmallConst G r L)
    (hdata : IsRegularData 𝔫.cubeTest.hr (ℓ.stageBoundarySeq X 𝔫 (P.oldOrder n + m) hm)
      (ℓ.stageBoundaryRegion X (P.oldOrder n + m)) (ℓ.stageBoundaryData 𝔫 (P.oldOrder n + m) hm W)
      𝔫.cubeTest.a₁v)
    (hg : 0 ≤ S.coupling (P.oldOrder n + m))
    -- the tests of the stage
    {A' : Fin 4 × Site (S.cellNum (P.oldOrder n + m)) → LieSpace 𝔫.cubeTest.hG}
    (hφ : hX.stageFactor hL 𝔫 m hm W ≠ 0)
    (hA : ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (fun μ y ↦ val (A' (μ, y))) ≠ 0) :
    hX.EarlierTestsPass hL 𝔫 (a.cascadeThreshold S.L ĝ (P.oldOrder n + m)) m hm W A' := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hχ := left_ne_zero_of_mul hφ
  have hκ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  have hκβ' : 𝔫.κs ≤ P.β / 4 := hnum.κs_eq ▸ hκβ
  have hβ := P.β_pos.le
  have hν : 0 ≤ ν := by linarith [hsm.cubeComparison.ν_nonneg]
  have hα := hsm.cubeComparison.α_nonneg
  have hεj := hnum.ε_eq _ hm.le
  have hεpos := (S.ε_pos _ (hm.le.trans ℓ.ord_le)).le
  have hεj' := hnum.ε_eq (P.oldOrder n + m + 1) hm
  have hϑj := hnum.ϑ_eq _ hm.le
  have hϑj' := hnum.ϑ_eq (P.oldOrder n + m + 1) hm
  have hε : ∀ i, P.oldOrder n ≤ i → i ≤ P.oldOrder n + m → 𝔫.ε (i + 1) ≤ 2 * 𝔫.ε i := by
    intro i _ hi
    rw [hnum.ε_eq _ (by omega), hnum.ε_eq _ (by omega), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (hreg.ε_succ_le i (by omega))
  have hεs := hε _ (Nat.le_add_right _ _) le_rfl
  have hϑs : 𝔫.ϑ (P.oldOrder n + m + 1) ≤ 2 * 𝔫.ϑ (P.oldOrder n + m) := by
    rw [hϑj, hϑj', ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (hreg.ϑ_succ_le _ hm)
  have hεtop : 𝔫.ε (P.oldOrder n + m) ≠ ⊤ := hεj ▸ ENNReal.ofReal_ne_top
  have hεreal : (𝔫.ε (P.oldOrder n + m)).toReal = S.ε (P.oldOrder n + m) := by
    rw [hεj, ENNReal.toReal_ofReal hεpos]
  exact
    { isStageRegular := hU.isStageRegular
      cascadeFunction_eq_one := by
        refine hU.cascadeFunction_eq_one hS h hδ₂ hs hsm.cubeComparison hκ hε ?_ hχ
        rw [hεj, ← ENNReal.ofReal_mul hβ]
        exact ENNReal.ofReal_le_ofReal hst.plaquettes_le
      test_le := fun c hc hd ↦ by
        refine hU.test_le hS h𝔱.usesAxialOrMeanTransports h hs hsm.cubeComparison hκ hκβ'
          hst.eight_le_R hεs ?_ hχ hc hd
        rw [hεj, ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hst.test_le
      test_succ_le := fun hm' c hc ↦ by
        refine hU.test_succ_le hS h𝔱.usesAxialOrMeanTransports h hs hsm.cubeComparison hκ hκβ'
          hst.eight_le_R_succ ?_ hχ hm' hc
        rw [hεj', ← ENNReal.ofReal_mul (by linarith)]
        exact ENNReal.ofReal_le_ofReal hst.test_succ_le
      axialCutoff_eq_one := hU.axialCutoff_eq_one ht hα hsm.α_le hsm.two_mul_α_le hν hsm.ν_le
        (hst.transports_lt.trans_eq hεreal.symm)
      isRegularData_boundaryData := hdata
      cubeDeviation_le := fun c hc ↦ by
        refine hU.cubeDeviation_stageStepField_le hS h𝔱 h h' hs
          (hsm.cubeComparison.mono_right hν (by linarith)) hsm.twoAverages hst.eight_le_R_succ hdata
          ?_ ?_ hϑs (hnum.g_eq _ hm.le ▸ hg) hA hc
        · exact hϑj ▸ ENNReal.ofReal_le_ofReal hst.deviation_le
        · exact hϑj' ▸ ENNReal.ofReal_le_ofReal hst.deviation_succ_le
      plaqDev_le := fun p hp hpD ↦ by
        refine hU.plaqDev_le_of_mem_stageFineBonds hκ hν hεs hεtop hχ ?_ hst.four_mul_ν_le hδbar hp
          hpD
        rw [hεreal, hnum.κs_eq]
        exact hreg.mul_ε_le _ hm.le }

end Label.IsSmallOld

/-! ### The proposition -/

/-- **`prop:preparatory-tests` for given numbers of the lemmas** (Core).  Let `K` be numbers of
`thm:minimiser`, `Kd` and `Q` numbers with which `lem:two-minimisers`(ii) and `lem:two-averages`
hold for the block size `M_c = L^{eMc}`, `32 log L ≤ 27 δ₂ M_c` (`def:minimal-sequence`).  There are
a bound `a₀ > 0` of `a_⋆`, a constant `A ≥ 1` and a number `c > 0` such that the proposition holds
with the rate `½ δ₂` for every `a_⋆ ≤ a₀`. -/
theorem MinimiserConstants.TwoMinimisersComparison.exists_isPreparatoryConstants
    [ConnectedSpace G.carrier] (hL : 28 ≤ L) (hcA : 0 < cA)
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (h' : K.TwoAveragesComparison hr hG eMc Kd Q cA)
    (hδ₂ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) :
    ∃ a₀ > (0 : ℝ), ∃ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ aStar ≤ a₀,
      K.IsPreparatoryConstants hr hG eMc aStar A (Q.δ₂ / 2) c := by
  obtain ⟨Cs, cs, hs, hcube⟩ := exists_forall_isCubeComparisonSmall (L := L) hr hG
  obtain ⟨cb, Ab, hcb, hAb, hback⟩ := K.exists_stageNewBackground hr hG
  obtain ⟨cr, Ar, hcr, hAr, hdata⟩ :=
    Label.IsSmallOld.exists_isRegularData_stageBoundaryData hr hG L
  obtain ⟨t, ht₀, ht⟩ := TransportRule.exists_hasCloseTransports_mean hr hG (by omega : 0 < L)
  have hCs := zero_le_one.trans hs.one_le
  obtain ⟨s, hs₀, hsmall⟩ := K.exists_forall_isPreparatoryFieldSmall hr.pos hCs
    (hcube K Kd eMc Q) hcA ht₀ hcr (one_pos.trans_le hAr)
  have hB₃ := K.B₃_pos
  have hρ := regAvgSmallConst_pos G hr.pos K.L_pos
  refine ⟨min (s / (2 * K.B₃)) (cb / 2), by positivity, Q.preparatoryConstant L Cs K.B₃ Ab,
    LocalisedBackgroundConstants.one_le_preparatoryConstant hCs hB₃.le hAb,
    min s (min cb (2 * regAvgSmallConst G r L)), by positivity, ?_⟩
  intro aStar haStar a hp₀
  obtain ⟨γΦ, hγΦ, hcasc⟩ := a.exists_isCascadeRegime hp₀ (by omega : 4 ≤ L)
  refine ⟨γΦ, hγΦ, ?_⟩
  intro S ĝ hS hĝ hL' 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκβ hP hdepth hδ' hsm m hm W A' hφ hχ' hA
  subst hP
  have hLS := h𝔫.L_eq
  have hreg := hcasc hS hLS hĝ n ℓ.ord_le P.toOperationParams hdepth hX.isActive
  have hst := hsm.isPreparatoryStageSmall hLS hCs hB₃.le hAb hreg ℓ.ord_le (Nat.le_add_right _ m) hm
  -- the bounds of `α`, `ν` and `δ'_j`
  have hδbar := (hreg.cascadeThreshold_le _ hm.le).trans hsm.cascadeBackgroundThreshold_le
  simp only [le_min_iff] at haStar hδbar
  obtain ⟨hδs, hδb, hδρ⟩ := hδbar
  have hδ₀ := P.δ'_pos (P.oldOrder n + m)
  have hν₀ : 0 ≤ Ab * P.δ' (P.oldOrder n + m) := by positivity
  have hδν : P.δ' (P.oldOrder n + m) ≤ Ab * P.δ' (P.oldOrder n + m) :=
    le_mul_of_one_le_left hδ₀.le hAb
  have h4ν := hst.four_mul_ν_le
  have hα₀ : 0 ≤ K.B₃ * (2 * P.aStar) := by have := P.aStar_pos; positivity
  have hαs : K.B₃ * (2 * P.aStar) ≤ s := by
    have := (le_div_iff₀ (by positivity)).1 haStar.1
    linarith
  have hfield := hsmall hα₀ hαs hν₀ (by linarith)
  have hκ : 𝔫.κs = S.κs := hnum.κs_eq
  have hsetting : K.IsStageSettingAt hr hG eMc cb 𝔫 P (P.oldOrder n + m) :=
    { minimiserSetting := h𝔫
      usesMeanTransports := h𝔱
      κs_pos := hκ ▸ S.κs_pos
      κs_le := hκ ▸ by linarith [P.β_le]
      two_mul_aStar_le := by linarith [haStar.2]
      δ'_le := by linarith }
  have hU := hback hX hL' hm W hsetting hφ hχ'
  have hdata' := (hdata h𝔫 h𝔱 hs hα₀ hfield.cubeComparison.le_cs hν₀
    hfield.cubeComparison.le_regAvgSmallConst hfield.add_le hU).mono
      (hfield.mul_add_le.trans h𝔫.a₁v_eq.ge)
  have ht' : 𝔫.𝔱.HasCloseTransports t := by
    obtain rfl := h𝔫.r_eq
    exact h𝔱.transport_eq ▸ ht S.toScales hLS
  exact hU.earlierTestsPass h𝔫 h𝔱 hnum h h' hs ht' hδ₂ hκβ hfield hreg hst hδρ hdata'
    (hS.coupling_pos (hm.le.trans ℓ.ord_le)).le hφ hA

/-- **The tests of a stage imply the earlier ones** (Core, `prop:preparatory-tests`): for a compact
connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds have a rate
`δ > 0` such that for every large block size `M_c = L^{eMc}` there are a bound `a₀ > 0` of `a_⋆`
(the Core's `a_∘`) and a constant `A ≥ 1`, and for every `a_⋆ ≤ a₀` a number `c > 0`, with which the
proposition holds (`IsPreparatoryConstants`).

The proof compares `U^{(m)}_{n,X}` and the minimisers of the cubes with `U^{(m+1)}_{n,X}` by
`lem:two-minimisers`, `lem:cube-comparison` and `lem:two-averages`; the data differ by the field of
the stage, which the test `χ'_j` bounds.  The numbers `a₀`, `A` and `c` depend on `G`, `r_G`, `L`
and the numbers `K` and `M_c` only. -/
theorem MinimiserConstants.eventually_exists_isPreparatoryConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ > (0 : ℝ), ∀ᶠ eMc in atTop, ∃ a₀ > (0 : ℝ), ∃ A ≥ (1 : ℝ),
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
        K.IsPreparatoryConstants hr hG eMc aStar A δ c := by
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_twoMinimisersComparison hr hG]
    with K hK ⟨Kd, δ₂, h⟩
  obtain ⟨δ', hδ', cA, hcA, h'⟩ := hK.exists_forall_twoAveragesComparison
  have hδ₂ : 0 < δ₂ := by
    obtain ⟨_, Q, rfl, -⟩ := h.exists
    exact Q.δ₂_pos
  have hδ : 0 < min δ₂ δ' := lt_min hδ₂ hδ'
  -- `32 log L ≤ 27 δ₂ M_c` for a large block size
  have hlog : ∀ᶠ eMc : ℕ in atTop, 32 * Real.log L ≤ 27 * min δ₂ δ' * (L : ℝ) ^ eMc :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < L))).const_mul_atTop
      (by positivity)).eventually_ge_atTop _
  refine ⟨min δ₂ δ' / 2, half_pos hδ, ?_⟩
  filter_upwards [h, h' Kd, hlog] with eMc ⟨Q₀, hQδ, _, hQ₀, htwo⟩ h' hlog
  obtain ⟨Q, hQ, -, htwo', havg⟩ := h' Q₀ hQ₀
  rw [hQδ] at hQ
  rw [← hQ] at hlog ⊢
  obtain ⟨a₀, ha₀, A, hA, c, hc, H⟩ :=
    (htwo' htwo).exists_isPreparatoryConstants hL hcA havg hlog
  exact ⟨a₀, ha₀, A, hA, fun aStar _ haStar ↦ ⟨c, hc, H aStar haStar⟩⟩

end CoreLean.WilsonLoop
