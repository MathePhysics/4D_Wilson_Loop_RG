module

public import CoreLean.WilsonLoop.Core.HessianDifferenceMixedJet
public import CoreLean.WilsonLoop.Core.LandauOperatorsContDiff
public import CoreLean.WilsonLoop.Core.LevelLandauBackground
public import CoreLean.WilsonLoop.Core.TopFormTerms

/-!
# The Landau operators of a level at the background, as families of two fields

In the vertex of the current term the background `x` and the field `y` of the current vary
independently (Supplement `S-prop:current-terms`(d)).  The operators of the Landau gauge of a level
depend on `x` only: along `U(x)` they are real analytic at `x = 0`, and the propagator `Δ_𝖺⁻¹`, the
gauge parameter `λ`, `D λ` and the averages `Q` have one-loop mixed jets with bounds uniform in the
levels, since their first orders have (`exists_eventually_isOneLoopLandauData`,
`IsOneLoopJet.isOneLoopMixedJet_fst`).

## Main definitions

* `ZeroCouplingSetting.unitLandauOperator`: `Δ_𝖺(U(x))` in the units of the level.
* `ZeroCouplingSetting.unitGaugeParameter`: `λ(U(x))` in the units of the level.
* `ZeroCouplingSetting.IsLevelLandauMixedJets`: the mixed jets of these operators.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isLevelLandauMixedJets`.

## References

* Supplement `S-prop:current-terms`(d); Core `def:operators`, `def:landau-operators`(i), (ii).
-/

@[expose] public section

open Filter ContinuousLinearMap Representation
open scoped Topology InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m j : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

section Families

variable (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
  LieSpace G.lieInput_of_compactSpace)

/-- **`Δ_𝖺 = 𝐇 + D R Dᵀ + QᵀQ` at `U(B)`** in the units of the level `j` (Core
`def:operators`(iv)). -/
def unitLandauOperator :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  landauOperatorL (adjoint (P.unitCurvatureFamily n m j B) ∘L P.unitCurvatureFamily n m j B +
    P.unitDefectFamily n m j B) (P.unitGradientFamily n m j B) (P.levelAverageFamily n m j B)
      (P.unitGaugeAverageFamily n m j B) 1 1

/-- **`λ = G' R Dᵀ` at `U(B)`** in the units of the level `j` (Core
`def:landau-operators`(i)). -/
def unitGaugeParameter :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) :=
  landauGaugeParameterL (P.unitGradientFamily n m j B) (P.unitGaugeAverageFamily n m j B) 1

end Families

/-! ### The families are analytic -/

variable {n j}

theorem analyticAt_unitGradientFamily : AnalyticAt ℝ (P.unitGradientFamily n m j) 0 :=
  (analyticAt_configFamily (A := fun U ↦ P.chainLevelGaugeAction n m U 0)
    fun v ↦ analyticAt_chainLevelGaugeAction_apply (P.analyticAt_chainLandauConfig n m)
      (P.chainLandauConfig_zero n m) (Nat.zero_le _) v).fun_const_smul (c := (L : ℝ) ^ j)

theorem analyticAt_unitGaugeAverageFamily (hj : j ≤ n + 1) :
    AnalyticAt ℝ (P.unitGaugeAverageFamily n m j) 0 :=
  (analyticAt_configFamily (A := fun U ↦ seqComp (P.chainLevelGaugeAverage n m U) j)
    fun v ↦ analyticAt_seqComp_chainLevelGaugeAverage_apply (P.analyticAt_chainLandauConfig n m)
      (P.chainLandauConfig_zero n m) hj v).fun_const_smul (c := √(SequenceOperators.aseq 1 L j))

theorem analyticAt_levelAverageFamily (hj : j ≤ n + 1) :
    AnalyticAt ℝ (P.levelAverageFamily n m j) 0 :=
  analyticAt_configFamily fun v ↦ analyticAt_seqComp_chainLevelStep_apply
    (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m) hj v

theorem analyticAt_adjoint_unitCurvatureFamily_comp_self_add :
    AnalyticAt ℝ (fun B ↦ adjoint (P.unitCurvatureFamily n m j B) ∘L
      P.unitCurvatureFamily n m j B + P.unitDefectFamily n m j B) 0 := by
  simp only [adjoint_unitCurvatureFamily_comp_self_add]
  exact (analyticAt_configFamily (A := fun U ↦ levelHessian h𝔤 (P.towerConfig n m U))
    fun v ↦ analyticAt_levelHessian_apply _ (P.analyticAt_towerConfig_apply
      (P.analyticAt_chainLandauConfig n m)) v).fun_const_smul (c := ((L : ℝ) ^ j) ^ 2)

/-! ### The mixed jets -/

variable (n j) in
/-- **The mixed jets of the operators of the Landau gauge of the level `j`** (Supplement
`S-prop:current-terms`(d)), with the constant `M`, and the lower bound `γ` of `Q Δ_𝖺⁻¹ Qᵀ` at
`B = 0`. -/
structure IsLevelLandauMixedJets (hj : j ≤ n + 1) (γ M : ℝ) : Prop where
  pos : 0 < γ
  isUnit : ∀ᶠ m in atTop, ∀ᶠ B in 𝓝 0, IsUnit (P.unitLandauOperator n m j B)
  propagator : P.IsBondBondMixedJet n
    (fun m p ↦ Ring.inverse (P.unitLandauOperator n m j p.1)) 0 0 M
  gaugeParameter : P.IsBondSiteMixedJet n (fun m p ↦ P.unitGaugeParameter n m j p.1) 0 0 M
  gradient_comp_gaugeParameter : P.IsBondBondMixedJet n
    (fun m p ↦ P.unitGradientFamily n m j p.1 ∘L P.unitGaugeParameter n m j p.1) 0 0 M
  average : IsOneLoopMixedJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.levelBondRep n m (.id _) j) (fun m _ p ↦ P.levelAverageFamily n m j p.1) 0 0 M
  averageCovariance_ge : ∀ᶠ m in atTop, ∀ f, γ * ‖f‖ ^ 2 ≤
    ⟪f, averageCovarianceL (P.unitLandauOperator n m j 0) (P.levelAverageFamily n m j 0) f⟫_ℝ

/-- **The operators of the Landau gauge of the levels at the background have one-loop mixed jets**
(Supplement `S-prop:current-terms`(d)), with constants which depend on `L` and `G` only. -/
theorem exists_eventually_isLevelLandauMixedJets [ConnectedSpace G.carrier] :
    ∃ γ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsLevelLandauMixedJets n j (hj.trans n.le_succ) γ M := by
  obtain ⟨γ, M, h⟩ := exists_eventually_isOneLoopLandauData (G := G) (L := L)
  set M₁ := landauPropagatorConst γ M
  set M₂ := gaugePropagatorConst M + 6 * gaugePropagatorConst M * gaugeReductionJetConst γ M
  refine ⟨γ, max M (max M₁ M₂), ?_⟩
  filter_upwards [h] with P h n j hj
  have h := h n j hj
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hj' : j ≤ n + 1 := hj.trans n.le_succ
  have hD (m) := (P.analyticAt_unitGradientFamily (n := n) (j := j) m).contDiffAt (n := 2)
  have hP (m) := (P.analyticAt_unitGaugeAverageFamily m hj').contDiffAt (n := 2)
  have hQ (m) := (P.analyticAt_levelAverageFamily m hj').contDiffAt (n := 2)
  have hH (m) :=
    (P.analyticAt_adjoint_unitCurvatureFamily_comp_self_add (n := n) (j := j) m).contDiffAt (n := 2)
  have hu' := h.gauge.averageInverseSq_ge.mono fun m hm ↦
    ContinuousLinearMap.isUnit_of_forall_mul_sq_le_re_inner (𝕜 := ℝ) h.gauge.pos (hm 0)
  have hΔ : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (P.unitLandauOperator n m j) 0 := by
    filter_upwards [h.gauge.isUnit, hu'] with m hu hu'
    exact contDiffAt_landauOperatorL (hD m) (hP m) (hu 0) hu' (hH m) (hQ m) 1
  have hΔu : ∀ᶠ m in atTop, IsUnit (P.unitLandauOperator n m j 0) := h.isUnit.mono fun m hm ↦ hm 0
  have hlam : ∀ᶠ m in atTop, ContDiffAt ℝ 2 (P.unitGaugeParameter n m j) 0 := by
    filter_upwards [h.gauge.isUnit, hu'] with m hu hu'
    exact contDiffAt_landauGaugeParameterL (hD m) (hP m) (hu 0) hu'
  have h₁ : M₁ ≤ max M (max M₁ M₂) := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : M₂ ≤ max M (max M₁ M₂) := (le_max_right _ _).trans (le_max_right _ _)
  exact
    { pos := h.gauge.pos
      isUnit := by
        filter_upwards [hΔ, hΔu] with m hm hu
          using hm.continuousAt.eventually_mem (Units.isOpen.mem_nhds hu)
      propagator := ((h.propagator_jet hK).isOneLoopMixedJet_fst
        (by filter_upwards [hΔ, hΔu] with m hm hu _ using hm.clm_ringInverse hu)).mono h₁
      gaugeParameter := ((h.gauge.gaugeParameter_jet hK).isOneLoopMixedJet_fst
        (hlam.mono fun m hm _ ↦ hm)).mono h₂
      gradient_comp_gaugeParameter := ((h.gauge.gradient_comp_gaugeParameter_jet
        hK).isOneLoopMixedJet_fst (hlam.mono fun m hm _ ↦ (hD m).clm_comp hm)).mono h₂
      average := (h.average.isOneLoopMixedJet_fst (.of_forall fun m _ ↦ hQ m)).mono
        (le_max_left _ _)
      averageCovariance_ge := h.averageCovariance_ge.mono fun m hm ↦ hm 0 }

end CoreLean.WilsonLoop.ZeroCouplingSetting
