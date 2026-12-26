module

public import CoreLean.WilsonLoop.Core.LevelCurvatureJet
public import CoreLean.WilsonLoop.Core.LevelGaugeAverageJet
public import CoreLean.WilsonLoop.Core.LevelUnitOperators
public import CoreLean.WilsonLoop.Core.OneLoopLandauUniform

/-!
# The operators of the Landau gauge of a level along the background, to the first order

Along the background `U(B)` of the top lattice the operators of the level `j` are made of the
curvature, the covariant derivative and the averages at `U(B)`, in the units of the level
(Supplement `S-prop:current-terms`(d)).  Their first orders in `B` have uniform bounds
(`isOneLoopJet_covariantCurvature_sub`, `isOneLoopJet_curvatureDefect`,
`isOneLoopJet_covariantDerivative_sub`, `exists_eventually_isOneLoopJet_levelAverageFamily`,
`exists_eventually_isOneLoopJet_seqComp_chainLevelGaugeAverage`), and at `B = 0` they are those of
`Core/LevelUnitOperators`.  So `isOneLoopLandauData_of_isUniformLandau` applies: with one constant
for all levels, the propagators, the projection `R` and the minimiser of the level have uniform
one-loop bounds to the first order in `B`.

The operator of the propagators here is `Δ_𝖺 = 𝐇(U) + D R Dᵀ + Qᵀ Q` with the whole Hessian `𝐇(U)`.
Its square root is only approximate, `𝐇(U) = ½ C_Uᵀ C_U + N(U)`, `N` the defect
`curvatureDefect`.

## Main definitions

* `ZeroCouplingSetting.unitCurvatureFamily`, `unitDefectFamily`, `unitGradientFamily`,
  `unitGaugeAverageFamily`: the operators along `B ↦ U(B)`, in the units of the level.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isOneLoopLandauData`.

## References

* Supplement `S-prop:current-terms`(d); Core `def:operators`, `eq:hessian-form`.
-/

@[expose] public section

open Filter ContinuousLinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m j : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The covariant curvature at `U(B)` in the units of the level `j`**, times `1/√2`. -/
def unitCurvatureFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 h𝔤 ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j * (√2)⁻¹) • configFamily (P.chainLandauConfig n m)
    (fun U ↦ covariantCurvature h𝔤 (P.towerConfig n m U)) B

/-- **The defect of the Hessian at `U(B)` in the units of the level `j`**: what the square of the
curvature lacks. -/
def unitDefectFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j) ^ 2 • configFamily (P.chainLandauConfig n m)
    (fun U ↦ curvatureDefect h𝔤 (P.towerConfig n m U)) B

/-- **The covariant derivative at `U(B)` in the units of the level `j`.** -/
def unitGradientFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) :=
  (L : ℝ) ^ j • configFamily (P.chainLandauConfig n m)
    (fun U ↦ P.chainLevelGaugeAction n m U 0) B

/-- **The averages `P_j` of the gauge parameters at `U(B)`**, times `√𝖺_j`. -/
def unitGaugeAverageFamily
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ] LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) :=
  √(aseq 1 L j) • configFamily (P.chainLandauConfig n m)
    (fun U ↦ seqComp (P.chainLevelGaugeAverage n m U) j) B

/-- **The square of the curvature and the defect make up the Hessian** `𝐇(U(B))`. -/
theorem adjoint_unitCurvatureFamily_comp_self_add
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    adjoint (P.unitCurvatureFamily n m j B) ∘L P.unitCurvatureFamily n m j B +
        P.unitDefectFamily n m j B =
      ((L : ℝ) ^ j) ^ 2 • configFamily (P.chainLandauConfig n m)
        (fun U ↦ levelHessian h𝔤 (P.towerConfig n m U)) B := by
  set U := P.towerConfig n m (P.chainLandauConfig n m B)
  set C := LinearMap.toContinuousLinearMap (covariantCurvature h𝔤 U)
  have hr : ((L : ℝ) ^ j * (√2)⁻¹) ^ 2 = ((L : ℝ) ^ j) ^ 2 * (1 / 2) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two, one_div]
  have h1 : adjoint (P.unitCurvatureFamily n m j B) ∘L P.unitCurvatureFamily n m j B =
      ((L : ℝ) ^ j) ^ 2 • (1 / 2 : ℝ) • (adjoint C ∘L C) :=
    (adjoint_ofReal_smul_comp_ofReal_smul (𝕜 := ℝ) _ C).trans
      ((congrArg (· • (adjoint C ∘L C)) hr).trans (mul_smul _ _ _))
  rw [h1, unitDefectFamily, ← smul_add]
  refine congrArg _ (ContinuousLinearMap.coe_injective ?_)
  have h2 : (configFamily (P.chainLandauConfig n m)
      (fun U ↦ curvatureDefect h𝔤 (P.towerConfig n m U)) B : Module.End ℝ _) =
        levelHessian h𝔤 U - (1 / 2 : ℝ) •
          ((covariantCurvature h𝔤 U).adjoint ∘ₗ covariantCurvature h𝔤 U) := rfl
  rw [ContinuousLinearMap.toLinearMap_add, h2, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_comp, ← ContinuousLinearMap.adjoint_toLinearMap]
  exact add_sub_cancel _ _

/-! ### At the background `0` -/

section Zero

variable {n m} (h1 : P.chainLandauConfig n m 0 = 1)
include h1

omit h1 in
theorem unitCurvatureFamily_zero : P.unitCurvatureFamily n m j 0 = P.unitCurvatureOne n m j := by
  rw [unitCurvatureFamily, unitCurvatureOne, configFamily,
    P.towerConfig_chainLandauConfig_zero n m, covariantCurvature_one]

omit h1 in
theorem unitDefectFamily_zero : P.unitDefectFamily n m j 0 = 0 := by
  rw [unitDefectFamily, configFamily, P.towerConfig_chainLandauConfig_zero n m,
    curvatureDefect_one, map_zero, smul_zero]

theorem unitGradientFamily_zero : P.unitGradientFamily n m j 0 = P.unitGradientOne n m j := by
  rw [unitGradientFamily, unitGradientOne, configFamily, h1]

theorem unitGaugeAverageFamily_zero :
    P.unitGaugeAverageFamily n m j 0 = P.unitGaugeAverageOne n m j := by
  rw [unitGaugeAverageFamily, unitGaugeAverageOne, configFamily, h1]

theorem levelAverageFamily_apply_zero :
    P.levelAverageFamily n m j 0 = P.unitAverageOne n m j := by
  rw [levelAverageFamily, unitAverageOne, configFamily, h1]

end Zero

/-! ### The first orders -/

variable {n m j}

include P in
private theorem pow_le_pow_succ (hj : j ≤ n) : (L : ℝ) ^ j ≤ (L : ℝ) ^ (n + 1) :=
  pow_le_pow_right₀ (by exact_mod_cast P.odd_L.pos) (hj.trans n.le_succ)

omit [NeZero N] in
private theorem covariantDerivativeJetConst_nonneg : 0 ≤ covariantDerivativeJetConst G := by
  unfold covariantDerivativeJetConst stencilJetConst
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- **The covariant curvature of a level to the first order.** -/
theorem exists_eventually_isOneLoopJet_unitCurvatureFamily_sub [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n →
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ translationL2 ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
          ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)))
        (fun m _ B ↦ P.unitCurvatureFamily n m j B - P.unitCurvatureFamily n m j 0) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLogField (G := G) (L := L)
  have hc := covariantDerivativeJetConst_nonneg (G := G)
  refine ⟨288 * (covariantDerivativeJetConst G * M), by positivity, ?_⟩
  filter_upwards [hM, eventually_towerConfig_chainLandauConfig_eq_expField,
    eventually_analyticAt_chainLandauConfig, eventually_analyticAt_chainLogField,
    eventually_chainLogField_zero] with P hP hid han hA h0 n j hj
  have h := P.isOneLoopJet_covariantCurvature_sub (r := fun _ ↦ (L : ℝ) ^ (n + 1)) (hP n) (h0 n)
    (.of_forall fun m ↦ ⟨_, (hA n m).differentiableAt.hasFDerivAt, rfl⟩)
  have hL : 0 < (L : ℝ) ^ (n + 1) := P.L_pow_pos _
  have hs : |(L : ℝ) ^ j * (√2)⁻¹ * ((L : ℝ) ^ (n + 1))⁻¹| ≤ 1 := by
    have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
    have h3 := pow_le_pow_succ P hj
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hL]
    nlinarith [P.L_pow_pos j]
  refine ((h.const_smul ((L : ℝ) ^ j * (√2)⁻¹ * ((L : ℝ) ^ (n + 1))⁻¹)).congr_of_eventuallyEq
    ?_).mono (mul_le_of_le_one_left (by positivity) hs)
  filter_upwards [hid n] with m hm _
  filter_upwards [hm] with B hB
  rw [smul_smul, inv_mul_cancel_right₀ hL.ne', bareMapFamily_zero, bareMapFamily, ← hB, smul_sub,
    P.unitCurvatureFamily_zero, unitCurvatureOne, ← covariantCurvature_one]
  rfl

/-- **The defect of the Hessian of a level to the first order.** -/
theorem exists_eventually_isOneLoopJet_unitDefectFamily [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n →
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ B ↦ P.unitDefectFamily n m j B) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_curvature_fderiv_chainLogField (G := G) (L := L)
  refine ⟨max 0 (curvatureDefectJetConst G * M), le_max_left _ _, ?_⟩
  filter_upwards [hM, eventually_towerConfig_chainLandauConfig_eq_expField,
    eventually_analyticAt_chainLandauConfig, eventually_analyticAt_chainLogField,
    eventually_chainLogField_zero] with P hP hid han hA h0 n j hj
  have h := P.isOneLoopJet_curvatureDefect (r := fun _ ↦ (L : ℝ) ^ (2 * (n + 1))) (hP n) (h0 n)
    (.of_forall fun m ↦ ⟨_, (hA n m).differentiableAt.hasFDerivAt, fun B p ↦ by
      rw [_root_.smul_apply, Pi.smul_apply, ContinuousLinearMap.comp_apply, bondCurvatureL_apply]⟩)
  have hL : 0 < (L : ℝ) ^ (2 * (n + 1)) := P.L_pow_pos _
  have hs : |((L : ℝ) ^ j) ^ 2 * ((L : ℝ) ^ (2 * (n + 1)))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hL, pow_mul']
    exact pow_le_pow_left₀ (P.L_pow_pos j).le (pow_le_pow_succ P hj) 2
  refine ((h.const_smul (((L : ℝ) ^ j) ^ 2 * ((L : ℝ) ^ (2 * (n + 1)))⁻¹)).congr_of_eventuallyEq
    ?_).mono
      ((mul_le_of_le_one_left h.nonneg hs).trans (le_max_right _ _))
  filter_upwards [hid n] with m hm _
  filter_upwards [hm] with B hB
  rw [smul_smul, inv_mul_cancel_right₀ hL.ne', bareFamily, bareMapFamily, ← hB]
  rfl

/-- **The covariant derivative of a level to the first order.** -/
theorem exists_eventually_isOneLoopJet_unitGradientFamily_sub [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n →
      IsOneLoopJet atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ B ↦ P.unitGradientFamily n m j B - P.unitGradientFamily n m j 0) 0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isBoundedFieldMap_fderiv_chainLogField (G := G) (L := L)
  have hc := covariantDerivativeJetConst_nonneg (G := G)
  refine ⟨covariantDerivativeJetConst G * M, by positivity, ?_⟩
  filter_upwards [hM, eventually_towerConfig_chainLandauConfig_eq_expField,
    eventually_analyticAt_chainLandauConfig, eventually_analyticAt_chainLogField,
    eventually_chainLogField_zero] with P hP hid han hA h0 n j hj
  have h := P.isOneLoopJet_covariantDerivative_sub (r := fun _ ↦ (L : ℝ) ^ (n + 1)) (hP n) (h0 n)
    (.of_forall fun m ↦ ⟨_, (hA n m).differentiableAt.hasFDerivAt, rfl⟩)
  have hL : 0 < (L : ℝ) ^ (n + 1) := P.L_pow_pos _
  have hs : |(L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hL]
    exact pow_le_pow_succ P hj
  refine ((h.const_smul ((L : ℝ) ^ j * ((L : ℝ) ^ (n + 1))⁻¹)).congr_of_eventuallyEq
    ?_).mono (mul_le_of_le_one_left (by positivity) hs)
  filter_upwards [hid n] with m hm _
  filter_upwards [hm] with B hB
  rw [smul_smul, inv_mul_cancel_right₀ hL.ne', bareCovariantDerivativeFamily, bareMapFamily_zero,
    bareMapFamily, ← hB, smul_sub, P.unitGradientFamily_zero _ (han n m).1, unitGradientOne,
    unitGradientFamily, configFamily, chainLevelGaugeAction_zero, chainLevelGaugeAction_zero,
    towerConfig_one]

/-- **The averages of the gauge parameters of a level to the first order.** -/
theorem exists_eventually_isOneLoopJet_unitGaugeAverageFamily [ConnectedSpace G.carrier] :
    ∃ M ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n + 1),
      IsOneLoopJet atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelSiteRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j) (fun m _ B ↦ P.unitGaugeAverageFamily n m j B)
        0 0 M := by
  obtain ⟨M, hM0, hM⟩ :=
    exists_eventually_isOneLoopJet_seqComp_chainLevelGaugeAverage (G := G) (L := L)
  refine ⟨M, hM0, hM.mono fun P hP n j hj ↦ ((hP n j hj).const_smul √(aseq 1 L j)).mono ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left hM0 (sqrt_aseq_le_one P.odd_L.pos j)

/-! ### The data of the levels -/

/-- **The data of the Landau gauge of the levels along the background** (Supplement
`S-prop:current-terms`(d)): there are constants `γ > 0` and `M`, which depend on `L` and `G` only,
with which the operators of every level `j ≤ n` at `U(B)`, in the units of the level, are one-loop
data of the Landau gauge.  So the first orders in `B` of the propagators `G'`, `Δ_𝖺⁻¹`, of `R`, of
`(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` and of the minimiser are bounded uniformly in the levels. -/
theorem exists_eventually_isOneLoopLandauData [ConnectedSpace G.carrier] :
    ∃ γ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopLandauData atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerChart n m j (hj.trans n.le_succ))
        (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j (hj.trans n.le_succ)) 𝔤ᵣ
        (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelSiteRep n m (.id _) j)
        (fun m ↦ translationL2 ℝ (LieSpace h𝔤) (Site ((P.chainScales n m).cellNum (n + 1)))
          ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)))
        (fun m ↦ P.levelBondRep n m (.id _) j) (fun m _ ↦ P.unitCurvatureFamily n m j)
        (fun m _ ↦ P.unitDefectFamily n m j) (fun m _ ↦ P.unitGradientFamily n m j)
        (fun m _ ↦ P.levelAverageFamily n m j) (fun m _ ↦ P.unitGaugeAverageFamily n m j) γ M := by
  obtain ⟨c, hc, hU⟩ := exists_eventually_isUniformLandau (G := G) (L := L)
  obtain ⟨γ, hγ, hge⟩ := exists_eventually_unitOne_ge (G := G) (L := L)
  obtain ⟨M₁, hM₁, h₁⟩ := exists_eventually_isOneLoopJet_unitCurvatureFamily_sub (G := G) (L := L)
  obtain ⟨M₂, hM₂, h₂⟩ := exists_eventually_isOneLoopJet_unitDefectFamily (G := G) (L := L)
  obtain ⟨M₃, hM₃, h₃⟩ := exists_eventually_isOneLoopJet_unitGradientFamily_sub (G := G) (L := L)
  obtain ⟨M₄, hM₄, h₄⟩ := exists_eventually_isOneLoopJet_levelAverageFamily (G := G) (L := L)
  obtain ⟨M₅, hM₅, h₅⟩ := exists_eventually_isOneLoopJet_unitGaugeAverageFamily (G := G) (L := L)
  refine ⟨γ, max (M₁ + M₂ + M₃ + M₄ + M₅) (landauFactorConst c 16), ?_⟩
  filter_upwards [hU, hge, h₁, h₂, h₃, h₄, h₅, eventually_analyticAt_chainLandauConfig]
    with P hU hge h₁ h₂ h₃ h₄ h₅ han n j hj
  have hj' := hj.trans n.le_succ
  have h0 (m) := (han n m).1
  have hL : 16 * ((L : ℝ) ^ (n + 1 - j))⁻¹ ≤ 16 := mul_le_of_le_one_right (by norm_num)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast P.odd_L.pos)))
  exact isOneLoopLandauData_of_isUniformLandau
    (fun m ↦ isComplexification_siteTranslationRep _ _)
    (fun m ↦ P.isComplexification_levelBondRep n m _ 0)
    (fun m ↦ RealForm.isComplexification_translationL2 _ _ _)
    (φ₀ := boxPosition (L ^ (n + 1)))
    (φ₁ := fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
    (φ₃ := fun b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ b.2)
    (fun _ ↦ norm_boxPosition_le_two _) (fun _ ↦ norm_boxPosition_le_two _)
    (fun _ ↦ norm_boxPosition_le_two _) (fun p ↦ (hU n j hj' p).mono hL)
    P.hasPeriodicSymbol_unitCurvatureOne P.hasPeriodicSymbol_unitGradientOne
    (P.hasPeriodicSymbol_unitAverageOne hj') (P.hasPeriodicSymbol_unitGaugeAverageOne hj')
    (fun m _ ↦ P.unitCurvatureFamily_zero j) (fun m _ ↦ P.unitDefectFamily_zero j)
    (fun m _ ↦ P.unitGradientFamily_zero j (h0 m))
    (fun m _ ↦ P.levelAverageFamily_apply_zero j (h0 m))
    (fun m _ ↦ P.unitGaugeAverageFamily_zero j (h0 m)) hγ
    (fun m ↦ P.isUnit_constraintLaplacianL_unitOne n m j) (fun m ↦ (hge n m j hj').1)
    (fun m ↦ P.isUnit_landauOperatorL_unitOne m hj') (fun m ↦ (hge n m j hj').2)
    ((h₁ n j hj).mono (by linarith)) ((h₂ n j hj).mono (by linarith))
    ((h₃ n j hj).mono (by linarith)) ((h₄ n j hj').mono (by linarith))
    ((h₅ n j hj').mono (by linarith))

end CoreLean.WilsonLoop.ZeroCouplingSetting
