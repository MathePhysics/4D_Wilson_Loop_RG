module

public import CoreLean.WilsonLoop.Core.LevelUniformLandau
public import CoreLean.WilsonLoop.Core.PeriodicSymbol
public import CoreLean.WilsonLoop.Core.UniformLandauProducts

/-!
# The data of the Landau gauge of a level at `U = 1`, in the units of the level

On the tori of the chain the curvature, the covariant derivative and the averages of the level `j`
at `U = 1`, in the units of the level (the lengths are divided by `L^j`), have the symbols
`unitCurvature`, `unitGradient`, `unitAverage`, `unitGaugeAverage` on the periodic parts of the
fields, and the operators `P G'² Pᵀ`, `Q Δ_𝖺⁻¹ Qᵀ` made of them are bounded from below uniformly in
the level and the torus (Supplement `S-sec:symbols`, `S-lem:coercive-step`).

## Main definitions

* `ZeroCouplingSetting.unitCurvatureOne`, `unitGradientOne`, `unitAverageOne`,
  `unitGaugeAverageOne`: the operators on the tori.

## Main statements

* `ZeroCouplingSetting.hasPeriodicSymbol_unitCurvatureOne`, … : their symbols.
* `ZeroCouplingSetting.isUnit_constraintLaplacianL_unitOne`,
  `ZeroCouplingSetting.isUnit_landauOperatorL_unitOne`,
  `ZeroCouplingSetting.exists_eventually_unitOne_ge`: the inverses and the lower bounds.

## References

* Supplement `S-sec:symbols`, `S-lem:coercive-step`, `S-prop:current-terms`(d); Core
  `def:operators`.
-/

@[expose] public section

open Filter ContinuousLinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction InnerProductSpace LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m j : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The curvature of the fine lattice in the units of the level `j`**, times `1/√2`, so that its
square is the Hessian. -/
def unitCurvatureOne : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 ((Fin 4 × Fin 4) × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j * (√2)⁻¹) • LinearMap.toContinuousLinearMap (curvatureL2 h𝔤)

/-- **The gradient of the fine lattice in the units of the level `j`.** -/
def unitGradientOne : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ j) • LinearMap.toContinuousLinearMap (P.chainLevelGaugeAction n m 1 0)

/-- **The averages `Q_j(1)`.** -/
def unitAverageOne : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m j)) :=
  LinearMap.toContinuousLinearMap (seqComp (P.chainLevelStep n m 1) j)

/-- **The averages `P_j(1)` of the gauge parameters**, times `√𝖺_j`. -/
def unitGaugeAverageOne : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 (Site (P.levelSize n m j)) :=
  √(aseq 1 L j) • LinearMap.toContinuousLinearMap (seqComp (P.chainLevelGaugeAverage n m 1) j)

/-! ### The symbols -/

section Symbols

variable {n j}

/-- The curvature in the units of a level has the symbol `unitCurvature`. -/
theorem hasPeriodicSymbol_unitCurvatureOne :
    HasPeriodicSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerPlaquetteChart n m 0 (Nat.zero_le _)) 𝔤ᵣ (fun a ↦ boxPosition _ a.2)
      (fun b ↦ boxPosition _ b.2) (fun m ↦ P.unitCurvatureOne n m j) (P.unitCurvature n j) :=
  have h := HasPeriodicSymbol.of_hasFibreSymbol (e₀ := 𝔤ᵣ)
    (φ := fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
    (φ' := fun b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ b.2)
    (C := fun m ↦ LinearMap.toContinuousLinearMap (curvatureL2 h𝔤 (n := P.levelSize n m 0)))
    (fun m ↦ (isIntertwiningMap_curvatureL2 h𝔤
      (P.towerTranslationHom n m 0)).extendHom_translationL2 _ _)
    (P.hasFibreSymbol_curvatureL2 n)
    (fun _ hℓ p ↦ P.curvatureSymbol_add_of_mem_cubicLattice n p hℓ)
    (P.continuous_curvatureSymbol n)
  h.smul _

/-- The gradient in the units of a level has the symbol `unitGradient`. -/
theorem hasPeriodicSymbol_unitGradientOne :
    HasPeriodicSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ (boxPosition _)
      (fun b ↦ boxPosition _ b.2) (fun m ↦ P.unitGradientOne n m j) (P.unitGradient n j) :=
  have h := HasPeriodicSymbol.of_hasFibreSymbol (e₀ := 𝔤ᵣ) (φ := boxPosition (L ^ (n + 1)))
    (φ' := fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ b.2)
    (C := fun m ↦ LinearMap.toContinuousLinearMap (P.chainLevelGaugeAction n m 1 0))
    (fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one (Nat.zero_le _))
    (P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _))
    (fun _ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ)
    (P.continuous_levelGaugeSymbol n 0)
  h.smul _

/-- The averages of a level have the symbol `unitAverage`. -/
theorem hasPeriodicSymbol_unitAverageOne (hj : j ≤ n + 1) :
    HasPeriodicSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj) 𝔤ᵣ (fun a ↦ boxPosition _ a.2)
      (fun b ↦ boxPosition _ b.2) (fun m ↦ P.unitAverageOne n m j) (P.unitAverage n j) :=
  .of_hasFibreSymbol
    (fun _ ↦ P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one hj)
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj)
    (P.momentumPeriodic_levelAverageSymbol n j) (P.continuous_levelAverageSymbol n j)

/-- The averages of the gauge parameters of a level have the symbol `unitGaugeAverage`. -/
theorem hasPeriodicSymbol_unitGaugeAverageOne (hj : j ≤ n + 1) :
    HasPeriodicSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj) 𝔤ᵣ (boxPosition _) (boxPosition _)
      (fun m ↦ P.unitGaugeAverageOne n m j) (P.unitGaugeAverage n j) :=
  have h := HasPeriodicSymbol.of_hasFibreSymbol (e₀ := 𝔤ᵣ) (φ := boxPosition (L ^ (n + 1)))
    (φ' := boxPosition (L ^ (n + 1 - j)))
    (C := fun m ↦ LinearMap.toContinuousLinearMap (seqComp (P.chainLevelGaugeAverage n m 1) j))
    (fun _ ↦ (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj).extendHom_translationL2
      _ _)
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj)
    (P.momentumPeriodic_levelGaugeAverageSymbol n j)
    (P.continuous_levelGaugeAverageSymbol n j)
  h.smul _

end Symbols

/-! ### The operators of the Landau gauge -/

/-- **`Δ'_𝖺(1)` in the units of the level.** -/
theorem constraintLaplacianL_unitOne :
    constraintLaplacianL (P.unitGradientOne n m j) (P.unitGaugeAverageOne n m j) 1 =
      ((L : ℝ) ^ j) ^ 2 • LinearMap.toContinuousLinearMap (P.levelDeltaPOne n m j) := by
  have hL : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  refine (constraintLaplacianL_smul_smul (𝕜 := ℝ) (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) _ _
    (r := (L : ℝ) ^ j) ?_).trans (congrArg _ (ContinuousLinearMap.coe_injective ?_))
  · rw [Real.sq_sqrt (aseq_pos one_pos L j).le, pow_mul', mul_div_cancel₀ _ (pow_ne_zero 2 hL)]
  · exact coe_constraintLaplacianL _ _ _

/-- **`Δ_𝖺(1)` in the units of the level.** -/
theorem landauOperatorL_unitOne :
    landauOperatorL (adjoint (P.unitCurvatureOne n m j) ∘L P.unitCurvatureOne n m j)
        (P.unitGradientOne n m j) (P.unitAverageOne n m j) (P.unitGaugeAverageOne n m j) 1 1 =
      ((L : ℝ) ^ j) ^ 2 • LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j) := by
  have hL : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  have h : adjoint (P.unitCurvatureOne n m j) ∘L P.unitCurvatureOne n m j =
      ((L : ℝ) ^ j) ^ 2 •
        LinearMap.toContinuousLinearMap (P.chainGaugeInvariantHessian n m 1) := by
    refine (adjoint_ofReal_smul_comp_ofReal_smul (𝕜 := ℝ) _ _).trans ?_
    have hr : ((L : ℝ) ^ j * (√2)⁻¹) ^ 2 = ((L : ℝ) ^ j) ^ 2 * 2⁻¹ := by
      rw [mul_pow, inv_pow, Real.sq_sqrt zero_le_two]
    refine (congrArg (· • _) hr).trans ((mul_smul _ _ _).trans
      (congrArg _ (ContinuousLinearMap.coe_injective ?_)))
    rw [P.chainGaugeInvariantHessian_one_eq_levelHessian,
      levelHessian_one_eq_smul_adjoint_comp_curvatureL2, one_div,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_comp,
      ← ContinuousLinearMap.adjoint_toLinearMap]
    rfl
  rw [h]
  refine (landauOperatorL_smul_smul (𝕜 := ℝ) (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) _ _ _ _
    (r := (L : ℝ) ^ j) hL (Real.sqrt_pos.2 ha).ne' ?_).trans
      (congrArg _ (ContinuousLinearMap.coe_injective ?_))
  · rw [Real.sq_sqrt ha.le, pow_mul', mul_div_cancel₀ _ (pow_ne_zero 2 hL)]
  · rw [← pow_mul']
    exact coe_landauOperatorL _ _ _ _ _ _

private theorem isUnit_smul_toContinuousLinearMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {t : ℝ} (ht : t ≠ 0) {T : Module.End ℝ V}
    (hT : IsUnit T) : IsUnit (t • LinearMap.toContinuousLinearMap T) :=
  (isUnit_smul_iff (Units.mk0 t ht) _).2 (hT.map (Module.End.toContinuousLinearMap V))

theorem isUnit_constraintLaplacianL_unitOne :
    IsUnit (constraintLaplacianL (P.unitGradientOne n m j) (P.unitGaugeAverageOne n m j) 1) := by
  rw [constraintLaplacianL_unitOne]
  exact isUnit_smul_toContinuousLinearMap (pow_ne_zero 2 (P.L_pow_pos j).ne')
    (P.isUnit_levelDeltaPOne n m j)

variable {n j} in
theorem isUnit_landauOperatorL_unitOne (hj : j ≤ n + 1) :
    IsUnit (landauOperatorL (adjoint (P.unitCurvatureOne n m j) ∘L P.unitCurvatureOne n m j)
      (P.unitGradientOne n m j) (P.unitAverageOne n m j) (P.unitGaugeAverageOne n m j) 1 1) := by
  rw [landauOperatorL_unitOne]
  exact isUnit_smul_toContinuousLinearMap (pow_ne_zero 2 (P.L_pow_pos j).ne')
    (P.isUnit_levelDeltaAOne hj)

private theorem mul_sq_le_inner_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : V →L[ℝ] V} {b r t : ℝ} (ht : 0 ≤ t) (hb : b ≤ t * r)
    (h : ∀ f, r * ‖f‖ ^ 2 ≤ ⟪f, T f⟫_ℝ) (f : V) : b * ‖f‖ ^ 2 ≤ ⟪f, (t • T) f⟫_ℝ := by
  rw [_root_.smul_apply, inner_smul_right]
  calc b * ‖f‖ ^ 2 ≤ t * r * ‖f‖ ^ 2 := by gcongr
    _ = t * (r * ‖f‖ ^ 2) := mul_assoc _ _ _
    _ ≤ _ := by gcongr; exact h f

/-- **The lower bounds on the tori in the units of the levels** (Supplement
`S-lem:coercive-step`): `P G'² Pᵀ ≥ γ` and `Q Δ_𝖺⁻¹ Qᵀ ≥ γ` with a constant which depends on `L` and
`G` only. -/
theorem exists_eventually_unitOne_ge [ConnectedSpace G.carrier] :
    ∃ γ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      (∀ f, γ * ‖f‖ ^ 2 ≤ ⟪f, averageInverseSqL
        (constraintLaplacianL (P.unitGradientOne n m j) (P.unitGaugeAverageOne n m j) 1)
          (P.unitGaugeAverageOne n m j) f⟫_ℝ) ∧
      ∀ f, γ * ‖f‖ ^ 2 ≤ ⟪f, averageCovarianceL
        (landauOperatorL (adjoint (P.unitCurvatureOne n m j) ∘L P.unitCurvatureOne n m j)
          (P.unitGradientOne n m j) (P.unitAverageOne n m j) (P.unitGaugeAverageOne n m j) 1 1)
          (P.unitAverageOne n m j) f⟫_ℝ := by
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eventually_sq_norm_le_inner_averageCovariance_levelDeltaAOne (G := G) (L := L)
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_eventually_sq_norm_le_inner_averageInverseSq_levelDeltaPOne (G := G) (L := L)
  refine ⟨min (1 / 2 * C₃⁻¹) C₂⁻¹, lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [h₂, h₃] with P h₂ h₃ n m j hj
  have hL : 0 < (L : ℝ) ^ j := P.L_pow_pos j
  have hL2 : ((L : ℝ) ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 hL.ne'
  constructor
  · rw [constraintLaplacianL_unitOne]
    set T := LinearMap.toContinuousLinearMap (P.levelDeltaPOne n m j)
    set A := LinearMap.toContinuousLinearMap (seqComp (P.chainLevelGaugeAverage n m 1) j)
    have h : averageInverseSqL (((L : ℝ) ^ j) ^ 2 • T) (P.unitGaugeAverageOne n m j) =
        (√(aseq 1 L j) ^ 2 * ((((L : ℝ) ^ j) ^ 2) ^ 2)⁻¹) • averageInverseSqL T A :=
      averageInverseSqL_smul_smul (𝕜 := ℝ) (P := A) T hL2 √(aseq 1 L j)
    refine fun f ↦ (mul_sq_le_inner_smul (by positivity) (r := C₃⁻¹ * (((L : ℝ) ^ j) ^ 2) ^ 2) ?_
      (fun f ↦ ?_) f).trans_eq (congrArg (fun T : _ →L[ℝ] _ ↦ ⟪f, T f⟫_ℝ) h.symm)
    · rw [Real.sq_sqrt (aseq_pos one_pos L j).le]
      refine (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right (half_le_aseq P.three_le_L j)
        (inv_nonneg.2 hC₃.le)).trans_eq ?_)
      field_simp
    · have h4 : (((L : ℝ) ^ j) ^ 2) ^ 2 = (L : ℝ) ^ (4 * j) := by rw [← pow_mul, ← pow_mul]; ring
      rw [h4, mul_assoc]
      refine ((inv_mul_le_iff₀ hC₃).2 (h₃ n m j hj f)).trans_eq
        (congrArg (fun T : _ →ₗ[ℝ] _ ↦ ⟪f, T f⟫_ℝ) ?_)
      exact (coe_averageInverseSqL T A).symm
  · rw [landauOperatorL_unitOne]
    set T := LinearMap.toContinuousLinearMap (P.levelDeltaAOne n m j)
    have h : averageCovarianceL (((L : ℝ) ^ j) ^ 2 • T) (P.unitAverageOne n m j) =
        (((L : ℝ) ^ j) ^ 2)⁻¹ • averageCovarianceL T (P.unitAverageOne n m j) :=
      averageCovarianceL_smul (𝕜 := ℝ) T (P.unitAverageOne n m j) hL2
    refine fun f ↦ (mul_sq_le_inner_smul (by positivity) (r := C₂⁻¹ * ((L : ℝ) ^ j) ^ 2) ?_
      (fun f ↦ ?_) f).trans_eq (congrArg (fun T : _ →L[ℝ] _ ↦ ⟪f, T f⟫_ℝ) h.symm)
    · refine (min_le_right _ _).trans_eq ?_
      field_simp
    · rw [← pow_mul', mul_assoc]
      refine ((inv_mul_le_iff₀ hC₂).2 (h₂ n m j hj f)).trans_eq
        (congrArg (fun T : _ →ₗ[ℝ] _ ↦ ⟪f, T f⟫_ℝ) ?_)
      exact (coe_averageCovarianceL T (P.unitAverageOne n m j)).symm

end CoreLean.WilsonLoop.ZeroCouplingSetting
