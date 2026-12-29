module

public import CoreLean.WilsonLoop.Core.FibreSymbolCellBound
public import CoreLean.WilsonLoop.Core.LevelLaplacianLowerOne
public import CoreLean.WilsonLoop.Core.LevelLowerBoundsOne
public import CoreLean.WilsonLoop.Core.LevelUnitSymbols
public import CoreLean.WilsonLoop.Core.UniformLandau

/-!
# The symbols of the Landau operators of all the levels are uniformly bounded

In the units of the level and on the periodic parts of the fields, the data of the Landau operators
of the level `j` of every tower satisfy the bounds `IsUniformLandau` with one constant `c > 0`,
which depends on `L` and `G` only (`ZeroCouplingSetting.exists_eventually_isUniformLandau`). The
derivatives in the momentum of the top lattice are at most `16 L^{-(n+1-j)}`, so that they sum over
the levels. The bounds of the inverses, of the minimiser and of their derivatives follow by the
rules of `IsUniformLandau`.

The lower bounds are those of the tori (`Core/LevelLowerBoundsOne.lean`,
`Core/LevelLaplacianLowerOne.lean`), which pass to the symbols (Supplement `S-lem:coercive-step`).
The proof of Supplement `S-prop:current-terms` (d) bounds the derivatives by the decay of the
kernels, Core `thm:propagators`; here they are bounded by the forms.

## References

* Supplement `S-prop:current-terms` (d), `S-lem:coercive-step`, `S-sec:symbols`.
* Core `def:operators`(ii)–(iv), `thm:propagators`.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "e₀" => LieSpace.realForm G.lieInput_of_compactSpace

omit [NeZero N] in
/-- A lower bound of a symbol, on the periodic parts and in other units. -/
private theorem unit_lower_bound {D : Type*} [Fintype D]
    (φ : D → StrongDual ℝ (EuclideanSpace ℝ (Fin 4)))
    {s : EuclideanSpace ℝ (Fin 4) → PiLp 2 (fun _ : D ↦ (e₀).WithInner) →L[ℂ]
      PiLp 2 fun _ : D ↦ (e₀).WithInner} {p : EuclideanSpace ℝ (Fin 4)} {r t b : ℝ} (ht : 0 ≤ t)
    (hb : b ≤ t * r) (h : ∀ f, r * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, s p f⟫_ℂ)
    (f : PiLp 2 fun _ : D ↦ (e₀).WithInner) :
    b * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, ((t : ℂ) • phaseTwist φ φ s p) f⟫_ℂ := by
  rw [smul_apply, inner_smul_right, RCLike.re_to_complex, Complex.re_ofReal_mul]
  calc b * ‖f‖ ^ 2 ≤ t * (r * ‖f‖ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_norm_sq_le_re_inner_phaseTwist φ h f) ht

/-- **The data of the Landau operators of all the levels are uniformly bounded** at every momentum,
in the units of the level and on the periodic parts of the fields: there is a constant `c > 0`,
depending on `L` and `G` only, for which `IsUniformLandau` holds for the levels `j ≤ n + 1` of all
the towers in the regime, with derivatives at most `16 L^{-(n+1-j)}`. -/
theorem exists_eventually_isUniformLandau [ConnectedSpace G.carrier] :
    ∃ c > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n + 1 → ∀ p : EuclideanSpace ℝ (Fin 4),
      IsUniformLandau c (16 * ((L : ℝ) ^ (n + 1 - j))⁻¹) (P.unitCurvature n j)
        (P.unitGradient n j) (P.unitAverage n j) (P.unitGaugeAverage n j) p := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eventually_sq_norm_le_inner_levelDeltaAOne (G := G) (L := L)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eventually_sq_norm_le_inner_averageCovariance_levelDeltaAOne (G := G) (L := L)
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_eventually_sq_norm_le_inner_averageInverseSq_levelDeltaPOne (G := G) (L := L)
  set C := max 8 (max C₁ (max C₂ (2 * C₃))) with hCdef
  have hC : 0 < C := lt_max_of_lt_left (by norm_num)
  refine ⟨√C⁻¹, Real.sqrt_pos.2 (inv_pos.2 hC), ?_⟩
  have hc2 : √C⁻¹ ^ 2 = C⁻¹ := Real.sq_sqrt (inv_nonneg.2 hC.le)
  have hle {K : ℝ} (hK : 0 < K) (h : K ≤ C) : √C⁻¹ ^ 2 ≤ K⁻¹ := hc2.trans_le (inv_anti₀ hK h)
  filter_upwards [h₁, h₂, h₃] with P h₁ h₂ h₃ n j hj p
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  have hL : 0 < (L : ℝ) ^ j := P.L_pow_pos j
  have hl : (L : ℝ) ^ (2 * j) = ((L : ℝ) ^ j) ^ 2 := pow_mul' _ _ _
  refine
    { pos := Real.sqrt_pos.2 (inv_pos.2 hC)
      curvature := P.hasFDerivBound_unitCurvature p hj
      gradient := P.hasFDerivBound_unitGradient p hj
      average := P.hasFDerivBound_unitAverage p hj
      gaugeAverage := P.hasFDerivBound_unitGaugeAverage p hj
      norm_average_le := P.norm_unitAverage_le p hj
      norm_gaugeAverage_le := P.norm_unitGaugeAverage_le p hj
      constraintLaplacian_ge := ?_
      averageInverseSq_ge := ?_
      landauOperator_ge := ?_
      averageCovariance_ge := ?_ }
  · rw [constraintLaplacianL_unit]
    refine unit_lower_bound _ (r := (8 * ((L : ℝ) ^ j) ^ 2)⁻¹) (sq_nonneg _) ?_
      ((P.hasFibreSymbol_levelDeltaPOne hj).mul_norm_sq_le_re_inner_cellL e₀ hK
        (P.continuous_levelDeltaPSymbol n j) (P.momentumPeriodic_levelDeltaPSymbol n j)
        (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_levelDeltaPOne hj m)
        (.of_forall fun m f ↦ ?_) p)
    · refine (hle (by norm_num) (le_max_left _ _)).trans_eq ?_
      field_simp
    · rw [← hl]
      exact (inv_mul_le_iff₀ (mul_pos (by norm_num) (P.L_pow_pos _))).2
        (P.sq_norm_le_inner_levelDeltaPOne n m j hj f)
  · rw [averageInverseSqL_unit]
    refine unit_lower_bound _ (r := C₃⁻¹ * (((L : ℝ) ^ j) ^ 2) ^ 2)
      (mul_nonneg (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))) ?_
      ((P.hasFibreSymbol_averageInverseSq_levelDeltaPOne hj).mul_norm_sq_le_re_inner_cellL e₀ hK
        (P.continuous_averageInverseSq_levelDeltaPSymbol hj) (fun ℓ hℓ q ↦ by
          beta_reduce
          rw [P.momentumPeriodic_levelDeltaPSymbol n j ℓ hℓ q,
            P.momentumPeriodic_levelGaugeAverageSymbol n j ℓ hℓ q])
        (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_averageInverseSq hj m)
        (.of_forall fun m f ↦ ?_) p)
    · have ha : 1 / 2 ≤ aseq 1 L j := half_le_aseq P.three_le_L j
      refine (hle (mul_pos two_pos hC₃) ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans ?_
      rw [Real.sq_sqrt (one_half_pos.le.trans ha)]
      calc (2 * C₃)⁻¹ = 1 / 2 * C₃⁻¹ := by rw [mul_inv, one_div]
        _ ≤ aseq 1 L j * C₃⁻¹ := mul_le_mul_of_nonneg_right ha (inv_nonneg.2 hC₃.le)
        _ = _ := by field_simp
    · have h4 : (((L : ℝ) ^ j) ^ 2) ^ 2 = (L : ℝ) ^ (4 * j) := by rw [← pow_mul, ← pow_mul]; ring
      rw [h4, mul_assoc]
      exact (inv_mul_le_iff₀ hC₃).2 (h₃ n m j hj f)
  · rw [landauOperatorL_unit]
    refine unit_lower_bound _ (r := (C₁ * ((L : ℝ) ^ j) ^ 2)⁻¹) (sq_nonneg _) ?_
      ((P.hasFibreSymbol_levelDeltaAOne hj).mul_norm_sq_le_re_inner_cellL e₀ hK
        (P.continuous_levelDeltaASymbol hj) (P.momentumPeriodic_levelDeltaASymbol n j)
        (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne hj)
        (.of_forall fun m f ↦ ?_) p)
    · refine (hle hC₁ ((le_max_left _ _).trans (le_max_right _ _))).trans_eq ?_
      field_simp
    · rw [← hl]
      exact (inv_mul_le_iff₀ (mul_pos hC₁ (P.L_pow_pos _))).2 (h₁ n m j hj f)
  · rw [averageCovarianceL_unit]
    refine unit_lower_bound _ (r := C₂⁻¹ * ((L : ℝ) ^ j) ^ 2) (inv_nonneg.2 (sq_nonneg _)) ?_
      ((P.hasFibreSymbol_averageCovariance_levelDeltaAOne hj).mul_norm_sq_le_re_inner_cellL e₀ hK
        (P.continuous_averageCovariance_levelDeltaASymbol hj) (fun ℓ hℓ q ↦ by
          beta_reduce
          rw [P.momentumPeriodic_levelDeltaASymbol n j ℓ hℓ q,
            P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ q])
        (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_averageCovariance hj m)
        (.of_forall fun m f ↦ ?_) p)
    · refine (hle hC₂ ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans_eq ?_
      field_simp
    · rw [← hl, mul_assoc]
      exact (inv_mul_le_iff₀ hC₂).2 (h₂ n m j hj f)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
