module

public import CoreLean.WilsonLoop.Core.GaugeParameterMultiplier
public import CoreLean.WilsonLoop.Core.HessianDefectL2
public import CoreLean.WilsonLoop.Core.LandauGaugeParameterBound
public import CoreLean.WilsonLoop.Core.LevelLandauExpansion
public import CoreLean.WilsonLoop.Core.LevelLaplacianLowerOne
public import CoreLean.WilsonLoop.Core.TopTransverseMinimiser

/-!
# The perturbation `K'` between a minimiser and a field of finite energy

The operator `K'(1, J) = K(1, J) - Δ'_π(1, J)` of `S-eq:top-expansion`, a linear map of the current
`J`, maps the minimiser `H₁ P_T x` of a transverse field to a source on the internal line.  Tested
with a Bloch field `Y` of a momentum `p'` off `ℤq₀` the source is bounded by the energy
`⟨Y, G⁻¹ Y⟩^{1/2}`, with the factor `1 + d(p')⁻¹` of the gauge parameter of `Y`.

## Main definitions and statements

* `ZeroCouplingSetting.sq_norm_levelLandauParameter_one_le`: `‖λ_Y‖² ≤ 64 ⟨Y, G⁻¹ Y⟩`.
* `ZeroCouplingSetting.exists_eventually_sq_norm_le_inner_levelLandauPrecision_one`:
  `‖Y‖² ≤ C ⟨Y, G⁻¹ Y⟩`.
* `ZeroCouplingSetting.topPerturbation`: `J ↦ K'(1, J)`.
* `ZeroCouplingSetting.norm_sesqExtend_topPerturbation_le`: the bound of the source.

## References

* Supplement `S-prop:top-level` (c), the term `H^*K'C_GK'H`; `S-eq:top-expansion`,
  `S-lem:gauge-parameter`, `S-eq:hessian-difference`; Core `def:landau-operators`(i).
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace InnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open SequenceOperators (aseq)

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-! ### The energy of the Landau gauge -/

/-- **The norm is bounded by the energy** at `U = 1` in the units of the level, uniformly in the
level and the torus (Core `eq:unit-poincare`;
`exists_eventually_sq_norm_le_inner_levelDeltaAOne`). -/
theorem exists_eventually_sq_norm_le_inner_levelLandauPrecision_one [ConnectedSpace G.carrier] :
    ∃ C > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)),
        ‖x‖ ^ 2 ≤ C * ⟪x, P.levelLandauPrecision n m 1 j x⟫ := by
  obtain ⟨C, hC, h⟩ := exists_eventually_sq_norm_le_inner_levelDeltaAOne (G := G) (L := L)
  refine ⟨C, hC, h.mono fun P hP n m j hj x ↦ (hP n m j hj x).trans_eq ?_⟩
  rw [levelLandauPrecision_one, LinearMap.smul_apply, real_inner_smul_right, ← pow_mul,
    mul_comm j 2, mul_assoc]

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- `G⁻¹` is positive at `U = 1`. -/
theorem isPositive_levelLandauPrecision_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelLandauPrecision n m 1 j).IsPositive := by
  rw [levelLandauPrecision_one]
  exact (P.isPositive_levelDeltaAOne hj).smul_of_nonneg (by positivity)

/-- **The gauge parameter of the Landau gauge is bounded by the energy** at `U = 1`, in the units of
the level (Supplement `S-prop:top-level` (c); `sq_norm_landauGaugeParameter_le`). -/
theorem sq_norm_levelLandauParameter_one_le {j : ℕ} (hj : j ≤ n + 1)
    (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    ‖P.levelLandauParameter n m 1 j x‖ ^ 2 ≤ 8 ^ 2 * ⟪x, P.levelLandauPrecision n m 1 j x⟫ := by
  have hL : ((L : ℝ) ^ j) ^ 2 ≠ 0 := pow_ne_zero 2 (P.L_pow_pos j).ne'
  have ha : ((L : ℝ) ^ j) ^ 2 * (aseq 1 L j / (L : ℝ) ^ (2 * j)) = aseq 1 L j := by
    rw [← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (P.L_pow_pos _).ne']
  have hΔ := P.constraintLaplacian_levelUnitGaugeAction_one (n := n) (m := m) (j := j)
  refine sq_norm_landauGaugeParameter_le ?_ zero_le_one ?_ ?_ (fun y ↦ ?_) x
  · rw [levelUnitCurrent_one, levelLandauCorrection_zero, sub_zero, towerConfig_one,
      ← P.chainGaugeInvariantHessian_one_eq_levelHessian]
    exact (P.isPositive_chainGaugeInvariantHessian_one n m).smul_of_nonneg (by positivity)
  · rw [hΔ]
    exact (P.isUnit_levelDeltaPOne n m j).smul (Units.mk0 _ hL)
  · have h := (P.isLandauGaugeSetting_one (m := m) hj).isSymmetricProjection_landauProjection
      (P.aseq_div_L_pow_pos j)
    rw [← landauProjection_smul (P.L_pow_pos j).ne', ha] at h
    exact h
  · refine (P.sq_norm_le_inner_levelDeltaPOne n m j hj y).trans_eq ?_
    rw [hΔ, LinearMap.smul_apply, real_inner_smul_right, ← pow_mul, mul_comm j 2, mul_assoc]

/-- `λ` commutes with the translations of the top lattice at `U = 1`. -/
theorem isIntertwiningMap_levelLandauParameter_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) 0) (P.levelLandauParameter n m 1 j) :=
  (P.isIntertwiningMap_levelUnitGaugeAction_one j).landauGaugeParameter
    (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj) isUnitary_bondTranslationRep
      isUnitary_siteTranslationRep isUnitary_siteTranslationRep _

/-- `C_G` commutes with the translations of the top lattice at `U = 1`. -/
theorem isIntertwiningMap_levelLandauCovariance {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.levelLandauCovariance n m j) := by
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have h := (hb.isIntertwiningMap_extend_iff.1
    (P.isIntertwiningMap_translation_extend_levelDeltaAOne hj)).smul (((L : ℝ) ^ j) ^ 2)
  rw [← levelLandauPrecision_one] at h
  exact h.constrainedCovariance (P.isIntertwiningMap_seqComp_chainLevelStep_one hj)
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep

/-! ### The perturbation -/

section Perturbation

variable (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The perturbation as a linear map of the current** (Supplement `S-eq:top-expansion`):
`K'(1, J) = K(1, J) - Δ'_π(1, J)`, the difference of the Hessian differences with the gauge
parameters of the cosets and of the Landau gauge. -/
def topPerturbation :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :=
  hessianDifferenceOn lie 1 (P.levelUnitGaugeAction n m 1 (n + 1))
      (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) LinearMap.id -
    hessianDifferenceOn lie 1 (P.levelUnitGaugeAction n m 1 (n + 1))
      (P.levelLandauParameter n m 1 (n + 1)) LinearMap.id

theorem cosetLevelPerturbation_eq_topPerturbation
    (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    P.cosetLevelPerturbation n m (AddMonoidHom.id _) (planeWave q₀) (n + 1) J =
      P.topPerturbation q₀ J := by
  rw [topPerturbation, LinearMap.sub_apply, hessianDifferenceOn_apply, hessianDifferenceOn_apply,
    LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id,
    LinearMap.comp_id, cosetLevelPerturbation, cosetLevelHessianDifference, levelLandauCorrection,
    P.towerConfig_one]

/-- `K'(1, J)` is symmetric. -/
theorem adjoint_topPerturbation (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    (P.topPerturbation q₀ J).adjoint = P.topPerturbation q₀ J := by
  have h (φ) := (isSymmetric_hessianDifferenceOperator (P.levelUnitGaugeAction n m 1 (n + 1)) φ
    (hessianDefect lie 1 J)).adjoint_eq
  rw [topPerturbation, LinearMap.sub_apply, hessianDifferenceOn_apply, hessianDifferenceOn_apply,
    LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id,
    LinearMap.comp_id, map_sub, h, h]

/-- `K'(1, ·)` commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_topPerturbation :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      ((P.levelBondRep n m (AddMonoidHom.id _) 0).linHom
        (P.levelBondRep n m (AddMonoidHom.id _) 0)) (P.topPerturbation q₀) := by
  rw [topPerturbation, levelBondRep]
  have h := isIntertwiningMap_sub_hessianDifferenceOn_id_one lie
    (ψ := (P.towerTranslationHom n m 0).comp (AddMonoidHom.id _))
    (P.isIntertwiningMap_levelUnitGaugeAction_one (n + 1))
    (P.isIntertwiningMap_cosetLevelGaugeParameter_one q₀ (n + 1))
    (P.isIntertwiningMap_levelLandauParameter_one le_rfl)
  with_reducible exact h

end Perturbation

/-- The sum of the terms of the source: `u`, `f`, `g` for the minimiser, its gauge parameter and
the gradient of this, `y`, `f'`, `g'`, `l` for the field on the internal line. -/
private theorem source_le {s u f g y f' g' l c e d : ℝ} (hs : 0 ≤ s) (hu₀ : 0 ≤ u)
    (hg₁ : 0 ≤ g) (hy₀ : 0 ≤ y) (hg₀ : 0 ≤ g') (hc : 0 ≤ c) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hu : u ≤ s) (hf : f ≤ s) (hg : g ≤ s) (hy : y ≤ c * e) (hf' : f' ≤ Real.pi / 2 * d * y)
    (hg' : g' ≤ y) (hl : l ≤ 8 * e) :
    f * y + f' * u + 2⁻¹ * (f * g' + f' * g) + l * u ≤ s * (3 * c + 8) * (1 + d) * e := by
  have hf'' : f' ≤ 2 * d * (c * e) := hf'.trans (by gcongr; linarith [Real.pi_le_four])
  calc f * y + f' * u + 2⁻¹ * (f * g' + f' * g) + l * u
      ≤ s * (c * e) + 2 * d * (c * e) * s + 2⁻¹ * (s * (c * e) + 2 * d * (c * e) * s) +
          8 * e * s := by
        have := hg'.trans hy
        gcongr
    _ ≤ s * (3 * c + 8) * (1 + d) * e := by
        have h₁ : 0 ≤ s * c * e := by positivity
        have h₂ : 0 ≤ s * e * d := by positivity
        nlinarith

variable {q₀ p : Site ((P.chainScales n m).cellNum (n + 1))}

/-- **The source of the perturbation on an internal line is bounded by the energy** (Supplement
`S-prop:top-level` (c), the term `H^*K'C_GK'H`): let `u` be in the Landau gauge, `s` a bound of the
`ℓ²` norms of `u`, of its gauge parameter `φ_u` and of `D φ_u`, and `Y` a Bloch field of a momentum
`p` off `ℤq₀`.  Then `|⟨K'(1, j) u, Y⟩| ≤ c ‖j‖_∞ s (1 + d(p)⁻¹) ⟨Y, G⁻¹ Y⟩^{1/2}`. -/
theorem norm_sesqExtend_topPerturbation_le {C s : ℝ} (hs : 0 ≤ s)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)),
      ‖x‖ ^ 2 ≤ C * ⟪x, P.levelLandauPrecision n m 1 (n + 1) x⟫)
    (hp : p ∉ AddSubgroup.zmultiples q₀) (j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ)
    {u Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p))
    (hu : ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner u‖ ≤ s)
    (hφ : ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) u)‖ ≤ s)
    (hDφ : ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Site (P.levelSize n m 0))).extendHom (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (P.levelUnitGaugeAction n m 1 (n + 1))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m 0)))
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) u))‖ ≤ s)
    (hl : (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
      (cellForm (Site (P.levelSize n m 0))) (P.levelLandauParameter n m 1 (n + 1)) u = 0) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).sesqExtend
        (innerₗ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) ∘ₗ P.topPerturbation q₀) j u) Y‖ ≤
      4 * √N * ‖j‖ * s * (3 * √C + 8) * (1 + (momentumDist (torusMomentum p))⁻¹) *
        √(⟪(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y,
          (cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
            ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
              (P.levelLandauPrecision n m 1 (n + 1)) Y)⟫_ℂ).re := by
  set E := (⟪(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y,
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extend
        (P.levelLandauPrecision n m 1 (n + 1)) Y)⟫_ℂ).re with hE
  have hU : LatticeKappa.IsGField G (1 : Config N (P.levelSize n m 0)) :=
    fun _ _ ↦ G.carrier.one_mem
  have hE₀ : 0 ≤ E :=
    ((cellForm (Fin 4 × Site (P.levelSize n m 0))).isPositive_conj_extend
      (P.isPositive_levelLandauPrecision_one le_rfl)).re_inner_nonneg_right
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y) |>.trans_eq <| by
      rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
      rfl
  have hY₂ : ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner Y‖ ≤ √C * √E := by
    have h := RealForm.sq_norm_toWithInner_extendHom_le_of_inner
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (A := LinearMap.id) hC Y
    rw [RealForm.extendHom_id, LinearMap.id_apply] at h
    rw [← Real.sqrt_mul' _ hE₀]
    exact Real.le_sqrt_of_sq_le h
  have hlY : ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
        (P.levelLandauParameter n m 1 (n + 1)) Y)‖ ≤ 8 * √E := by
    have h := RealForm.sq_norm_toWithInner_extendHom_le_of_inner
      (cellForm (Fin 4 × Site (P.levelSize n m 0))) (cellForm (Site (P.levelSize n m 0)))
      (P.sq_norm_levelLandauParameter_one_le le_rfl) Y
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hE₀]
  have h := norm_sesqExtend_sub_hessianDifferenceOn_id_le lie hU
    (P.levelUnitGaugeAction n m 1 (n + 1))
    (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
    (P.levelLandauParameter n m 1 (n + 1)) j hl Y
  rw [topPerturbation]
  with_reducible refine h.trans ?_
  have hd : 0 ≤ (momentumDist (torusMomentum p))⁻¹ := inv_nonneg.2 (momentumDist_nonneg _)
  rw [mul_assoc _ s, mul_assoc _ (s * _), mul_assoc _ (s * _ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact source_le hs (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hd hu hφ hDφ hY₂
    (P.norm_toWithInner_gaugeParameter_le hp hY)
    (P.norm_toWithInner_levelUnitGaugeAction_gaugeParameter_le hp hY) hlY

end ZeroCouplingSetting

end CoreLean.WilsonLoop
