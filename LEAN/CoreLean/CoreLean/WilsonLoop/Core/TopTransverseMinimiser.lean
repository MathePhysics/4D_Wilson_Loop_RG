module

public import CoreLean.WilsonLoop.Core.BlochHessianDifferenceSup
public import CoreLean.WilsonLoop.Core.LevelLowerBoundsOne
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.Core.TransverseBlochField

/-!
# The minimiser of the transverse part of a field of the top level

The operator `H₁ P_T` which stands at both sides of the current term and of the quadratic term of
`S-eq:top-expansion`: `P_T` is the projection onto the transverse fields, `H₁` the minimiser at
`U = 1`.  On Bloch fields off the coset `ℤq₀` its values, their gauge parameters and the gradients
of these are bounded by the supremum of the field, with constants which do not depend on the level
or on the torus.

## Main definitions and statements

* `ZeroCouplingSetting.topTransverseMinimiser`: `H₁ P_T`.
* `ZeroCouplingSetting.exists_eventually_norm_levelLandauMinimiser_one_le`: `H₁` is bounded in `ℓ²`.
* `ZeroCouplingSetting.norm_extendHom_gaugeParameter_topTransverseMinimiser_le`: the gauge
  parameter of `H₁ P_T x`.
* `ZeroCouplingSetting.cellBondL2_topTransverseMinimiser_le`: the norm of `H₁ P_T x` over a cell.

## References

* Supplement `S-lem:gauge-parameter`, `S-prop:top-level` (c), `S-eq:top-expansion`,
  `S-eq:defect-bloch`; Core `eq:unit-poincare`.
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-- **The minimiser `H₁` is bounded in `ℓ²`**, uniformly in the level and the torus. -/
theorem exists_eventually_norm_levelLandauMinimiser_one_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)),
        ‖P.levelLandauMinimiser n m 1 j x‖ ≤ C * ‖x‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eventually_sq_norm_le_inner_levelDeltaAOne (G := G) (L := L)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_eventually_sq_norm_le_inner_averageCovariance_levelDeltaAOne (G := G) (L := L)
  refine ⟨√(C₁ * C₂), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [h₁, h₂] with P h₁ h₂ n m j hj x
  have hL := P.L_pow_pos (2 * j)
  have h := (P.isPositive_levelDeltaAOne hj (m := m)).sq_norm_constrainedMinimiser_le
    (P.isUnit_levelDeltaAOne hj) (P.surjective_seqComp_chainLevelStep_one m hj)
    (a := C₁ * (L : ℝ) ^ (2 * j)) (b := C₂ * ((L : ℝ) ^ (2 * j))⁻¹) (by positivity)
    (h₁ n m j hj) (fun z ↦ by
      rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hL, mul_comm]
      exact h₂ n m j hj z) x
  rw [levelLandauMinimiser_one]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

section Minimiser

variable (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The minimiser `H₁ P_T` of the transverse part of a field** of the top level at `U = 1`
(Supplement `S-prop:top-level` (c)): `P_T = 1 - Q(1)` for the cosets of the plane wave of `q₀`
(`cosetLevelRangeProj`), `H₁` the minimiser `levelLandauMinimiser`. -/
def topTransverseMinimiser :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  P.levelLandauMinimiser n m 1 (n + 1) ∘ₗ
    (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))

/-- `H₁ P_T` commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_topTransverseMinimiser :
    (P.levelBondRep n m (AddMonoidHom.id _) (n + 1)).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.topTransverseMinimiser q₀) := by
  have hb (j : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) lie
  have hH := ((hb 0).isIntertwiningMap_extend_iff.1
      (P.isIntertwiningMap_translation_extend_levelDeltaAOne le_rfl)).constrainedMinimiser
      (P.isIntertwiningMap_seqComp_chainLevelStep_one le_rfl)
      isUnitary_bondTranslationRep isUnitary_bondTranslationRep
  rw [topTransverseMinimiser, levelLandauMinimiser_one]
  exact hH.comp ((isIntertwiningMap_id _).sub
    (P.isIntertwiningMap_cosetLevelRangeProj_one (AddMonoidHom.id _) (planeWave q₀) le_rfl))

/-- The covariant derivative at `U = 1` commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_levelUnitGaugeAction_one (j : ℕ) :
    (P.levelSiteRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.levelUnitGaugeAction n m 1 j) :=
  (P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _) (Nat.zero_le _)).smul _

/-- The gauge parameter of the cosets at `U = 1` commutes with the translations of the top
lattice. -/
theorem isIntertwiningMap_cosetLevelGaugeParameter_one (j : ℕ) :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 j) := by
  exact ((P.isIntertwiningMap_chainCosetGhostOperator_one _).ringInverse.comp
    ((P.isIntertwiningMap_chainLevelGaugeAction_one (AddMonoidHom.id _) (Nat.zero_le _)).adjoint
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep)).smul _

end Minimiser

variable {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- The minimiser of the transverse part of a Bloch field is a Bloch field. -/
theorem extendHom_topTransverseMinimiser_mem_isotypic
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ) :
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.topTransverseMinimiser q₀) x ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic χ :=
  have hb (j : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) lie
  mapsTo_isotypic ((hb (n + 1)).isIntertwiningMap_extendHom (hb 0)
    (P.isIntertwiningMap_topTransverseMinimiser q₀)) χ hx

/-- A bound of `H₁` in `ℓ²` bounds `H₁ P_T`. -/
theorem norm_topTransverseMinimiser_le {C : ℝ} (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))) :
    ‖P.topTransverseMinimiser q₀ x‖ ≤ C * ‖x‖ := by
  have h := P.norm_one_sub_cosetLevelRangeProj_one_le (planeWave q₀) le_rfl x
  rw [topTransverseMinimiser, LinearMap.comp_apply]
  exact (hC _).trans (mul_le_mul_of_nonneg_left h hC₀)

/-- The square root of the number of the sites of the fine lattice in a cell of the top lattice. -/
theorem sqrt_card_towerCell (L n : ℕ) :
    √(Fintype.card (Fin 4 → Fin (L ^ (n + 1 - 0))) : ℝ) = ((L : ℝ) ^ (n + 1)) ^ 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.sub_zero]
  push_cast
  ring

/-- The square root of the number of the bonds of the top lattice in one of its cells. -/
theorem sqrt_card_topBondCell (L n : ℕ) :
    √(Fintype.card (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1))))) : ℝ) = 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.sub_self, pow_zero, one_pow]
  norm_num

section Bounds

variable {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
  (ha : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖ ≤ a * ‖v‖)
  (hb : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖v‖ ≤ b * ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖)

include ha₀ hb₀ ha hb in
/-- **The gauge parameter of the minimiser of the transverse part of a Bloch field** (Supplement
`S-lem:gauge-parameter`): `L^{2(n+1)} (‖φ‖_∞ + ‖Dφ‖_∞) ≤ C ‖x‖_∞` for the gauge parameter `φ` of
`H₁ P_T x`, `x` a Bloch field off `ℤq₀`; `a` and `b` compare the norms of the values. -/
theorem norm_extendHom_gaugeParameter_topTransverseMinimiser_le
    (hq : q ∉ AddSubgroup.zmultiples q₀) {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)) :
    ((L : ℝ) ^ (n + 1)) ^ 2 *
      (‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m 0)))
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.topTransverseMinimiser q₀) x)‖ +
        ‖(cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 (n + 1))
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Site (P.levelSize n m 0)))
            (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
            ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
              (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.topTransverseMinimiser q₀) x))‖) ≤
      Scales.gaugeParameterBound * (4 * b * a) * ‖x‖ := by
  have hy := P.extendHom_one_sub_cosetLevelRangeProj_one_mem_isotypic (ψ₀ := planeWave q₀) hx
  have hd := P.bondDivergence_extend_one_sub_cosetLevelRangeProj_one le_rfl hq hx
  rw [← RealForm.extendHom_self] at hd
  have hn := RealForm.norm_extendHom_le_of_mem_isotypic (LieSpace.realForm lie)
    (P.towerBondChart n m (n + 1) le_rfl) (LieSpace.realForm lie)
    (P.towerBondChart n m (n + 1) le_rfl) ha₀ hb₀ zero_le_one ha hb
    (fun x ↦ (P.norm_one_sub_cosetLevelRangeProj_one_le (planeWave q₀) le_rfl x).trans_eq
      (one_mul _).symm) hy
  rw [sqrt_card_topBondCell, mul_one] at hn
  have h := P.norm_extendHom_gaugeParameter_le_of_bondDivergence_eq_zero hq hy hd
  simp only [RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0))),
    RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))),
    LinearMap.comp_apply] at h
  rw [topTransverseMinimiser, RealForm.extendHom_comp
    (e' := cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))), LinearMap.comp_apply]
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ Scales.gaugeParameterBound_nonneg
  linarith

include ha₀ hb₀ ha hb in
/-- **The norm per cell of the minimiser of the transverse part of a Bloch field**, at most a
multiple of the supremum of the field. -/
theorem cellBondL2_topTransverseMinimiser_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ) :
    √(Fintype.card (Fin 4 → Fin (L ^ (n + 1 - 0))) : ℝ) *
        cellBondL2 (fun t ↦ (P.towerChart n m 0 (Nat.zero_le _)).equiv (0, t))
          (valForm1LieC lie (P.levelSize n m 0)
            ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.topTransverseMinimiser q₀) x)) ≤
      b * C * 2 * a * ‖x‖ := by
  have hz := P.extendHom_topTransverseMinimiser_mem_isotypic (q₀ := q₀) hx
  have hT := P.norm_topTransverseMinimiser_le (q₀ := q₀) hC₀ hC
  have h := sqrt_card_mul_cellBondL2_extendHom_le lie (ρ := P.towerTranslationHom n m 0)
    (P.towerChart n m 0 (Nat.zero_le _)) (P.towerBondChart n m (n + 1) le_rfl) ha₀ hb₀ hC₀ ha hb
    (T := P.topTransverseMinimiser q₀) hT (χ := χ) (x := x) fun g b ↦ congrFun (hz g) b
  rw [sqrt_card_topBondCell] at h
  exact h

end Bounds

end ZeroCouplingSetting

end CoreLean.WilsonLoop
