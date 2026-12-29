module

public import CoreLean.WilsonLoop.Core.ComplexDerivCalculus
public import CoreLean.WilsonLoop.Core.ComplexDerivLinearFamily
public import CoreLean.WilsonLoop.Core.LevelCosetCovariance
public import CoreLean.WilsonLoop.Core.TopFormAssembly
public import CoreLean.WilsonLoop.Core.TopTransverseMinimiser

/-!
# The form of the current term on transverse Bloch fields

The compression of the current term of `S-eq:top-expansion` to the transverse fields is
`-P_T H₁ᵀ K(1, J(U)) H₁ P_T`, a linear map of the current `J(U)`.  At a Bloch current of a momentum
in `ℤq₀` its fibre off `ℤq₀` is bounded by the supremum of the current.

## Main definitions and statements

* `ZeroCouplingSetting.topCurrentForm`: `J ↦ P_T H₁ᵀ K(1, J) H₁ P_T`.
* `ZeroCouplingSetting.cosetLevelTransverseCompression_cosetLevelCurrentTerm`: the current term.
* `ZeroCouplingSetting.norm_inv_card_mul_sesqExtend_topCurrentForm_le`: its form per cell.
* `ZeroCouplingSetting.norm_blochFibre_topCurrentForm_le`: its fibres.

## References

* Supplement `S-prop:top-level` (c), `S-eq:top-expansion`, `S-eq:hessian-difference`,
  `S-eq:defect-bloch`, `S-lem:gauge-parameter`.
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
  (P : ZeroCouplingSetting G L) {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-- **The current commutes with the translations of the top lattice** (Supplement `S-sec:symbols`,
"Cosets"; `current_translate`). -/
theorem levelUnitCurrent_translate (U : Config N (P.chainScales n m).size) (j : ℕ)
    (g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) :
    P.levelUnitCurrent n m (StraightExtension.translate U (-P.fineTranslationHom n m g.toAdd)) j =
      bondTranslationRep (P.towerTranslationHom n m 0) lie g (P.levelUnitCurrent n m U j) := by
  have h := P.towerConfig_translate_fineTranslationHom U (-g.toAdd)
  rw [map_neg, map_neg] at h
  have h' := projForm1L2_current_translate lie (φ := P.towerTranslationHom n m 0) 1
    (P.towerConfig n m U) g
  rw [levelUnitCurrent, h, h', levelUnitCurrent, map_smul]

section Form

variable (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The form of the current term as a linear map of the current** (Supplement
`S-prop:top-level` (c)): `P_T H₁ᵀ K(1, J) H₁ P_T`. -/
abbrev topCurrentForm :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))) :=
  hessianDifferenceOn lie 1 (P.levelUnitGaugeAction n m 1 (n + 1))
    (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
      (P.topTransverseMinimiser q₀)

/-- The compression of a negative. -/
theorem cosetLevelTransverseCompression_neg
    (A : Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))))) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1) (-A) =
      -P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1) A := by
  rw [cosetLevelTransverseCompression, LinearMap.neg_comp, LinearMap.comp_neg]
  rfl

/-- **The compression to the transverse fields of an operator between two copies of a map `h`** into
the fine lattice: `P_T hᵀ A h P_T = (h P_T)ᵀ A (h P_T)`, since `P_T` is symmetric. -/
theorem cosetLevelTransverseCompression_adjoint_comp_comp
    (A : Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))))
    (h : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →ₗ[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1)
        (h.adjoint ∘ₗ A ∘ₗ h) =
      (h ∘ₗ (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1
          (n + 1))).adjoint ∘ₗ A ∘ₗ
        h ∘ₗ (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) := by
  have hs : (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) :
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))))).adjoint =
        1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) := by
    rw [one_sub_cosetLevelRangeProj]
    exact (LinearMap.isPositive_one.regularisedSchurComplement
      ((P.isUnitary_levelSiteRep n m _ _).isPositive_realBlochProj _)).adjoint_eq
  rw [LinearMap.adjoint_comp, hs, cosetLevelTransverseCompression]
  simp only [LinearMap.comp_assoc]

/-- **The compression to the transverse fields of an operator between two minimisers**:
`P_T H₁ᵀ A H₁ P_T = (H₁ P_T)ᵀ A (H₁ P_T)`. -/
theorem cosetLevelTransverseCompression_adjoint_levelLandauMinimiser
    (A : Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)))) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1)
        ((P.levelLandauMinimiser n m 1 (n + 1)).adjoint ∘ₗ A ∘ₗ
          P.levelLandauMinimiser n m 1 (n + 1)) =
      (P.topTransverseMinimiser q₀).adjoint ∘ₗ A ∘ₗ P.topTransverseMinimiser q₀ :=
  P.cosetLevelTransverseCompression_adjoint_comp_comp q₀ A _

/-- **The compression of the current term to the transverse fields is linear in the current.** -/
theorem cosetLevelTransverseCompression_cosetLevelCurrentTerm
    (U : Config N (P.chainScales n m).size) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q₀) (n + 1)
        (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q₀) U (n + 1)) =
      -P.topCurrentForm q₀ (P.levelUnitCurrent n m U (n + 1)) := by
  rw [topCurrentForm, hessianDifferenceOn_apply, cosetLevelCurrentTerm,
    cosetLevelTransverseCompression_neg,
    cosetLevelTransverseCompression_adjoint_levelLandauMinimiser,
    cosetLevelHessianDifference, P.towerConfig_one]

/-- The form of the current term commutes with the translations of the top lattice. -/
theorem isIntertwiningMap_topCurrentForm :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      ((P.levelBondRep n m (AddMonoidHom.id _) (n + 1)).linHom
        (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))) (P.topCurrentForm q₀) :=
  isIntertwiningMap_hessianDifferenceOn_one lie isUnitary_bondTranslationRep
    (P.isIntertwiningMap_levelUnitGaugeAction_one (n + 1))
    (P.isIntertwiningMap_cosetLevelGaugeParameter_one q₀ (n + 1))
    (P.isIntertwiningMap_topTransverseMinimiser q₀)

end Form

variable {q₀ p q q' : Site ((P.chainScales n m).cellNum (n + 1))}

variable {a b C : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
  (ha : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖ ≤ a * ‖v‖)
  (hb : ∀ v : G.lieCSubmodule G.lieInput_of_compactSpace,
    ‖v‖ ≤ b * ‖(LieSpace.realForm G.lieInput_of_compactSpace).toWithInner v‖)

include ha₀ hb₀ ha hb in
/-- **The form of the current term on transverse Bloch fields** (Supplement `S-prop:top-level` (c),
`S-eq:defect-bloch`): per cell it is bounded by the suprema of the current and of the two fields. -/
theorem norm_inv_card_mul_sesqExtend_topCurrentForm_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hq : q ∉ AddSubgroup.zmultiples q₀) (hq' : q' ∉ AddSubgroup.zmultiples q₀)
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ)
    {x y : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hx : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q))
    (hy : y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q')) :
    ‖(Fintype.card (Site ((P.chainScales n m).cellNum (n + 1))) : ℂ)⁻¹ *
      (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).sesqExtend
        (innerₗ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))))
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) ∘ₗ P.topCurrentForm q₀) j x) y‖ ≤
      32 * √N * ‖j‖ * ((b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)) * ‖y‖) *
        ((b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)) * ‖x‖) := by
  have hgb := Scales.gaugeParameterBound_nonneg
  set K := b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)
  have hK₁ : b * C * 2 * a ≤ K := le_add_of_nonneg_right (by positivity)
  have hK₂ : Scales.gaugeParameterBound * (4 * b * a) ≤ K := le_add_of_nonneg_left (by positivity)
  have h₁ {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
      {z : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
      (hz : z ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ) :=
    (P.cellBondL2_topTransverseMinimiser_le (q₀ := q₀) ha₀ hb₀ ha hb hC₀ hC hz).trans
      (mul_le_mul_of_nonneg_right hK₁ (norm_nonneg z))
  have h₂ {p : Site ((P.chainScales n m).cellNum (n + 1))} (hp : p ∉ AddSubgroup.zmultiples q₀)
      {z : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
      (hz : z ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave p)) :=
    (P.norm_extendHom_gaugeParameter_topTransverseMinimiser_le ha₀ hb₀ ha hb hp hz).trans
      (mul_le_mul_of_nonneg_right hK₂ (norm_nonneg z))
  have hL : 0 ≤ ((L : ℝ) ^ (n + 1)) ^ 2 := by positivity
  simp only [← sqrt_card_towerCell L n] at h₂ hL
  have hx₂ := h₂ hq hx
  have hy₂ := h₂ hq' hy
  have hx₀ := P.extendHom_topTransverseMinimiser_mem_isotypic (q₀ := q₀) hx
  have hy₀ := P.extendHom_topTransverseMinimiser_mem_isotypic (q₀ := q₀) hy
  have hD := P.isIntertwiningMap_levelUnitGaugeAction_one (n := n) (m := m) (n + 1)
  have hφ := P.isIntertwiningMap_cosetLevelGaugeParameter_one q₀ (n + 1)
  rw [levelSiteRep_id, levelBondRep_id] at hD hφ
  have hU : LatticeKappa.IsGField G (1 : Config N (P.levelSize n m 0)) :=
    fun _ _ ↦ G.carrier.one_mem
  have h := norm_inv_card_mul_sesqExtend_hessianDifferenceOn_le lie
    (ρ := P.towerTranslationHom n m 0) (P.towerChart n m 0 (Nat.zero_le _))
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) hU (T := P.topTransverseMinimiser q₀) hD hφ
    (χ := χ) (χ₁ := planeWave q) (χ₂ := planeWave q') (j := j) (x := x) (y := y)
    (κ := K * ‖x‖) (κ' := K * ‖y‖)
    (fun g ↦ congrFun (hj g)) (fun g ↦ congrFun (hx₀ g)) (fun g ↦ congrFun (hy₀ g)) (h₁ hx)
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hL).trans hx₂)
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hL).trans hx₂) (h₁ hy)
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hL).trans hy₂)
    ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hL).trans hy₂)
  with_reducible exact h

include ha₀ hb₀ ha hb in
/-- **The fibre of the form of the current term** at a Bloch current of a momentum of `ℤq₀`, off
`ℤq₀` (Supplement `S-prop:top-level` (c)). -/
theorem norm_blochFibre_topCurrentForm_le (hC₀ : 0 ≤ C)
    (hC : ∀ x : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))),
      ‖P.levelLandauMinimiser n m 1 (n + 1) x‖ ≤ C * ‖x‖)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀)
    {j : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hj : j ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave p)) :
    ‖LinearMap.toContinuousLinearMap (blochFibre (P.towerBondChart n m (n + 1) le_rfl)
        (P.towerBondChart n m (n + 1) le_rfl) (planeWave q)
        ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendLinear
          ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))) ∘ₗ P.topCurrentForm q₀) j))‖ ≤
      b ^ 2 * (32 * √N * ‖j‖ *
        (b * C * 2 * a + Scales.gaugeParameterBound * (4 * b * a)) ^ 2) := by
  have hbi (i : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m i).comp (AddMonoidHom.id _)) lie
  have hM := isIntertwiningMap_complexDerivMap (hbi 0) (hbi (n + 1)) (hbi (n + 1))
    (G := fun z ↦ LinearMap.toContinuousLinearMap (P.topCurrentForm q₀ z))
    fun g ↦ .of_forall fun z ↦ (P.isIntertwiningMap_topCurrentForm q₀).isIntertwining g z
  have hpq : p + q ∉ AddSubgroup.zmultiples q₀ := fun h ↦
    hq ((AddSubgroup.add_mem_cancel_left _ hp).1 h)
  have hw : planeWave (p + q) = planeWave p + planeWave q := map_add planeWaveAddEquiv p q
  refine (LieSpace.realForm lie).norm_toContinuousLinearMap_blochFibre_le_of_sesqExtend
    (P.towerBondChart n m (n + 1) le_rfl) (by positivity) hb (χ' := planeWave (p + q))
    (fun x hx ↦ ?_) fun x hx y hy ↦ ?_
  · rw [hw, ← complexDerivMap_linearFamily]
    exact hM.apply_apply_mem_isotypic hj hx
  · have h := P.norm_inv_card_mul_sesqExtend_topCurrentForm_le ha₀ hb₀ ha hb hC₀ hC hq hpq hj hx hy
    refine h.trans_eq ?_
    ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
