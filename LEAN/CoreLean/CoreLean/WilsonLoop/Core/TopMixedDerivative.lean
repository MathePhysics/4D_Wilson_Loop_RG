module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyConst
public import CoreLean.WilsonLoop.Core.GaugeParameterDeriv
public import CoreLean.WilsonLoop.Core.TopMixedForm

/-!
# The factors of the mixed term on the Bloch fields

The derivatives at `B = 0` of the factors `A`, `C` of the mixed term (`Core/TopMixedForm.lean`) in
the direction of a field `z` of the momentum `p ∈ ℤq₀`, at a Bloch field `x` of the momentum
`q ∉ ℤq₀`: "the other derivative falls on `H`, on `D` or on the gauge parameter".  If
`H₁ P_T x`, `φ H₁ P_T x`, `D φ H₁ P_T x` are at most `s` and `D̃₁[z]`, `H̃₁[z] P_T x` are bounded by
`δ` and `δ s`, the derivatives of the factors are at most a constant times `δ s (1 + d(p + q)⁻¹)²`.

## Main definitions and statements

* `ZeroCouplingSetting.IsMixedBlochBound`: the fields `z`, `x` and these bounds.
* `ZeroCouplingSetting.IsMixedBlochBound.norm_complexDerivMap_transverseParameterFamily_le`,
  `….norm_complexDerivMap_transverseGradientFamily_le`: the derivatives of `φ H P_T` and
  `D φ H P_T`.
* `ZeroCouplingSetting.IsMixedBlochBound.norm_complexDerivMap_mixedLeftFamily_le`,
  `….norm_complexDerivMap_mixedRightFamily_le`: **the derivatives of the factors**.
* `ZeroCouplingSetting.IsMixedBlochBound.norm_mixedLeftFamily_zero_le`,
  `….norm_mixedRightFamily_zero_le`: their values at `B = 0`.

## References

* Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"; `S-lem:gauge-parameter`.
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The reading of a `0`-form at the base points of the bonds has the norm `2`** in dimension
`4`. -/
theorem LieSpace.norm_funLeftL2_snd {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {ι : Type*} [Fintype ι] (f : LieSpace.L2 hG ι) :
    ‖LieSpace.funLeftL2 hG (Prod.snd : Fin 4 × ι → ι) f‖ = 2 * ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp only [LieSpace.ofLp_funLeftL2_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

set_option quotPrecheck false in
/-- The complex fields on the top lattice. -/
local notation "eZ" => RealForm.pi fun _ : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) ↦
  LieSpace.realForm lie

set_option quotPrecheck false in
/-- The `1`-forms on the top lattice. -/
local notation "eT" => cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))

set_option quotPrecheck false in
/-- The `1`-forms on the fine lattice. -/
local notation "eB" => cellForm (Fin 4 × Site (P.levelSize n m 0))

set_option quotPrecheck false in
/-- The `0`-forms on the fine lattice. -/
local notation "eS" => cellForm (Site (P.levelSize n m 0))

variable {q₀ p q : Site ((P.chainScales n m).cellNum (n + 1))}
  {x : Fin 4 × Site (P.levelSize n m (n + 1)) → G.lieCSubmodule G.lieInput_of_compactSpace} {s : ℝ}

/-! ### The values at `B = 0` -/

/-- The value at `B = 0` of the minimiser of the transverse fields along the background. -/
theorem transverseMinimiserFamily_zero :
    (P.transverseMinimiserFamily q₀ 0 : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))
      →ₗ[ℝ] LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) = P.topTransverseMinimiser q₀ := by
  rw [transverseMinimiserFamily, coe_configFamily, P.chainLandauConfig_zero]
  rfl

/-- The value at `B = 0` of `φ H P_T` along the background. -/
theorem transverseParameterFamily_zero :
    (P.transverseParameterFamily q₀ 0 : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))
      →ₗ[ℝ] LieSpace.L2 lie (Site (P.levelSize n m 0))) =
        P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) ∘ₗ
          P.topTransverseMinimiser q₀ := by
  rw [transverseParameterFamily, ContinuousLinearMap.toLinearMap_comp,
    transverseMinimiserFamily_zero, coe_configFamily, P.chainLandauConfig_zero]

/-- The value at `B = 0` of `D φ H P_T` along the background. -/
theorem transverseGradientFamily_zero :
    (P.transverseGradientFamily q₀ 0 : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))
      →ₗ[ℝ] LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) =
        P.levelUnitGaugeAction n m 1 (n + 1) ∘ₗ
          P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) ∘ₗ
            P.topTransverseMinimiser q₀ := by
  rw [transverseGradientFamily, ContinuousLinearMap.toLinearMap_comp,
    transverseParameterFamily_zero, coe_configFamily, P.chainLandauConfig_zero]

private theorem parameter_bound {δ s d h f h₁ : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hh : h ≤ s) (hf : f ≤ s) (hh₁ : h₁ ≤ δ * s) :
    Real.pi ^ 2 / 4 * δ * (d ^ 2 * h + d * f) + Real.pi / 2 * d * h₁ ≤
      5 * (δ * s) * (1 + d) ^ 2 := by
  have hπ := Real.pi_pos
  have h₁ : Real.pi ^ 2 / 4 * δ * (d ^ 2 * h + d * f) + Real.pi / 2 * d * h₁ ≤
      Real.pi ^ 2 / 4 * δ * (d ^ 2 * s + d * s) + Real.pi / 2 * d * (δ * s) := by gcongr
  have h₂ : Real.pi ^ 2 / 4 * δ * (d ^ 2 * s + d * s) + Real.pi / 2 * d * (δ * s) ≤
      5 / 2 * δ * (d ^ 2 * s + d * s) + 2 * d * (δ * s) := by
    have : Real.pi ^ 2 / 4 ≤ 5 / 2 := by nlinarith [Real.pi_lt_d2]
    have : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_d2]
    gcongr
  nlinarith [mul_nonneg (mul_nonneg hδ hs) hd, mul_nonneg (mul_nonneg hδ hs) (sq_nonneg d),
    mul_nonneg hδ hs]

private theorem gradient_bound {δ s d h f h₁ g : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hh : h ≤ s) (hf : f ≤ s) (hh₁ : h₁ ≤ δ * s) (hg : g ≤ δ * f) :
    g + (Real.pi / 2 * δ * (d * h + f) + h₁) ≤ 5 * (δ * s) * (1 + d) ^ 2 := by
  have hπ := Real.pi_pos
  have k₀ : δ * f ≤ δ * s := mul_le_mul_of_nonneg_left hf hδ
  have k₁ : Real.pi / 2 * δ * (d * h + f) ≤ 2 * δ * (d * s + s) := by
    have : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_d2]
    calc Real.pi / 2 * δ * (d * h + f) ≤ Real.pi / 2 * δ * (d * s + s) := by gcongr
      _ ≤ 2 * δ * (d * s + s) := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hδ hs) hd, mul_nonneg (mul_nonneg hδ hs) (sq_nonneg d),
    mul_nonneg hδ hs]

/-- The combination `L^{-(n+1)} u + 2 ι v` of the factor `C` is bounded by `5 s`. -/
private theorem norm_mixedRight_le {u : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    {v : Site (P.levelSize n m 0) → 𝔤ᶜ} (hu : ‖(eB).toWithInner u‖ ≤ s)
    (hv : ‖(eS).toWithInner v‖ ≤ s) :
    ‖(eB).toWithInner ((((((L : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ)) • u +
      ((2 : ℝ) : ℂ) • (eS).extendHom eB (LieSpace.funLeftL2 lie Prod.snd) v)‖ ≤ 5 * s := by
  have hι := RealForm.norm_toWithInner_extendHom_le eS eB zero_le_two
    (fun f ↦ (LieSpace.norm_funLeftL2_snd lie f).le) v
  have hL : ((L : ℝ) ^ (n + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by
    exact_mod_cast P.odd_L.pos))
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg zero_le_two,
    Real.norm_of_nonneg (inv_nonneg.2 (P.L_pow_pos _).le)]
  have := mul_le_mul_of_nonneg_right hL (norm_nonneg ((eB).toWithInner u))
  linarith

/-- **The data of a derivative of the mixed term on the Bloch fields**: a complex field `z` of a
momentum `p ∈ ℤq₀` on the top lattice, a Bloch field `x` of a momentum `q ∉ ℤq₀`, a bound `δ` of the
derivative of `D` at `z` and at `z̄`, and a number `s` which bounds `H₁ P_T x`, `φ H₁ P_T x`,
`D φ H₁ P_T x` and, times `δ`, the derivative of `H P_T` at `x`. -/
structure IsMixedBlochBound (q₀ p q : Site ((P.chainScales n m).cellNum (n + 1)))
    (z : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → 𝔤ᶜ)
    (x : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ) (δ s : ℝ) : Prop where
  mem_zmultiples : p ∈ AddSubgroup.zmultiples q₀
  notMem_zmultiples : q ∉ AddSubgroup.zmultiples q₀
  field_mem : z ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).isotypic (planeWave p)
  mem : x ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
    (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q)
  nonneg : 0 ≤ δ
  norm_deriv_gaugeAction_le : ∀ v, ‖(eB).toWithInner (complexDerivMap (eZ) (eS) (eB)
    (configFamily (P.chainLandauConfig n m) fun U ↦ P.levelUnitGaugeAction n m U (n + 1)) z v)‖ ≤
      δ * ‖(eS).toWithInner v‖
  norm_deriv_gaugeAction_conj_le : ∀ v, ‖(eB).toWithInner (complexDerivMap (eZ) (eS) (eB)
    (configFamily (P.chainLandauConfig n m) fun U ↦ P.levelUnitGaugeAction n m U (n + 1))
      ((eZ).conjₛₗ z) v)‖ ≤ δ * ‖(eS).toWithInner v‖
  norm_minimiser_le :
    ‖(eB).toWithInner ((eT).extendHom (eB) (P.topTransverseMinimiser q₀) x)‖ ≤ s
  norm_parameter_le : ‖(eS).toWithInner ((eB).extendHom (eS)
    (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
      ((eT).extendHom (eB) (P.topTransverseMinimiser q₀) x))‖ ≤ s
  norm_gradient_le : ‖(eB).toWithInner ((eS).extendHom (eB) (P.levelUnitGaugeAction n m 1 (n + 1))
    ((eB).extendHom (eS)
      (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
        ((eT).extendHom (eB) (P.topTransverseMinimiser q₀) x)))‖ ≤ s
  norm_deriv_minimiser_le : ‖(eB).toWithInner (complexDerivMap (eZ) (eT) (eB)
    (P.transverseMinimiserFamily q₀) z x)‖ ≤ δ * s

namespace IsMixedBlochBound

variable {P} [ConnectedSpace G.carrier]
  {z : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    G.lieCSubmodule G.lieInput_of_compactSpace} {δ : ℝ} (h : P.IsMixedBlochBound q₀ p q z x δ s)

include h

omit [ConnectedSpace G.carrier] in
theorem zero_le : 0 ≤ s := (norm_nonneg _).trans h.norm_minimiser_le

/-! ### The values at `B = 0` of the factors -/

omit [ConnectedSpace G.carrier] in
/-- **The factor `A` at `B = 0`**: `‖Ã₀ x‖ ≤ 2 s`. -/
theorem norm_mixedLeftFamily_zero_le :
    ‖(eB).toWithInner ((eT).extendHom (eB) (P.mixedLeftFamily q₀ 0).toLinearMap x)‖ ≤ 2 * s := by
  rw [mixedLeftFamily, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
    map_sub, RealForm.extendHom_real_smul, transverseMinimiserFamily_zero,
    transverseGradientFamily_zero, RealForm.extendHom_comp (e' := eS),
    RealForm.extendHom_comp (e' := eB), LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
    map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h₁ := h.norm_minimiser_le
  have h₂ := h.norm_gradient_le
  have h₃ := h.zero_le
  simp only [LinearMap.comp_apply]
  linarith

omit [ConnectedSpace G.carrier] in
/-- **The factor `C` at `B = 0`**: `‖C̃₀ x‖ ≤ 5 s`. -/
theorem norm_mixedRightFamily_zero_le :
    ‖(eB).toWithInner ((eT).extendHom (eB) (P.mixedRightFamily q₀ 0).toLinearMap x)‖ ≤
      5 * s := by
  rw [mixedRightFamily, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_comp, map_add,
    RealForm.extendHom_real_smul, RealForm.extendHom_real_smul, transverseParameterFamily_zero,
    transverseGradientFamily_zero, RealForm.extendHom_comp (e' := eS),
    RealForm.extendHom_comp (e' := eB), RealForm.extendHom_comp (e' := eS),
    RealForm.extendHom_comp (e' := eB)]
  exact P.norm_mixedRight_le h.norm_gradient_le h.norm_parameter_le

/-! ### The derivatives -/

/-- The derivative of the minimiser at `x` is a Bloch field at the momentum `p + q`. -/
private theorem deriv_minimiser_mem
    (hτ : ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
      P.chainLandauConfig n m (translation ℝ (LieSpace lie) _
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
        StraightExtension.translate (P.chainLandauConfig n m B)
          (-P.fineTranslationHom n m g.toAdd)) :
    complexDerivMap (eZ) (eT) (eB) (P.transverseMinimiserFamily q₀) z x ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave (p + q)) := by
  have hζ := RealForm.isComplexification_translation (Site ((P.chainScales n m).cellNum (n + 1)))
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) (LieSpace.realForm lie)
  rw [planeWave_add]
  exact (isTwistedIntertwiningMap_complexDerivMap hζ
    (isComplexification_bondTranslationRep
      ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) lie)
    (isComplexification_bondTranslationRep
      ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie)
    (P.isCovariantNear_transverseMinimiserFamily q₀ hτ) h.field_mem).mapsTo_isotypic _ h.mem

/-- The minimiser at `x` is a Bloch field at the momentum `q`. -/
private theorem minimiser_mem
    (hτ : ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
      P.chainLandauConfig n m (translation ℝ (LieSpace lie) _
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
        StraightExtension.translate (P.chainLandauConfig n m B)
          (-P.fineTranslationHom n m g.toAdd)) :
    (eT).extendHom (eB) (P.topTransverseMinimiser q₀) x ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q) := by
  rw [← transverseMinimiserFamily_zero]
  exact mapsTo_isotypic ((isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m (n + 1)).comp (AddMonoidHom.id _)) lie).isIntertwiningMap_extendHom
      (isComplexification_bondTranslationRep
        ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie)
      (P.isCovariantNear_transverseMinimiserFamily q₀ hτ).isIntertwiningMap_apply_zero) _ h.mem

omit [ConnectedSpace G.carrier] in
private theorem add_notMem : p + q ∉ AddSubgroup.zmultiples q₀ :=
  fun hpq ↦ h.notMem_zmultiples ((add_mem_cancel_left h.mem_zmultiples).1 hpq)

omit [ConnectedSpace G.carrier] h in
/-- The derivative of `φ H P_T` at the complex fields: `φ̃₁[z] H₁ P_T + φ (H P_T)~₁[z]`. -/
private theorem complexDerivMap_transverseParameterFamily :
    complexDerivMap (eZ) (eT) (eS) (P.transverseParameterFamily q₀) z x =
      complexDerivMap (eZ) (eB) (eS) (configFamily (P.chainLandauConfig n m) (fun U ↦
        P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) U (n + 1))) z
          ((eT).extendHom (eB) (P.topTransverseMinimiser q₀) x) +
        (eB).extendHom (eS)
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
          (complexDerivMap (eZ) (eT) (eB) (P.transverseMinimiserFamily q₀) z x) := by
  have h := complexDerivMap_comp (eZ) (eT) (eB) (eS)
    (P.analyticAt_configFamily_cosetLevelGaugeParameter q₀).differentiableAt
    (P.analyticAt_transverseMinimiserFamily q₀).differentiableAt z
  rw [transverseMinimiserFamily_zero, coe_configFamily, P.chainLandauConfig_zero] at h
  exact LinearMap.congr_fun h x

variable (hτ : ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
    P.chainLandauConfig n m (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
      StraightExtension.translate (P.chainLandauConfig n m B) (-P.fineTranslationHom n m g.toAdd))

include hτ

/-- **The derivative of the gauge parameter of the minimiser** in the background, on the Bloch
fields: `‖(φHP_T)~₁[z] x‖ ≤ 5 δ s (1 + d(p + q)⁻¹)²`. -/
theorem norm_complexDerivMap_transverseParameterFamily_le :
    ‖(eS).toWithInner (complexDerivMap (eZ) (eT) (eS) (P.transverseParameterFamily q₀) z x)‖ ≤
      5 * (δ * s) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 := by
  have h₁ := P.norm_complexDerivMap_cosetLevelGaugeParameter_le (eZ)
    (U := P.chainLandauConfig n m) (P.chainLandauConfig_zero n m)
    P.analyticAt_configFamily_levelUnitGaugeAction.differentiableAt
    (RealForm.isComplexification_translation _ _ _)
    (P.isCovariantNear_configFamily_levelUnitGaugeAction hτ) h.mem_zmultiples h.notMem_zmultiples
    h.field_mem h.nonneg h.norm_deriv_gaugeAction_le h.norm_deriv_gaugeAction_conj_le
    (h.minimiser_mem hτ)
  have h₂ := P.norm_toWithInner_gaugeParameter_le h.add_notMem (h.deriv_minimiser_mem hτ)
  rw [complexDerivMap_transverseParameterFamily, map_add]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (parameter_bound h.nonneg h.zero_le
    (inv_nonneg.2 (momentumDist_nonneg _)) h.norm_minimiser_le h.norm_parameter_le
      h.norm_deriv_minimiser_le))

/-- **The derivative of `D φ H P_T`** in the background, on the Bloch fields:
`‖(DφHP_T)~₁[z] x‖ ≤ 5 δ s (1 + d(p + q)⁻¹)²`. -/
theorem norm_complexDerivMap_transverseGradientFamily_le :
    ‖(eB).toWithInner (complexDerivMap (eZ) (eT) (eB) (P.transverseGradientFamily q₀) z x)‖ ≤
      5 * (δ * s) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 := by
  have h₁ := P.norm_levelUnitGaugeAction_complexDerivMap_cosetLevelGaugeParameter_le
    (eZ) (U := P.chainLandauConfig n m) (P.chainLandauConfig_zero n m)
    P.analyticAt_configFamily_levelUnitGaugeAction.differentiableAt
    (RealForm.isComplexification_translation _ _ _)
    (P.isCovariantNear_configFamily_levelUnitGaugeAction hτ) h.mem_zmultiples h.notMem_zmultiples
    h.field_mem h.nonneg h.norm_deriv_gaugeAction_le h.norm_deriv_gaugeAction_conj_le
    (h.minimiser_mem hτ)
  have h₂ := (P.norm_toWithInner_levelUnitGaugeAction_gaugeParameter_le h.add_notMem
    (h.deriv_minimiser_mem hτ)).trans h.norm_deriv_minimiser_le
  have h₀ := h.norm_deriv_gaugeAction_le ((eB).extendHom (eS)
    (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
      ((eT).extendHom (eB) (P.topTransverseMinimiser q₀) x))
  have e := complexDerivMap_comp (eZ) (eT) (eS) (eB)
    P.analyticAt_configFamily_levelUnitGaugeAction.differentiableAt
    (P.analyticAt_transverseParameterFamily q₀).differentiableAt z
  rw [transverseParameterFamily_zero, coe_configFamily, P.chainLandauConfig_zero,
    RealForm.extendHom_comp (e' := eB)] at e
  have e' := LinearMap.congr_fun e x
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    complexDerivMap_transverseParameterFamily, map_add] at e'
  refine (congrArg (fun u ↦ ‖(eB).toWithInner u‖) e').trans_le ?_
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add h₁ h₂))).trans (gradient_bound h.nonneg h.zero_le
      (inv_nonneg.2 (momentumDist_nonneg _)) h.norm_minimiser_le h.norm_parameter_le le_rfl h₀))

/-- **The derivative of the factor `A`** of the mixed term on the Bloch fields:
`‖Ã₁[z] x‖ ≤ 5 δ s (1 + d(p + q)⁻¹)²`. -/
theorem norm_complexDerivMap_mixedLeftFamily_le :
    ‖(eB).toWithInner (complexDerivMap (eZ) (eT) (eB) (P.mixedLeftFamily q₀) z x)‖ ≤
      5 * (δ * s) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 := by
  have hd := (P.analyticAt_transverseGradientFamily q₀).differentiableAt
  have e : complexDerivMap (eZ) (eT) (eB) (P.mixedLeftFamily q₀) =
      complexDerivMap (eZ) (eT) (eB) (P.transverseMinimiserFamily q₀) -
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) • complexDerivMap (eZ) (eT) (eB) (P.transverseGradientFamily q₀) := by
    rw [← complexDerivMap_const_smul]
    exact complexDerivMap_sub _ _ _ (P.analyticAt_transverseMinimiserFamily q₀).differentiableAt
      (hd.fun_const_smul _)
  have h₁ := h.norm_deriv_minimiser_le
  have h₂ := h.norm_complexDerivMap_transverseGradientFamily_le hτ
  have h₃ : 1 * (δ * s) ≤ (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 * (δ * s) :=
    mul_le_mul_of_nonneg_right (one_le_pow₀ (le_add_of_nonneg_right
      (inv_nonneg.2 (momentumDist_nonneg _)))) (mul_nonneg h.nonneg h.zero_le)
  rw [e, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_sub, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  linarith [mul_nonneg h.nonneg h.zero_le]

/-- **The derivative of the factor `C`** of the mixed term on the Bloch fields:
`‖C̃₁[z] x‖ ≤ 25 δ s (1 + d(p + q)⁻¹)²`. -/
theorem norm_complexDerivMap_mixedRightFamily_le :
    ‖(eB).toWithInner (complexDerivMap (eZ) (eT) (eB) (P.mixedRightFamily q₀) z x)‖ ≤
      25 * (δ * s) * (1 + (momentumDist (torusMomentum (p + q)))⁻¹) ^ 2 := by
  have hF := (P.analyticAt_transverseParameterFamily q₀).differentiableAt
  have hD := (P.analyticAt_transverseGradientFamily q₀).differentiableAt
  have hι := complexDerivMap_comp (eZ) (eT) (eS) (eB)
    (differentiableAt_const (LinearMap.toContinuousLinearMap (LieSpace.funLeftL2 lie
      (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0))))) hF z
  rw [complexDerivMap_const, LinearMap.zero_apply, LinearMap.zero_comp, zero_add,
    LinearMap.coe_toContinuousLinearMap] at hι
  have e : complexDerivMap (eZ) (eT) (eB) (P.mixedRightFamily q₀) z x =
      ((((L : ℝ) ^ (n + 1))⁻¹ : ℝ) : ℂ) •
          complexDerivMap (eZ) (eT) (eB) (P.transverseGradientFamily q₀) z x +
        ((2 : ℝ) : ℂ) • (eS).extendHom (eB) (LieSpace.funLeftL2 lie Prod.snd)
          (complexDerivMap (eZ) (eT) (eS) (P.transverseParameterFamily q₀) z x) := by
    have h := complexDerivMap_add (eZ) (eT) (eB) (hD.fun_const_smul ((L : ℝ) ^ (n + 1))⁻¹)
      (((differentiableAt_const (LinearMap.toContinuousLinearMap (LieSpace.funLeftL2 lie
        (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0))))).clm_comp
          hF).fun_const_smul (2 : ℝ))
    refine (LinearMap.congr_fun₂ h z x).trans ?_
    simp only [LinearMap.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact LinearMap.congr_fun₂ (complexDerivMap_const_smul _ _ _ _) z x
    · refine (LinearMap.congr_fun₂ (complexDerivMap_const_smul _ _ _ _) z x).trans ?_
      exact congrArg (((2 : ℝ) : ℂ) • ·) (LinearMap.congr_fun hι x)
  rw [e]
  refine (P.norm_mixedRight_le (h.norm_complexDerivMap_transverseGradientFamily_le hτ)
    (h.norm_complexDerivMap_transverseParameterFamily_le hτ)).trans_eq ?_
  ring

end IsMixedBlochBound

end ZeroCouplingSetting

end CoreLean.WilsonLoop
