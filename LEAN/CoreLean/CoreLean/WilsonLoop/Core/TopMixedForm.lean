module

public import CoreLean.WilsonLoop.Core.ComplexDerivSandwich
public import CoreLean.WilsonLoop.Core.HessianDefectVertexFamily
public import CoreLean.WilsonLoop.Core.LevelFeynmanVertexFamilies
public import CoreLean.WilsonLoop.Core.LevelLandauCovariance
public import CoreLean.WilsonLoop.Core.TopCurrentForm
public import CoreLean.WilsonLoop.Core.TopCurrentVertices
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Covariant

/-!
# The mixed term as a symmetrised product

The mixed term of `S-eq:top-expansion` is `-(Hᵀ K(U, J(U)) H - H₁ᵀ K(1, J(U)) H₁)`.  At a gauge
field the gauge defect of the Hessian is a bracket with the current, `𝒩_U(J) = ½ ⁅J, ·⁆ (D_U + 2ι)`
(`hessianDefect_eq`), so that all the dependence of `P_T Hᵀ K(U, J) H P_T` on the configuration, at
a given `J`, is in two factors:

`P_T Hᵀ K(U, J) H P_T = A(U)ᵀ ½ ⁅J, ·⁆ C(U) + transpose`,
`A = (1 - ½ Dφ) H P_T`, `C = (L^{-(n+1)} D + 2ι) φ H P_T`,

with `D` in the units of the top lattice.  Hence the family of the mixed term is
`-(S(B) - S(0))(J(U(B)))` for the symmetrised product `S(B)` (`symmSandwich`) of these factors along
`U(B)`.

## Main definitions

* `ZeroCouplingSetting.transverseMinimiserFamily`, `…ParameterFamily`, `…GradientFamily`: the
  families `H P_T`, `φ H P_T`, `D φ H P_T` along `U(B)`.
* `ZeroCouplingSetting.mixedLeftFamily`, `mixedRightFamily`: the two factors `A`, `C`;
  `ZeroCouplingSetting.mixedProductFamily`: their symmetrised product `S`.

## Main statements

* `ZeroCouplingSetting.levelTransverseTermFamily_cosetLevelMixedTerm_eventuallyEq`: **the family of
  the mixed term**.
* `ZeroCouplingSetting.isCovariantNear_levelTransverseTermFamily_cosetLevelMixedTerm`: it is
  covariant under the translations of the top lattice.

## References

* Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"; `S-eq:top-expansion`,
  `S-eq:hessian-defect`, `S-eq:hessian-difference`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open LinearMap Representation Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

/-- **The Hessian difference between two copies of a map `h`** is a symmetrised product:
`hᵀ (Mφ + φᵀMᵀ - ½ φᵀ(DᵀM + MᵀD)φ) h = (h - ½ Dφh)ᵀ (Mφh) + transpose`. -/
theorem adjoint_comp_hessianDifferenceOperator_comp {E F V : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (D M : F →ₗ[ℝ] E) (φ : E →ₗ[ℝ] F) (h : V →ₗ[ℝ] E) :
    h.adjoint ∘ₗ hessianDifferenceOperator D φ M ∘ₗ h =
      (h - (2 : ℝ)⁻¹ • D ∘ₗ φ ∘ₗ h).adjoint ∘ₗ M ∘ₗ φ ∘ₗ h +
        ((h - (2 : ℝ)⁻¹ • D ∘ₗ φ ∘ₗ h).adjoint ∘ₗ M ∘ₗ φ ∘ₗ h).adjoint := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  change ⟪y, h.adjoint ((M ∘ₗ φ + φ.adjoint ∘ₗ M.adjoint -
    (2 : ℝ)⁻¹ • φ.adjoint ∘ₗ (D.adjoint ∘ₗ M + M.adjoint ∘ₗ D) ∘ₗ φ) (h x))⟫ = _
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left, inner_add_right, inner_sub_right,
    inner_sub_left, real_inner_smul_right, real_inner_smul_left]
  ring

namespace ZeroCouplingSetting

open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-! ### The factors -/

section Families

variable (q : Site ((P.chainScales n m).cellNum (n + 1)))

/-- **The minimiser of the transverse fields along the background**: `H(U(B)) P_T`, the projection
`P_T` at `U = 1` for the cosets of the plane wave of `q`; `topTransverseMinimiser` at `B = 0`. -/
def transverseMinimiserFamily :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) →
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  configFamily (P.chainLandauConfig n m) fun U ↦ P.levelLandauMinimiser n m U (n + 1) ∘ₗ
    (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1))

/-- **The gauge parameter of the minimiser of the transverse fields along the background**:
`φ H P_T` at `U(B)`, `φ` the gauge parameter of the cosets. -/
def transverseParameterFamily
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
      LieSpace.L2 lie (Site (P.levelSize n m 0)) :=
  (configFamily (P.chainLandauConfig n m) (fun U ↦ P.cosetLevelGaugeParameter n m
    (AddMonoidHom.id _) (planeWave q) U (n + 1)) B).comp (P.transverseMinimiserFamily q B)

/-- **The gradient of the gauge parameter** `D φ H P_T` at `U(B)`, in the units of the top
lattice. -/
def transverseGradientFamily
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  (configFamily (P.chainLandauConfig n m) (fun U ↦ P.levelUnitGaugeAction n m U (n + 1)) B).comp
    (P.transverseParameterFamily q B)

/-- **The left factor** `A = H P_T - ½ D φ H P_T` of the mixed term. -/
def mixedLeftFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  P.transverseMinimiserFamily q B - (2 : ℝ)⁻¹ • P.transverseGradientFamily q B

/-- **The right factor** `C = L^{-(n+1)} D φ H P_T + 2 ι φ H P_T` of the mixed term, `ι` the
reading of a `0`-form at the base points of the bonds. -/
def mixedRightFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ (n + 1))⁻¹ • P.transverseGradientFamily q B +
    (2 : ℝ) • (LinearMap.toContinuousLinearMap (LieSpace.funLeftL2 lie
      (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0)))).comp
        (P.transverseParameterFamily q B)

/-- **The symmetrised product** `S(B) = (j ↦ A(B)ᵀ ½ ⁅j, ·⁆ C(B) + transpose)` of the two factors
of the mixed term. -/
def mixedProductFamily (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) :
    LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) :=
  symmSandwich (P.mixedLeftFamily q B) (P.mixedRightFamily q B)
    (LieSpace.halfLieL2 lie (Fin 4 × Site (P.levelSize n m 0)))

/-! ### The mixed term -/

/-- **`P_T Hᵀ K(U, J) H P_T` along the background is the symmetrised product of the two factors**,
where `U(B)` is a gauge field. -/
theorem cosetLevelTransverseCompression_hessianDifference_eq
    {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie}
    (hB : LatticeKappa.IsGField G (P.chainLandauConfig n m B))
    (J : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q) (n + 1)
        ((P.levelLandauMinimiser n m (P.chainLandauConfig n m B) (n + 1)).adjoint ∘ₗ
          P.cosetLevelHessianDifference n m (AddMonoidHom.id _) (planeWave q)
            (P.chainLandauConfig n m B) (n + 1) J ∘ₗ
              P.levelLandauMinimiser n m (P.chainLandauConfig n m B) (n + 1)) =
      (P.mixedProductFamily q B J).toLinearMap := by
  have hL : ((L : ℝ) ^ (n + 1))⁻¹ • P.levelUnitGaugeAction n m (P.chainLandauConfig n m B) (n + 1) =
      covariantDerivative lie 1 (P.towerConfig n m (P.chainLandauConfig n m B)) := by
    rw [levelUnitGaugeAction, inv_smul_smul₀ (P.L_pow_pos _).ne', P.chainLevelGaugeAction_zero]
  have hN : hessianDefect lie (P.towerConfig n m (P.chainLandauConfig n m B)) J ∘ₗ
      (P.transverseParameterFamily q B).toLinearMap =
        (LieSpace.halfLieL2 lie (Fin 4 × Site (P.levelSize n m 0)) J).toLinearMap ∘ₗ
          (P.mixedRightFamily q B).toLinearMap := by
    rw [hessianDefect_eq lie ((LatticeKappa.isGField_cast _).2 hB), covariantEndSum, ← hL]
    rfl
  rw [P.cosetLevelTransverseCompression_adjoint_comp_comp, cosetLevelHessianDifference,
    adjoint_comp_hessianDifferenceOperator_comp, mixedProductFamily, symmSandwich_apply,
    ContinuousLinearMap.toLinearMap_add, ← ContinuousLinearMap.adjoint_toLinearMap]
  have h : ((P.mixedLeftFamily q B).adjoint.comp
      ((LieSpace.halfLieL2 lie (Fin 4 × Site (P.levelSize n m 0)) J).comp
        (P.mixedRightFamily q B)) : _ →ₗ[ℝ] _) =
      (P.mixedLeftFamily q B).toLinearMap.adjoint ∘ₗ
        hessianDefect lie (P.towerConfig n m (P.chainLandauConfig n m B)) J ∘ₗ
          (P.transverseParameterFamily q B).toLinearMap := by
    rw [hN, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearMap.adjoint_toLinearMap]
  have hF : (P.transverseParameterFamily q B).toLinearMap =
      P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q)
        (P.chainLandauConfig n m B) (n + 1) ∘ₗ
          P.levelLandauMinimiser n m (P.chainLandauConfig n m B) (n + 1) ∘ₗ
            (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1)) := rfl
  have hA : (P.mixedLeftFamily q B).toLinearMap =
      P.levelLandauMinimiser n m (P.chainLandauConfig n m B) (n + 1) ∘ₗ
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1)) -
        (2 : ℝ)⁻¹ • P.levelUnitGaugeAction n m (P.chainLandauConfig n m B) (n + 1) ∘ₗ
          (P.transverseParameterFamily q B).toLinearMap := rfl
  rw [h, hA, hF]

/-- **The family of the mixed term** near `B = 0` is `-(S(B) - S(0))(J(U(B)))`, `S(B)` the
symmetrised product of the two factors along `U(B)` (Supplement `S-prop:top-level` (c), "First order
in `J` and in `U`"). -/
theorem levelTransverseTermFamily_cosetLevelMixedTerm_eventuallyEq :
    P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1)) =ᶠ[𝓝 0]
      fun B ↦ -((P.mixedProductFamily q B - P.mixedProductFamily q 0)
        (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))) := by
  filter_upwards [P.eventually_isGField_chainLandauConfig n m] with B hB
  have h0 := P.cosetLevelTransverseCompression_hessianDifference_eq q
    (B := 0) (P.eventually_isGField_chainLandauConfig n m).self_of_nhds
      (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))
  have hB' := P.cosetLevelTransverseCompression_hessianDifference_eq q hB
    (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))
  rw [P.chainLandauConfig_zero n m] at h0
  refine ContinuousLinearMap.coe_injective ?_
  change P.cosetLevelTransverseCompression n m _ _ _ (P.cosetLevelMixedTerm n m _ _ _ _) = _
  rw [ContinuousLinearMap.toLinearMap_neg, _root_.sub_apply, ContinuousLinearMap.toLinearMap_sub,
    ← hB', ← h0, cosetLevelMixedTerm, cosetLevelCurrentTerm]
  simp only [cosetLevelTransverseCompression, LinearMap.comp_sub, LinearMap.sub_comp,
    LinearMap.comp_neg, LinearMap.neg_comp]
  abel

/-! ### Regularity -/

/-- The minimiser `H` along `U(B)` is analytic at `B = 0`. -/
theorem analyticAt_configFamily_levelLandauMinimiser :
    AnalyticAt ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelLandauMinimiser n m U (n + 1)) 0 :=
  analyticAt_configFamily (analyticAt_levelLandauMinimiser_apply
    (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m) le_rfl)

/-- `H(U(B)) P_T` is analytic at `B = 0`. -/
theorem analyticAt_transverseMinimiserFamily : AnalyticAt ℝ (P.transverseMinimiserFamily q) 0 :=
  analyticAt_configFamily (AnalyticAt.linearMap_comp (analyticAt_levelLandauMinimiser_apply
    (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m) le_rfl)
      fun _ ↦ analyticAt_const)

/-- `D` along `U(B)`, in the units of the top lattice, is analytic at `B = 0`. -/
theorem analyticAt_configFamily_levelUnitGaugeAction :
    AnalyticAt ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.levelUnitGaugeAction n m U (n + 1)) 0 :=
  analyticAt_configFamily (analyticAt_levelUnitGaugeAction_apply
    (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m))

/-- The gauge parameter `φ` of the cosets along `U(B)` is analytic at `B = 0`. -/
theorem analyticAt_configFamily_cosetLevelGaugeParameter :
    AnalyticAt ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
      P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q) U (n + 1)) 0 :=
  analyticAt_configFamily (analyticAt_cosetLevelGaugeParameter_apply _ _
    (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m))

theorem analyticAt_transverseParameterFamily : AnalyticAt ℝ (P.transverseParameterFamily q) 0 :=
  (P.analyticAt_configFamily_cosetLevelGaugeParameter q).clm_comp
    (P.analyticAt_transverseMinimiserFamily q)

theorem analyticAt_transverseGradientFamily : AnalyticAt ℝ (P.transverseGradientFamily q) 0 :=
  P.analyticAt_configFamily_levelUnitGaugeAction.clm_comp (P.analyticAt_transverseParameterFamily q)

theorem analyticAt_mixedLeftFamily : AnalyticAt ℝ (P.mixedLeftFamily q) 0 :=
  (P.analyticAt_transverseMinimiserFamily q).sub
    ((P.analyticAt_transverseGradientFamily q).fun_const_smul (c := (2 : ℝ)⁻¹))

theorem analyticAt_mixedRightFamily : AnalyticAt ℝ (P.mixedRightFamily q) 0 :=
  ((P.analyticAt_transverseGradientFamily q).fun_const_smul (c := ((L : ℝ) ^ (n + 1))⁻¹)).add
    ((analyticAt_const.clm_comp (P.analyticAt_transverseParameterFamily q)).fun_const_smul
      (c := (2 : ℝ)))

/-- The symmetrised product of the mixed term is of class `C²` at `B = 0`. -/
theorem contDiffAt_mixedProductFamily : ContDiffAt ℝ 2 (P.mixedProductFamily q) 0 :=
  contDiffAt_symmSandwich (P.analyticAt_mixedLeftFamily q).contDiffAt
    (P.analyticAt_mixedRightFamily q).contDiffAt _

/-! ### Covariance -/

section Covariance

variable [ConnectedSpace G.carrier]
  (hτ : ∀ g : Multiplicative (Site ((P.chainScales n m).cellNum (n + 1))), ∀ᶠ B in 𝓝 0,
    P.chainLandauConfig n m (translation ℝ (LieSpace G.lieInput_of_compactSpace) _
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) g B) =
      StraightExtension.translate (P.chainLandauConfig n m B) (-P.fineTranslationHom n m g.toAdd))

set_option quotPrecheck false in
/-- The translations of the fields on the top lattice. -/
local notation "ζ" => translation ℝ (LieSpace G.lieInput_of_compactSpace)
  (Site ((P.chainScales n m).cellNum (n + 1)))
  (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))

include hτ

/-- `H(U(B)) P_T` is covariant under the translations of the top lattice. -/
theorem isCovariantNear_transverseMinimiserFamily :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.transverseMinimiserFamily q) 0 := by
  have hT := (isIntertwiningMap_id (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))).sub
    (P.isIntertwiningMap_cosetLevelRangeProj_one (m := m) (AddMonoidHom.id _) (planeWave q) le_rfl)
  obtain ⟨B, hB, h⟩ := (P.isGaugeTranslationCovariant_levelLandauMinimiser (m := m)
    (AddMonoidHom.id _) le_rfl).exists_isTranslationCovariant
  have hA : IsGaugeTranslationCovariant G ((P.fineTranslationHom n m).comp (AddMonoidHom.id _))
      (P.levelBondRep n m (AddMonoidHom.id _) (n + 1)) (P.levelBondRep n m (AddMonoidHom.id _) 0)
      fun U ↦ P.levelLandauMinimiser n m U (n + 1) ∘ₗ
        (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1)) :=
    (hB.comp (.const hT)).isGaugeTranslationCovariant_of_eq fun U hU ↦ by
      rw [h U hU]
      rfl
  exact hA.isCovariantNear_configFamily (P.eventually_isGField_chainLandauConfig n m) hτ

omit [ConnectedSpace G.carrier] in
/-- `D` along `U(B)` is covariant under the translations of the top lattice. -/
theorem isCovariantNear_configFamily_levelUnitGaugeAction :
    (ζ).IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelUnitGaugeAction n m U (n + 1)) 0 :=
  (P.isTranslationCovariant_levelUnitGaugeAction (m := m)
    (AddMonoidHom.id _) (n + 1)).isCovariantNear_configFamily hτ

/-- `φ H P_T` along `U(B)` is covariant under the translations of the top lattice. -/
theorem isCovariantNear_transverseParameterFamily :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelSiteRep n m (AddMonoidHom.id _) 0) (P.transverseParameterFamily q) 0 :=
  ((P.isTranslationCovariant_cosetLevelGaugeParameter (m := m) (AddMonoidHom.id _) (planeWave q)
    (n + 1)).isCovariantNear_configFamily hτ).comp
      (P.isCovariantNear_transverseMinimiserFamily q hτ)

/-- `D φ H P_T` along `U(B)` is covariant under the translations of the top lattice. -/
theorem isCovariantNear_transverseGradientFamily :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.transverseGradientFamily q) 0 :=
  (P.isCovariantNear_configFamily_levelUnitGaugeAction hτ).comp
    (P.isCovariantNear_transverseParameterFamily q hτ)

/-- **The left factor of the mixed term is covariant.** -/
theorem isCovariantNear_mixedLeftFamily :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.mixedLeftFamily q) 0 :=
  (P.isCovariantNear_transverseMinimiserFamily q hτ).sub
    ((P.isCovariantNear_transverseGradientFamily q hτ).const_smul _)

/-- **The right factor of the mixed term is covariant.** -/
theorem isCovariantNear_mixedRightFamily :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (P.mixedRightFamily q) 0 := by
  have hι : (ζ).IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (fun _ ↦ LinearMap.toContinuousLinearMap
        (LieSpace.funLeftL2 lie (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → _))) 0 :=
    (IsTranslationCovariant.const (φ := (P.fineTranslationHom n m).comp (AddMonoidHom.id _))
      (isIntertwiningMap_funLeftL2_snd lie ((P.towerTranslationHom n m 0).comp
        (AddMonoidHom.id _)))).isCovariantNear_configFamily (c := P.chainLandauConfig n m) hτ
  exact ((P.isCovariantNear_transverseGradientFamily q hτ).const_smul _).add
    ((hι.comp (P.isCovariantNear_transverseParameterFamily q hτ)).const_smul _)

/-- **The family of the mixed term is covariant** under the translations of the top lattice near
`B = 0` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem isCovariantNear_levelTransverseTermFamily_cosetLevelMixedTerm
    (hJ : (ζ).IsEquivariantNear (bondTranslationRep (P.towerTranslationHom n m 0) lie)
      (fun B ↦ P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1)) 0) :
    (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (P.levelTransverseTermFamily n m q (n + 1)
        (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) 0 := by
  have hu {i : ℕ} : (P.levelBondRep n m (AddMonoidHom.id _) i).IsUnitary :=
    isUnitary_bondTranslationRep
  have hN : (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0) (fun B ↦
        LieSpace.halfLieL2 lie (Fin 4 × Site (P.levelSize n m 0))
          (P.levelUnitCurrent n m (P.chainLandauConfig n m B) (n + 1))) 0 := by
    intro g
    filter_upwards [hJ g] with B hB
    rw [hB]
    refine eq_linHom_apply_iff.2 (LinearMap.ext fun f ↦ ?_)
    ext b : 1
    rfl
  have hS {A C : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) →
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))}
      (hA : (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelBondRep n m (AddMonoidHom.id _) 0) A 0)
      (hC : (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelBondRep n m (AddMonoidHom.id _) 0) C 0) :=
    let h := (hA.adjoint hu hu).comp (hN.comp hC)
    h.add (h.adjoint hu hu)
  have hc {A : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace lie) →
      LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1))) →L[ℝ]
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))}
      (hA : (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelBondRep n m (AddMonoidHom.id _) 0) A 0) :
      (ζ).IsCovariantNear (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelBondRep n m (AddMonoidHom.id _) 0) (fun _ ↦ A 0) 0 := fun g ↦
    .of_forall fun _ ↦ eq_linHom_apply_iff.2 (LinearMap.ext fun f ↦
      (hA.isIntertwiningMap_apply_zero).isIntertwining g f)
  have hA := P.isCovariantNear_mixedLeftFamily q hτ
  have hC := P.isCovariantNear_mixedRightFamily q hτ
  have h := ((hS hA hC).sub (hS (hc hA) (hc hC))).neg
  exact h.congr (P.levelTransverseTermFamily_cosetLevelMixedTerm_eventuallyEq q)

end Covariance

end Families

end ZeroCouplingSetting

end CoreLean.WilsonLoop
