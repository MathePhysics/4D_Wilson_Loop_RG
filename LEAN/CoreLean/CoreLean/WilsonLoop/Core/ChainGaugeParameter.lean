module

public import CoreLean.WilsonLoop.Core.BondDivergenceBridge
public import CoreLean.WilsonLoop.Core.HessianCurvaturePairing
public import CoreLean.WilsonLoop.Core.LandauConstrainedMinimiser
public import CoreLean.WilsonLoop.Core.LandauSystemOneKernel
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
public import CoreLean.WilsonLoop.Core.LevelSplitFormSymbol
public import CoreLean.WilsonLoop.Core.TopFormTerms
public import CoreLean.WilsonLoop.Core.TorusGaugeParameter
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormPiNatural
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ConstrainedMinimiser
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsotypicSum

/-!
# The gauge parameter of the trivial Landau minimiser of the chain

The trivial minimiser `H₀ = G Qᵀ (Q G Qᵀ)⁻¹` of the top level of the chain, `G⁻¹ = Δ_𝖺(1)`, and the
gauge parameter `φ = (DᵀD + P₀)⁻¹ Dᵀ` of the cosets.  On the plane waves with a transverse
amplitude `z` and a momentum off the coset `ℤp`, `φ H₀ z` and its gradient are bounded in the
supremum norm by `C |z|`, uniformly in the level and the torus (Supplement `S-lem:gauge-parameter`).

## Main statements

* `ZeroCouplingSetting.isLandauMinimiser_constrainedMinimiser`: the fields `H₀ z` satisfy the
  first-order conditions `Scales.IsLandauMinimiser` on the fine lattice of the torus.
* `ZeroCouplingSetting.norm_extendHom_gaugeParameter_le`: the bound, with the absolute constant
  `Scales.gaugeParameterBound` of the torus.

## Implementation notes

The composite `Q̃` of the steps of the chain is `L^{2(n+1)}` times the average `Q_{n+1}` of the
torus (`chainAverageOne_toLp_formCast`): the operators of the chain act on `ℓ²` spaces without
weights.  Hence the factor `L^{2(n+1)}` in the bound.

## References

* Supplement `S-lem:gauge-parameter`, `S-sec:symbols` ("Cosets"); Core `def:operators`,
  `def:landau-gauge`.
-/

@[expose] public section

open Finset LinearMap Representation CoreLean.MomentumSymbols
open scoped ComplexConjugate Matrix.Norms.L2Operator RealInnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-- The supremum norm does not see a transport (`norm_formCast` for the functions of the sites). -/
private theorem norm_comp_cast {E : Type*} [SeminormedAddCommGroup E] {k k' : ℕ} [NeZero k]
    [NeZero k'] (h : k = k') (f : Site k' → E) : ‖fun x : Site k ↦ f (x.cast h)‖ = ‖f‖ := by
  subst h
  rfl

variable {n m : ℕ}

/-! ### The operators at the trivial configuration -/

/-- At `U = 1` the transpose of the gradient of the fine lattice is the divergence. -/
theorem ofLp_adjoint_chainLevelGaugeAction_one
    (A : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))) :
    ((P.chainLevelGaugeAction n m 1 0).adjoint A).ofLp = bondDivergence (LieSpace lie) A.ofLp := by
  rw [P.chainLevelGaugeAction_one (Nat.zero_le _), adjoint_covariantDerivative,
    ofLp_covariantDivergence_one, pow_zero, inv_one, one_smul]

/-- **The fields `H₀ z` of the trivial minimiser are Landau minimisers** of the fine lattice of the
torus (`S-lem:gauge-parameter`; Core `thm:landau-operators`(iv)). -/
theorem isLandauMinimiser_constrainedMinimiser
    (z : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m (n + 1)))) :
    (P.chainScales n m).IsLandauMinimiser
      ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _) :
        n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k)
      (formCast (LieSpace lie) (P.chainScales n m).size_eq_nn.symm
        (constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
          (seqComp (P.chainLevelStep n m 1) (n + 1)) z).ofLp) := by
  have hS := P.isLandauGaugeSetting_one (m := m) (le_refl (n + 1))
  have ha := P.aseq_div_L_pow_pos (n + 1)
  have hb := inv_pos.2 (P.L_pow_pos (2 * (n + 1)))
  set a := constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
    (seqComp (P.chainLevelStep n m 1) (n + 1)) z with ha'
  have hcast : a.ofLp = formCast (LieSpace lie) (P.chainScales n m).size_eq_nn
      (formCast (LieSpace lie) (P.chainScales n m).size_eq_nn.symm a.ofLp) :=
    ((formCast (LieSpace lie) (P.chainScales n m).size_eq_nn).apply_symm_apply a.ofLp).symm
  refine .of_forall_inner (fun δ hδ ↦ ?_) fun l hl ↦ ?_
  · have h : ⟪(WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn δ) :
        LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m 0))),
          P.chainGaugeInvariantHessian n m 1 a⟫ = 0 :=
      hS.inner_apply_constrainedMinimiser_eq_zero ha hb z
        (P.chainAverageOne_toLp_formCast_eq_zero_iff.2 hδ)
    rw [P.chainGaugeInvariantHessian_one_eq_levelHessian,
      inner_levelHessian_one_eq_curvaturePairing] at h
    rwa [WithLp.ofLp_toLp, hcast, curvaturePairing_formCast, isSymm_curvaturePairing.eq] at h
  · have h := hS.inner_adjoint_constrainedMinimiser_eq_zero ha hb z
      (ω := WithLp.toLp 2 fun x ↦ l (x.cast (P.chainScales n m).size_eq_nn.symm)) (by
        rw [← P.chainAverageOne_toLp_formCast_eq_zero_iff, ← bondGradient_comp_cast] at hl
        convert hl using 2
        exact WithLp.ofLp_injective 2 (by
          rw [P.ofLp_chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, inv_one, one_smul]))
    rw [PiLp.inner_apply] at h
    simp only [P.ofLp_adjoint_chainLevelGaugeAction_one] at h
    rw [P.ofLp_chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, inv_one, one_smul,
      bondGradient_comp_cast (P.chainScales n m).size_eq_nn l] at h
    change ∑ x, inner ℝ _ (bondDivergence _ a.ofLp x) = 0 at h
    rw [hcast] at h
    simp only [bondDivergence_formCast (P.chainScales n m).size_eq_nn] at h
    rwa [← Site.sum_cast (P.chainScales n m).size_eq_nn.symm fun x ↦
      inner ℝ (bondDivergence _ (bondGradient _ l) x) (bondDivergence _
        (formCast _ (P.chainScales n m).size_eq_nn.symm a.ofLp) x)] at h

/-! ### The complex extensions -/

/-- The complex extension of the gradient of the fine lattice at `U = 1` is the gradient of the
complex functions. -/
theorem extendHom_chainLevelGaugeAction_one_apply (v : Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Site (P.levelSize n m 0))).extendHom (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (P.chainLevelGaugeAction n m 1 0) v = bondGradient 𝔤ᶜ v :=
  RealForm.piLp_extendHom_apply_of_comp _ 2 (fun g a ↦ by
    rw [P.ofLp_chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, inv_one, one_smul]
    exact funext fun b ↦ bondGradient_comp g _ b) v

/-- The complex extension of its transpose is the divergence of the complex fields. -/
theorem extendHom_adjoint_chainLevelGaugeAction_one_apply
    (v : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
      (P.chainLevelGaugeAction n m 1 0).adjoint v = bondDivergence 𝔤ᶜ v :=
  RealForm.piLp_extendHom_apply_of_comp _ 2 (fun g a ↦ by
    rw [P.ofLp_adjoint_chainLevelGaugeAction_one]
    exact funext fun b ↦ bondDivergence_comp g _ b) v

/-- The complex extension of the covariant derivative at `U = 1`, in the units of the level `j`. -/
theorem extendHom_levelUnitGaugeAction_one_apply (j : ℕ) (v : Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Site (P.levelSize n m 0))).extendHom (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (P.levelUnitGaugeAction n m 1 j) v = (L : ℝ) ^ j • bondGradient 𝔤ᶜ v :=
  RealForm.piLp_extendHom_apply_of_comp _ 2 (T := (L : ℝ) ^ j • bondGradient 𝔤ᶜ) (fun g a ↦ by
    rw [levelUnitGaugeAction, LinearMap.smul_apply, LinearMap.smul_apply, WithLp.ofLp_smul,
      P.ofLp_chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, inv_one, one_smul]
    funext b
    rw [Pi.smul_apply, bondGradient_comp g, ← map_smul]
    rfl) v

/-- The complex extension of the gauge parameter `φ = (DᵀD + P₀)⁻¹ Dᵀ` of the cosets at `U = 1`, in
the units of the level `j`. -/
theorem extendHom_cosetLevelGaugeParameter_one_apply
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) (j : ℕ)
    (Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
      (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j) Y =
        ((L : ℝ) ^ j)⁻¹ • (cellForm (Site (P.levelSize n m 0))).extend
          (P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ (bondDivergence 𝔤ᶜ Y) := by
  rw [cosetLevelGaugeParameter, ← LinearMap.smul_comp,
    RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))), RealForm.extendHom_self,
    RealForm.extend_smul, LinearMap.comp_apply, LinearMap.smul_apply,
    P.extendHom_adjoint_chainLevelGaugeAction_one_apply, Complex.coe_smul]

/-- The gradient of the gauge parameter of the cosets at `U = 1`: the units cancel. -/
theorem extendHom_levelUnitGaugeAction_comp_cosetLevelGaugeParameter_one_apply
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) (j : ℕ)
    (Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
      (cellForm (Fin 4 × Site (P.levelSize n m 0)))
      (P.levelUnitGaugeAction n m 1 j ∘ₗ
        P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j) Y =
        bondGradient 𝔤ᶜ ((cellForm (Site (P.levelSize n m 0))).extend
          (P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ (bondDivergence 𝔤ᶜ Y)) := by
  rw [RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))), LinearMap.comp_apply,
    P.extendHom_cosetLevelGaugeParameter_one_apply, P.extendHom_levelUnitGaugeAction_one_apply,
    map_smul, smul_inv_smul₀ (P.L_pow_pos j).ne']

/-- The complex extension of the composite `Q̃` of the steps is `L^{2(n+1)}` times the average
`Q_{n+1}` of the torus. -/
theorem extendHom_seqComp_chainLevelStep_one_apply
    (v : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (seqComp (P.chainLevelStep n m 1) (n + 1)) v =
      ((L : ℝ) ^ (n + 1)) ^ 2 • formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
        ((P.chainScales n m).levelAverage 𝔤ᶜ (n + 1)
          ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _))
          (formCast 𝔤ᶜ (P.chainScales n m).size_eq_nn.symm v)) := by
  refine RealForm.piLp_extendHom_apply_of_comp _ 2
    (T := ((L : ℝ) ^ (n + 1)) ^ 2 •
      (formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))).toLinearMap ∘ₗ
        (P.chainScales n m).levelAverage 𝔤ᶜ (n + 1)
          ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)) ∘ₗ
          (formCast 𝔤ᶜ (P.chainScales n m).size_eq_nn.symm).toLinearMap) (fun g a ↦ ?_) v
  have h := P.chainAverageOne_toLp_formCast n m
    (formCast _ (P.chainScales n m).size_eq_nn.symm a.ofLp)
  rw [show WithLp.toLp 2 (formCast _ (P.chainScales n m).size_eq_nn
      (formCast _ (P.chainScales n m).size_eq_nn.symm a.ofLp)) = a from
    WithLp.ofLp_injective 2
      ((formCast _ (P.chainScales n m).size_eq_nn).apply_symm_apply a.ofLp)] at h
  change P.chainAverageOne n m a = _ at h
  change _ = fun x ↦ g ((P.chainAverageOne n m a).ofLp x)
  rw [h]
  funext b
  have h' := congrFun ((P.chainScales n m).comp_levelAverage g
    ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _))
    (formCast _ (P.chainScales n m).size_eq_nn.symm a.ofLp))
    (b.1, b.2.cast (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl)).symm)
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.smul_apply,
    formCast_apply, WithLp.ofLp_smul, map_smul, chainScales_L, Nat.cast_pow, pow_mul',
    Function.comp_apply] at h' ⊢
  rw [h']
  rfl

/-- The complex extension of the minimiser is a Landau minimiser. -/
theorem isLandauMinimiser_extendHom_constrainedMinimiser
    (v : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ) :
    (P.chainScales n m).IsLandauMinimiser
      ((P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _) :
        n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k)
      (formCast 𝔤ᶜ (P.chainScales n m).size_eq_nn.symm
        ((cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
            (seqComp (P.chainLevelStep n m 1) (n + 1))) v)) := by
  obtain ⟨⟨x, y⟩, rfl⟩ :=
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).equiv.surjective v
  rw [RealForm.extendHom_equiv, RealForm.equiv_apply, map_add]
  have h (x) (g : LieSpace lie →ₗ[ℝ] 𝔤ᶜ) :=
    (P.isLandauMinimiser_constrainedMinimiser (n := n) (m := m) x).map g
  convert (h x (LieSpace.realForm lie).incl).add (h y (Complex.I • (LieSpace.realForm lie).incl))
    using 2 <;>
  · funext b
    simp only [formCast_apply, Pi.smul_apply, RealForm.piLp_incl_apply, LinearMap.smul_apply]

/-- Off the coset `ℤp`, the ghost operator `DᵀD + P₀` of the cosets is `DᵀD`: the complex extension
of `(DᵀD + P₀)⁻¹` solves the normal equation. -/
theorem bondDivergence_bondGradient_extend_ringInverse_chainCosetGhostOperator_one
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {v : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hv : (cellForm (Site (P.levelSize n m 0))).extend
        (P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1)⁻¹ʳ v ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    bondDivergence 𝔤ᶜ (bondGradient 𝔤ᶜ ((cellForm (Site (P.levelSize n m 0))).extend
      (P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1)⁻¹ʳ v)) = v := by
  set A := P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1 with hA
  set e := cellForm (Site (P.levelSize n m 0))
  set u := e.extend A⁻¹ʳ v
  have hu : e.extend A u = v := by
    rw [← LinearMap.comp_apply, ← RealForm.extend_comp, ← Module.End.mul_eq_comp,
      Ring.mul_inverse_cancel _ (P.isUnit_chainCosetGhostOperator_one _ _), Module.End.one_eq_id,
      RealForm.extend_id, LinearMap.id_apply]
  have h₀ : e.extend ((P.levelSiteRep n m (AddMonoidHom.id _) 0).realBlochProj (planeWave q₀)
      ((planeWave q₀).blochPair 0)) u = 0 := by
    have hc := isComplexification_siteTranslationRep
      ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
    obtain ⟨w, hw⟩ := (mem_isotypic_translation_iff_exists_blochWave
      (P.towerChart n m 0 (Nat.zero_le _)) _).1 hv
    rw [← hw, (hc.isIntertwiningMap_extend
      (isIntertwiningMap_realBlochProj _ _ _)).apply_blochWave
        (c' := P.towerChart n m 0 (Nat.zero_le _)),
      blochFibre_extend_realBlochProj_blochPair_zero _ hc hq, LinearMap.zero_apply, map_zero]
  rw [← P.extendHom_chainLevelGaugeAction_one_apply,
    ← P.extendHom_adjoint_chainLevelGaugeAction_one_apply, ← LinearMap.comp_apply,
    ← RealForm.extendHom_comp, RealForm.extendHom_self]
  conv_rhs => rw [← hu]
  have hD : A = (P.chainLevelGaugeAction n m 1 0).adjoint ∘ₗ P.chainLevelGaugeAction n m 1 0 +
      (P.levelSiteRep n m (AddMonoidHom.id _) 0).realBlochProj (planeWave q₀)
        ((planeWave q₀).blochPair 0) := by
    rw [hA, chainCosetGhostOperator, cosetGhostOperator, P.towerConfig_one,
      P.chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, Complex.ofReal_one]
  rw [hD, RealForm.extend_add, LinearMap.add_apply, h₀, add_zero]

/-- The ghost operator of the cosets at `U = 1` commutes with the translations of the top
lattice. -/
theorem isIntertwiningMap_chainCosetGhostOperator_one
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) :
    (P.levelSiteRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1) :=
  isIntertwiningMap_cosetGhostOperator _ _ fun y ↦ by
    rw [P.towerConfig_one]
    rfl

/-- The inverse of the ghost operator of the cosets at `U = 1` maps the functions which transform
by a character of the top lattice to functions of the same kind. -/
theorem extend_ringInverse_chainCosetGhostOperator_one_mem_isotypic
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {v : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hv : v ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic χ) :
    (cellForm (Site (P.levelSize n m 0))).extend
        (P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ v ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic χ :=
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  mapsTo_isotypic (hs.isIntertwiningMap_extend
    (P.isIntertwiningMap_chainCosetGhostOperator_one ψ₀).ringInverse) χ hv

/-- The gauge parameter `(DᵀD + P₀)⁻¹ Dᵀ Y` of a field `Y` which transforms by a character of the
top lattice transforms by the same character. -/
theorem extend_ringInverse_bondDivergence_mem_isotypic
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ) :
    (cellForm (Site (P.levelSize n m 0))).extend
        (P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ (bondDivergence 𝔤ᶜ Y) ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic χ := by
  rw [← P.extendHom_adjoint_chainLevelGaugeAction_one_apply]
  exact P.extend_ringInverse_chainCosetGhostOperator_one_mem_isotypic ψ₀
    (mapsTo_isotypic (P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one
      (Nat.zero_le _)) χ hY)

/-- The minimiser `H₀ B` of a field `B` of the top lattice which transforms by a character of the
top lattice transforms by the same character. -/
theorem extendHom_constrainedMinimiser_mem_isotypic
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {B : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ}
    (hB : B ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic χ) :
    (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
          (seqComp (P.chainLevelStep n m 1) (n + 1))) B ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic χ := by
  have hb (j : ℕ) := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) lie
  have hH : (P.levelBondRep n m (AddMonoidHom.id _) (n + 1)).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
        (seqComp (P.chainLevelStep n m 1) (n + 1))) :=
    ((hb 0).isIntertwiningMap_extend_iff.1
      (P.isIntertwiningMap_translation_extend_levelDeltaAOne le_rfl)).constrainedMinimiser
      (P.isIntertwiningMap_seqComp_chainLevelStep_one le_rfl) isUnitary_bondTranslationRep
      isUnitary_bondTranslationRep
  exact mapsTo_isotypic ((hb (n + 1)).isIntertwiningMap_extendHom (hb 0) hH) χ hB

/-- **The gauge parameter of the trivial minimiser is bounded in the supremum norm, with its
gradient, uniformly in the level and the torus** (Supplement `S-lem:gauge-parameter`), in the
operators of `S-eq:top-expansion` at `U = 1` and in the units of the top lattice: for a momentum
`p'` off the coset `ℤp` and a transverse amplitude `z`, the field `A = H₁ (z e^{ip'·y})`
(`levelLandauMinimiser`) and its gauge parameter `φ = (DᵀD + P₀)⁻¹ Dᵀ A`
(`cosetLevelGaugeParameter`) satisfy `L^{2(n+1)} (‖φ‖_∞ + ‖Dφ‖_∞) ≤ C |z|`.  The constant `C` is
that of the torus (`Scales.gaugeParameterBound`), which does not depend on the group or the setting
either. -/
theorem norm_extendHom_gaugeParameter_le
    {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))} (hq : q ∉ AddSubgroup.zmultiples q₀)
    {z : Fin 4 → 𝔤ᶜ} (hz : ∑ μ, conj (d1sym (momentum q) μ) • z μ = 0) :
    ((L : ℝ) ^ (n + 1)) ^ 2 *
      (‖(cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1) ∘ₗ
          P.levelLandauMinimiser n m 1 (n + 1))
        (formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
          fun b ↦ planeWave q b.2 • z b.1)‖ +
      ‖(cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((P.levelUnitGaugeAction n m 1 (n + 1) ∘ₗ
          P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) ∘ₗ
            P.levelLandauMinimiser n m 1 (n + 1))
        (formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
          fun b ↦ planeWave q b.2 • z b.1)‖) ≤
      Scales.gaugeParameterBound * √(∑ μ, ‖z μ‖ ^ 2) := by
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.le_chainScales_k m le_rfl).trans (Nat.le_add_left _ _)
  have hL : (0 : ℝ) < ((L : ℝ) ^ (n + 1)) ^ 2 := by
    rw [← pow_mul]
    exact P.L_pow_pos _
  set B : Fin 4 × Site (P.levelSize n m (n + 1)) → 𝔤ᶜ :=
    formCast 𝔤ᶜ (Scales.cellNum_eq_nn (P.le_chainScales_k m le_rfl))
      fun b ↦ planeWave q b.2 • z b.1 with hB
  set H := constrainedMinimiser (P.levelDeltaAOne n m (n + 1))
    (seqComp (P.chainLevelStep n m 1) (n + 1)) with hH
  set a := (cellForm (Fin 4 × Site (P.levelSize n m (n + 1)))).extendHom
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) H B with ha
  set A := P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1 with hA
  set φ := (cellForm (Site (P.levelSize n m 0))).extend A⁻¹ʳ (bondDivergence 𝔤ᶜ a) with hφ
  rw [levelLandauMinimiser_one, ← hH,
    RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0))),
    RealForm.extendHom_comp (e' := cellForm (Fin 4 × Site (P.levelSize n m 0))),
    LinearMap.comp_apply, LinearMap.comp_apply, ← ha,
    P.extendHom_levelUnitGaugeAction_comp_cosetLevelGaugeParameter_one_apply,
    P.extendHom_cosetLevelGaugeParameter_one_apply, ← hA, ← hφ, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (P.L_pow_pos (n + 1)).le)]
  -- the field is a plane wave of the momentum `q`
  have hφmem : φ ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic (planeWave q) := by
    have hB' : B ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m (n + 1)))).isotypic (planeWave q) := by
      have := mapsTo_isotypic (P.isIntertwiningMap_translation_complexTopFieldCast n m)
        (planeWave q) (x := fun b ↦ planeWave q b.2 • z b.1) fun g ↦ funext fun b ↦ by
          simp only [translation_apply, AddAction.prodSnd_vadd, vadd_eq_add, toAdd_ofAdd,
            AddChar.map_add_eq_mul, Pi.smul_apply, mul_smul]
      rwa [P.extendHom_topFieldCast] at this
    exact P.extend_ringInverse_bondDivergence_mem_isotypic (planeWave q₀)
      (P.extendHom_constrainedMinimiser_mem_isotypic hB')
  have hQ : (P.chainScales n m).levelAverage 𝔤ᶜ (n + 1) hk
      (formCast 𝔤ᶜ (P.chainScales n m).size_eq_nn.symm a) =
        fun b ↦ planeWave q b.2 • ((((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • z b.1) := by
    have h₁ := P.extendHom_seqComp_chainLevelStep_one_apply a
    rw [ha, ← LinearMap.comp_apply, ← RealForm.extendHom_comp, hH,
      IsPositive.comp_constrainedMinimiser (P.isPositive_levelDeltaAOne le_rfl)
        (P.isUnit_levelDeltaAOne le_rfl) (P.surjective_seqComp_chainLevelStep_one m le_rfl),
      RealForm.extendHom_self, RealForm.extend_id, LinearMap.id_apply, ← hH, ← ha, hB,
      ← map_smul] at h₁
    funext b
    rw [smul_comm, congrFun (LinearEquiv.injective _ h₁) b, Pi.smul_apply,
      inv_smul_smul₀ hL.ne']
  have hq0 : q ≠ 0 := fun h0 ↦ hq (h0 ▸ zero_mem _)
  have key := (P.chainScales n m).norm_gaugeParameter_le hk hq0
    (z := fun μ ↦ (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • z μ) (by
      simp only [smul_comm _ (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹, ← smul_sum, hz, smul_zero])
    (P.isLandauMinimiser_extendHom_constrainedMinimiser B) hQ
    (φ := fun x ↦ φ (x.cast (P.chainScales n m).size_eq_nn)) (by
      rw [bondGradient_comp_cast (P.chainScales n m).size_eq_nn.symm]
      funext x
      rw [bondDivergence_formCast, bondDivergence_formCast,
        P.bondDivergence_bondGradient_extend_ringInverse_chainCosetGhostOperator_one hq hφmem]) (by
      rw [← Site.sum_cast (P.chainScales n m).size_eq_nn φ]
      exact sum_eq_zero_of_mem_isotypic (fun h0 ↦ hq0 (planeWave_injective (by
        rw [h0]; ext; simp))) hφmem)
  rw [bondGradient_comp_cast (P.chainScales n m).size_eq_nn.symm, norm_formCast,
    norm_comp_cast (P.chainScales n m).size_eq_nn] at key
  have hs : √(∑ μ, ‖(((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • z μ‖ ^ 2) =
      (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ * √(∑ μ, ‖z μ‖ ^ 2) := by
    simp only [norm_smul, mul_pow, ← mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_of_nonneg
      (inv_nonneg.2 hL.le)]
  rw [hs, mul_left_comm, le_inv_mul_iff₀ hL, chainScales_L, Nat.cast_pow] at key
  exact key

end CoreLean.WilsonLoop.ZeroCouplingSetting
