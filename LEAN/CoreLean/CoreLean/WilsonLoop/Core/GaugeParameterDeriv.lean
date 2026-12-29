module

public import CoreLean.WilsonLoop.Core.ComplexDerivNormalInverse
public import CoreLean.WilsonLoop.Core.GaugeParameterMultiplier
public import CoreLean.WilsonLoop.Core.LevelFeynmanVertexFamilies
public import CoreLean.WilsonLoop.Core.TopTransverseMinimiser
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormalEquationBound

/-!
# The derivative of the gauge parameter of the cosets on the Bloch fields

In the units of the top lattice the gauge parameter of the cosets is `φ(U) = (DᵀD + r²P₀)⁻¹ Dᵀ`,
`D = D_U` (`cosetLevelGaugeParameter_eq`), and `P₀` does not depend on `U`.  Along a family `U(x)`
with `U(0) = 1` its derivative at a complex field `z` is
`φ̃₁[z] A = (DᵀD + r²P₀)⁻¹ ((D̃₁[z̄])^* (A - Dφ A)) - φ (D̃₁[z] φ A)`.
For a Bloch field `A` at the momentum `q` and a field `z` at the momentum `p ∈ ℤq₀` the sources
have the momentum `p' = p + q` off `ℤq₀`, where `DᵀD + r²P₀` is `DᵀD` and
`‖u‖ ≤ (π/2) d(p')⁻¹ ‖Du‖` (Poincaré).  So a bound `δ` of `D̃₁[z]` and `D̃₁[z̄]` gives, `d = d(p')`,

* `‖φ̃₁[z] A‖ ≤ (π²/4) δ (d⁻² ‖A‖ + d⁻¹ ‖φ A‖)`
  (`ZeroCouplingSetting.norm_complexDerivMap_cosetLevelGaugeParameter_le`);
* `‖D φ̃₁[z] A‖ ≤ (π/2) δ (d⁻¹ ‖A‖ + ‖φ A‖)`
  (`ZeroCouplingSetting.norm_levelUnitGaugeAction_complexDerivMap_cosetLevelGaugeParameter_le`).

## References

* Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"; `S-eq:hessian-difference`.
-/

@[expose] public section

open LinearMap Representation
open scoped Ring

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped LieSpace TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace

local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

local notation "𝔤ᶜ" => G.lieCSubmodule lie

/-! ### The normal equation in the units of a level -/

/-- The ghost operator of the cosets in the units of the level `j`: `DᵀD + L^{2j} P₀` for `D` in
these units. -/
theorem levelUnitGaugeAction_adjoint_comp_self_add
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    (P.levelUnitGaugeAction n m U j).adjoint ∘ₗ P.levelUnitGaugeAction n m U j +
        ((L : ℝ) ^ j) ^ 2 • (P.levelSiteRep n m (AddMonoidHom.id _) 0).realBlochProj ψ₀
          (ψ₀.blochPair 0) =
      ((L : ℝ) ^ j) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ U := by
  rw [levelUnitGaugeAction, chainCosetGhostOperator, cosetGhostOperator,
    ← P.chainLevelGaugeAction_zero, map_smulₛₗ, smul_add, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul, sq]
  rfl

/-- **The gauge parameter of the cosets solves the normal equation of `D`** in the units of the
level `j`: `φ(U) = (L^{2j} (D₁ᵀD₁ + P₀))⁻¹ Dᵀ` for `D = L^j D₁` in these units
(`levelUnitGaugeAction_adjoint_comp_self_add`). -/
theorem cosetLevelGaugeParameter_eq
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ)
    (U : Config N (P.chainScales n m).size) (j : ℕ) :
    P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ U j =
      (((L : ℝ) ^ j) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ U)⁻¹ʳ ∘ₗ
        (P.levelUnitGaugeAction n m U j).adjoint := by
  have hL : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  rw [cosetLevelGaugeParameter, Ring.inverse_smul (pow_ne_zero 2 hL), levelUnitGaugeAction,
    map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  congr 1
  change _ = _ * (L : ℝ) ^ j
  field_simp

/-! ### The normal equation at `U = 1` on the Bloch fields -/

section One

variable (n m) in
/-- `φ = (DᵀD + L^{2j}P₀)⁻¹ Dᵀ` on the complex fields. -/
theorem extendHom_cosetLevelGaugeParameter_one_apply_adjoint
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) (j : ℕ)
    (Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j) Y =
      (cellForm (Site (P.levelSize n m 0))).extend
        (((L : ℝ) ^ j) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ
        ((cellForm (Site (P.levelSize n m 0))).adjoint
          (cellForm (Fin 4 × Site (P.levelSize n m 0)))
          ((cellForm (Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)) Y) := by
  rw [P.cosetLevelGaugeParameter_eq,
    RealForm.extendHom_comp (e' := cellForm (Site (P.levelSize n m 0))), RealForm.extendHom_self,
    RealForm.adjoint_extendHom, LinearMap.comp_apply]

variable {q₀ q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- The transpose of `D` at `U = 1` on the complex fields, in the units of the level `j`. -/
theorem adjoint_extendHom_levelUnitGaugeAction_one_apply (j : ℕ)
    (Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    (cellForm (Site (P.levelSize n m 0))).adjoint (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)) Y =
      (L : ℝ) ^ j • bondDivergence 𝔤ᶜ Y := by
  rw [RealForm.adjoint_extendHom, levelUnitGaugeAction, map_smulₛₗ,
    ← P.extendHom_adjoint_chainLevelGaugeAction_one_apply]
  exact congrArg (fun T : _ →ₗ[ℂ] _ ↦ T Y)
    (map_smul ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
      (cellForm (Site (P.levelSize n m 0)))) ((L : ℝ) ^ j) _)

/-- The transpose of `D` at `U = 1` maps Bloch fields to Bloch fields. -/
theorem adjoint_extendHom_levelUnitGaugeAction_one_mem_isotypic (j : ℕ)
    {χ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ}
    {Y : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hY : Y ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic χ) :
    (cellForm (Site (P.levelSize n m 0))).adjoint (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)) Y ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic χ := by
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  rw [RealForm.adjoint_extendHom]
  exact mapsTo_isotypic (hb.isIntertwiningMap_extendHom hs
    ((P.isIntertwiningMap_levelUnitGaugeAction_one j).adjoint isUnitary_siteTranslationRep
      isUnitary_bondTranslationRep)) χ hY

/-- **Off the coset `ℤq₀` the ghost operator is `DᵀD`**, in the units of the level `j`: the solution
`u = (DᵀD + L^{2j}P₀)⁻¹ w` at a Bloch field `w` solves `DᵀD u = w`. -/
theorem adjoint_levelUnitGaugeAction_extend_ringInverse (hq : q ∉ AddSubgroup.zmultiples q₀)
    {w : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hw : w ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic (planeWave q)) (j : ℕ) :
    (cellForm (Site (P.levelSize n m 0))).adjoint (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j))
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)
          ((cellForm (Site (P.levelSize n m 0))).extend
            (((L : ℝ) ^ j) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _)
              (planeWave q₀) 1)⁻¹ʳ w)) = w := by
  have hL : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  have h := P.bondDivergence_bondGradient_extend_ringInverse_chainCosetGhostOperator_one hq
    (P.extend_ringInverse_chainCosetGhostOperator_one_mem_isotypic (planeWave q₀) hw)
  rw [P.adjoint_extendHom_levelUnitGaugeAction_one_apply,
    P.extendHom_levelUnitGaugeAction_one_apply, Ring.inverse_smul (pow_ne_zero 2 hL),
    RealForm.extend_smul, LinearMap.smul_apply, Complex.coe_smul, map_smul, map_smul, map_smul, h,
    smul_smul, smul_smul, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hL), one_smul]

/-- **The Poincaré inequality of the solution** `u = (DᵀD + r²P₀)⁻¹ w` at a Bloch field `w` at a
momentum `q` off the coset `ℤq₀`, in the units of the top lattice: `‖u‖ ≤ (π/2) d(q)⁻¹ ‖Du‖`,
since `u` is the gauge parameter of `Du` (`norm_toWithInner_gaugeParameter_le`). -/
theorem norm_extend_ringInverse_le_levelUnitGaugeAction (hq : q ∉ AddSubgroup.zmultiples q₀)
    {w : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hw : w ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
        ((cellForm (Site (P.levelSize n m 0))).extend
          (((L : ℝ) ^ (n + 1)) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _)
            (planeWave q₀) 1)⁻¹ʳ w)‖ ≤
      Real.pi / 2 * (momentumDist (torusMomentum q))⁻¹ *
        ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
          ((cellForm (Site (P.levelSize n m 0))).extendHom
            (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 (n + 1))
            ((cellForm (Site (P.levelSize n m 0))).extend
              (((L : ℝ) ^ (n + 1)) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _)
                (planeWave q₀) 1)⁻¹ʳ w))‖ := by
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hu : (cellForm (Site (P.levelSize n m 0))).extend (((L : ℝ) ^ (n + 1)) ^ 2 •
      P.chainCosetGhostOperator n m (AddMonoidHom.id _) (planeWave q₀) 1)⁻¹ʳ w ∈
        (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
          (Site (P.levelSize n m 0))).isotypic (planeWave q) :=
    mapsTo_isotypic (hs.isIntertwiningMap_extend
      ((P.isIntertwiningMap_chainCosetGhostOperator_one _).smul _).ringInverse) _ hw
  have h := P.norm_toWithInner_gaugeParameter_le hq (mapsTo_isotypic
    (hs.isIntertwiningMap_extendHom hb (P.isIntertwiningMap_levelUnitGaugeAction_one (n + 1)))
      _ hu)
  rw [P.extendHom_cosetLevelGaugeParameter_one_apply_adjoint,
    P.adjoint_levelUnitGaugeAction_extend_ringInverse hq hw] at h
  exact h

/-- **The energy bound of the solution** `u = (DᵀD + r²P₀)⁻¹ w` at a Bloch field `w` at a momentum
`q` off the coset `ℤq₀`, in the units of the top lattice: `‖Du‖ ≤ (π/2) d(q)⁻¹ ‖w‖`. -/
theorem norm_levelUnitGaugeAction_extend_ringInverse_le (hq : q ∉ AddSubgroup.zmultiples q₀)
    {w : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hw : w ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 (n + 1))
          ((cellForm (Site (P.levelSize n m 0))).extend
            (((L : ℝ) ^ (n + 1)) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _)
              (planeWave q₀) 1)⁻¹ʳ w))‖ ≤
      Real.pi / 2 * (momentumDist (torusMomentum q))⁻¹ *
        ‖(cellForm (Site (P.levelSize n m 0))).toWithInner w‖ :=
  RealForm.norm_toWithInner_apply_le_of_adjoint_apply_eq _ _
    (P.adjoint_levelUnitGaugeAction_extend_ringInverse hq hw _)
    (P.norm_extend_ringInverse_le_levelUnitGaugeAction hq hw)

/-- **The projection off the gradients does not increase the norm** of a Bloch field `A` at a
momentum `q` off the coset `ℤq₀`: `‖A - Dφ A‖ ≤ ‖A‖`. -/
theorem norm_sub_levelUnitGaugeAction_gaugeParameter_le (hq : q ∉ AddSubgroup.zmultiples q₀)
    {A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hA : A ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) (j : ℕ) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
        (A - (cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Site (P.levelSize n m 0)))
            (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 j) A))‖ ≤
      ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner A‖ := by
  refine RealForm.norm_toWithInner_sub_apply_le_of_adjoint_apply_eq
    (cellForm (Site (P.levelSize n m 0))) (cellForm (Fin 4 × Site (P.levelSize n m 0))) ?_
  rw [P.extendHom_cosetLevelGaugeParameter_one_apply_adjoint]
  exact P.adjoint_levelUnitGaugeAction_extend_ringInverse hq
    (P.adjoint_extendHom_levelUnitGaugeAction_one_mem_isotypic j hA) j

end One

/-! ### The derivative -/

section Deriv

variable {Z Vz : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz]
  (ez : RealForm Z Vz) {U : Z → Config N (P.chainScales n m).size}

/-- **The derivative of the gauge parameter of the cosets** along a family `U(x)` with `U(0) = 1`,
in the units of the level `j`:
`φ̃₁[z] A = (DᵀD + L^{2j}P₀)⁻¹ ((D̃₁[z̄])^* (A - Dφ A)) - φ (D̃₁[z] φ A)`. -/
theorem complexDerivMap_cosetLevelGaugeParameter
    (ψ₀ : AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ) (hU : U 0 = 1) (j : ℕ)
    (hD : DifferentiableAt ℝ
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) j)) 0)
    (z : Vz) (A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ) :
    complexDerivMap ez (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (cellForm (Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ (U x) j)) z A =
      (cellForm (Site (P.levelSize n m 0))).extend
          (((L : ℝ) ^ j) ^ 2 • P.chainCosetGhostOperator n m (AddMonoidHom.id _) ψ₀ 1)⁻¹ʳ
          ((cellForm (Site (P.levelSize n m 0))).adjoint
            (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
              (cellForm (Fin 4 × Site (P.levelSize n m 0)))
              (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) j))
              (ez.conjₛₗ z))
            (A - (cellForm (Site (P.levelSize n m 0))).extendHom
              (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 j)
              ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
                (cellForm (Site (P.levelSize n m 0)))
                (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j) A))) -
        (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m 0)))
          (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j)
          (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
            (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) j)) z
            ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
              (cellForm (Site (P.levelSize n m 0)))
              (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ 1 j) A)) := by
  have h := complexDerivMap_ringInverse_comp_adjoint ez (cellForm (Site (P.levelSize n m 0)))
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) hD
    (((L : ℝ) ^ j) ^ 2 • (P.levelSiteRep n m (AddMonoidHom.id _) 0).realBlochProj ψ₀
      (ψ₀.blochPair 0))
    (φ := fun x ↦ P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) ψ₀ (U x) j)
    (fun x ↦ by
      rw [P.levelUnitGaugeAction_adjoint_comp_self_add, P.cosetLevelGaugeParameter_eq])
    (by
      rw [P.levelUnitGaugeAction_adjoint_comp_self_add, hU]
      exact (P.isUnit_chainCosetGhostOperator_one _ _).smul
        (Units.mk0 (((L : ℝ) ^ j) ^ 2) (pow_pos (P.L_pow_pos j) 2).ne')) z A
  rw [P.levelUnitGaugeAction_adjoint_comp_self_add, hU] at h
  with_reducible exact h

/-! ### The bounds on the Bloch fields -/

private theorem bound_le {δ d a f : ℝ} (hδ₀ : 0 ≤ δ) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    Real.pi / 2 * d * (Real.pi / 2 * d * (δ * a)) + Real.pi / 2 * d * (δ * f) ≤
      Real.pi ^ 2 / 4 * δ * (d ^ 2 * a + d * f) := by
  have h : Real.pi / 2 * (d * δ * f) ≤ Real.pi ^ 2 / 4 * (d * δ * f) :=
    mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (by positivity)
  linear_combination h

private theorem bound_le' {δ d a f : ℝ} (hδ₀ : 0 ≤ δ) (hf : 0 ≤ f) :
    Real.pi / 2 * d * (δ * a) + δ * f ≤ Real.pi / 2 * δ * (d * a + f) := by
  have h : 1 * (δ * f) ≤ Real.pi / 2 * (δ * f) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
  linear_combination h

section Bounds

variable [FiniteDimensional ℝ Z]
  {ζ : Representation ℝ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) Z}
  {ζ₁ : Representation ℂ (Multiplicative (Site ((P.chainScales n m).cellNum (n + 1)))) Vz}
  {p q : Site ((P.chainScales n m).cellNum (n + 1))}

/-- The gauge parameter at `U = 1` maps Bloch fields to Bloch functions. -/
private theorem extendHom_cosetLevelGaugeParameter_one_mem_isotypic
    (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))
    {A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hA : A ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom (cellForm (Site (P.levelSize n m 0)))
        (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) A ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic (planeWave q) :=
  mapsTo_isotypic ((isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie).isIntertwiningMap_extendHom
      (isComplexification_siteTranslationRep
        ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie)
      (P.isIntertwiningMap_cosetLevelGaugeParameter_one q₀ (n + 1))) _ hA

/-- `D̃₁[z]` at a Bloch field `z` shifts the momentum of the functions. -/
private theorem complexDerivMap_levelUnitGaugeAction_mem_isotypic
    (hζ : ez.IsComplexification ζ ζ₁)
    (hcov : ζ.IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    {z : Vz} (hz : z ∈ ζ₁.isotypic (planeWave p)) {v : Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hv : v ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) z v ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave (p + q)) := by
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  rw [planeWave_add]
  exact (isTwistedIntertwiningMap_complexDerivMap hζ hs hb hcov hz).mapsTo_isotypic _ hv

/-- The source `(D̃₁[z̄])^* (A - Dφ A)` of the derivative is a Bloch function at the momentum
`p + q`. -/
private theorem adjoint_complexDerivMap_levelUnitGaugeAction_mem_isotypic
    (hζ : ez.IsComplexification ζ ζ₁)
    (hcov : ζ.IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    {z : Vz} (hz : z ∈ ζ₁.isotypic (planeWave p))
    (q₀ : Site ((P.chainScales n m).cellNum (n + 1)))
    {A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hA : A ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    (cellForm (Site (P.levelSize n m 0))).adjoint (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
          (cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1)))
          (ez.conjₛₗ z))
        (A - (cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 (n + 1))
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Site (P.levelSize n m 0)))
            (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) A)) ∈
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).isotypic (planeWave (p + q)) := by
  have hs := isComplexification_siteTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hb := isComplexification_bondTranslationRep
    ((P.towerTranslationHom n m 0).comp (AddMonoidHom.id _)) lie
  have hT := isTwistedIntertwiningMap_complexDerivMap hζ hb hs
    (hcov.adjoint isUnitary_siteTranslationRep isUnitary_bondTranslationRep) hz
  rw [complexDerivMap_adjoint, RealForm.conjAdjoint_apply] at hT
  rw [planeWave_add]
  exact hT.mapsTo_isotypic _ (Submodule.sub_mem _ hA (mapsTo_isotypic
    (hs.isIntertwiningMap_extendHom hb (P.isIntertwiningMap_levelUnitGaugeAction_one (n + 1))) _
      (P.extendHom_cosetLevelGaugeParameter_one_mem_isotypic q₀ hA)))

variable {q₀ : Site ((P.chainScales n m).cellNum (n + 1))}

/-- **The derivative of the gauge parameter of the cosets on the Bloch fields** (Supplement
`S-prop:top-level` (c), "First order in `J` and in `U`"), in the units of the top lattice: for a
Bloch field `A` at a momentum `q` off `ℤq₀`, a field `z` at a momentum `p ∈ ℤq₀` and a bound `δ` of
`D̃₁` at `z` and `z̄`, with `d = d(p + q)`,
`‖φ̃₁[z] A‖ ≤ (π²/4) δ (d⁻² ‖A‖ + d⁻¹ ‖φ A‖)`. -/
theorem norm_complexDerivMap_cosetLevelGaugeParameter_le (hU : U 0 = 1)
    (hD : DifferentiableAt ℝ
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    (hζ : ez.IsComplexification ζ ζ₁)
    (hcov : ζ.IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀) {z : Vz}
    (hz : z ∈ ζ₁.isotypic (planeWave p)) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ v, ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) z v)‖ ≤
          δ * ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖)
    (hδ' : ∀ v, ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1)))
        (ez.conjₛₗ z) v)‖ ≤ δ * ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖)
    {A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hA : A ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
        (complexDerivMap ez (cellForm (Fin 4 × Site (P.levelSize n m 0)))
          (cellForm (Site (P.levelSize n m 0)))
          (fun x ↦ LinearMap.toContinuousLinearMap
            (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) (U x) (n + 1)))
          z A)‖ ≤
      Real.pi ^ 2 / 4 * δ * ((momentumDist (torusMomentum (p + q)))⁻¹ ^ 2 *
          ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner A‖ +
        (momentumDist (torusMomentum (p + q)))⁻¹ *
          ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
            ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
              (cellForm (Site (P.levelSize n m 0)))
              (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1))
              A)‖) := by
  have hpq : p + q ∉ AddSubgroup.zmultiples q₀ := fun h ↦
    hq ((AddSubgroup.add_mem_cancel_left _ hp).1 h)
  have hw := P.adjoint_complexDerivMap_levelUnitGaugeAction_mem_isotypic ez hζ hcov hz q₀ hA
  have hY := P.complexDerivMap_levelUnitGaugeAction_mem_isotypic ez hζ hcov hz
    (P.extendHom_cosetLevelGaugeParameter_one_mem_isotypic q₀ hA)
  have hwn := (RealForm.norm_toWithInner_adjoint_apply_le _ _ hδ₀ hδ' _).trans
    (mul_le_mul_of_nonneg_left
      (P.norm_sub_levelUnitGaugeAction_gaugeParameter_le hq hA (n + 1)) hδ₀)
  have hc : 0 ≤ Real.pi / 2 * (momentumDist (torusMomentum (p + q)))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (momentumDist_nonneg _))
  have hu := (P.norm_extend_ringInverse_le_levelUnitGaugeAction hpq hw).trans
    (mul_le_mul_of_nonneg_left (P.norm_levelUnitGaugeAction_extend_ringInverse_le hpq hw) hc)
  have hφY := P.norm_toWithInner_gaugeParameter_le hpq hY
  rw [P.complexDerivMap_cosetLevelGaugeParameter ez (planeWave q₀) hU (n + 1) hD, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hu hφY).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwn hc) hc)
    (mul_le_mul_of_nonneg_left (hδ _) hc)).trans ?_
  exact bound_le hδ₀ (inv_nonneg.2 (momentumDist_nonneg _)) (norm_nonneg _)

/-- **The gradient of the derivative of the gauge parameter of the cosets on the Bloch fields**
(Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"), under the hypotheses of
`norm_complexDerivMap_cosetLevelGaugeParameter_le`: `‖D φ̃₁[z] A‖ ≤ (π/2) δ (d⁻¹ ‖A‖ + ‖φ A‖)`. -/
theorem norm_levelUnitGaugeAction_complexDerivMap_cosetLevelGaugeParameter_le (hU : U 0 = 1)
    (hD : DifferentiableAt ℝ
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    (hζ : ez.IsComplexification ζ ζ₁)
    (hcov : ζ.IsCovariantNear (P.levelSiteRep n m (AddMonoidHom.id _) 0)
      (P.levelBondRep n m (AddMonoidHom.id _) 0)
      (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) 0)
    (hp : p ∈ AddSubgroup.zmultiples q₀) (hq : q ∉ AddSubgroup.zmultiples q₀) {z : Vz}
    (hz : z ∈ ζ₁.isotypic (planeWave p)) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ v, ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1))) z v)‖ ≤
          δ * ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖)
    (hδ' : ∀ v, ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
      (complexDerivMap ez (cellForm (Site (P.levelSize n m 0)))
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun x ↦ LinearMap.toContinuousLinearMap (P.levelUnitGaugeAction n m (U x) (n + 1)))
        (ez.conjₛₗ z) v)‖ ≤ δ * ‖(cellForm (Site (P.levelSize n m 0))).toWithInner v‖)
    {A : Fin 4 × Site (P.levelSize n m 0) → 𝔤ᶜ}
    (hA : A ∈ (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
      (Fin 4 × Site (P.levelSize n m 0))).isotypic (planeWave q)) :
    ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner
        ((cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m 0))) (P.levelUnitGaugeAction n m 1 (n + 1))
          (complexDerivMap ez (cellForm (Fin 4 × Site (P.levelSize n m 0)))
            (cellForm (Site (P.levelSize n m 0)))
            (fun x ↦ LinearMap.toContinuousLinearMap
              (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) (U x) (n + 1)))
            z A))‖ ≤
      Real.pi / 2 * δ * ((momentumDist (torusMomentum (p + q)))⁻¹ *
          ‖(cellForm (Fin 4 × Site (P.levelSize n m 0))).toWithInner A‖ +
        ‖(cellForm (Site (P.levelSize n m 0))).toWithInner
          ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
            (cellForm (Site (P.levelSize n m 0)))
            (P.cosetLevelGaugeParameter n m (AddMonoidHom.id _) (planeWave q₀) 1 (n + 1)) A)‖) := by
  have hpq : p + q ∉ AddSubgroup.zmultiples q₀ := fun h ↦
    hq ((AddSubgroup.add_mem_cancel_left _ hp).1 h)
  have hw := P.adjoint_complexDerivMap_levelUnitGaugeAction_mem_isotypic ez hζ hcov hz q₀ hA
  have hY := P.complexDerivMap_levelUnitGaugeAction_mem_isotypic ez hζ hcov hz
    (P.extendHom_cosetLevelGaugeParameter_one_mem_isotypic q₀ hA)
  have hwn := (RealForm.norm_toWithInner_adjoint_apply_le _ _ hδ₀ hδ' _).trans
    (mul_le_mul_of_nonneg_left
      (P.norm_sub_levelUnitGaugeAction_gaugeParameter_le hq hA (n + 1)) hδ₀)
  have hc : 0 ≤ Real.pi / 2 * (momentumDist (torusMomentum (p + q)))⁻¹ :=
    mul_nonneg (by positivity) (inv_nonneg.2 (momentumDist_nonneg _))
  have hu := P.norm_levelUnitGaugeAction_extend_ringInverse_le hpq hw
  have hφY := P.norm_toWithInner_levelUnitGaugeAction_gaugeParameter_le hpq hY
  rw [P.complexDerivMap_cosetLevelGaugeParameter ez (planeWave q₀) hU (n + 1) hD, map_sub, map_sub]
  refine (norm_sub_le _ _).trans ((add_le_add hu hφY).trans ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left hwn hc) (hδ _)).trans ?_
  exact bound_le' hδ₀ (norm_nonneg _)

end Bounds

end Deriv

end ZeroCouplingSetting

end CoreLean.WilsonLoop
