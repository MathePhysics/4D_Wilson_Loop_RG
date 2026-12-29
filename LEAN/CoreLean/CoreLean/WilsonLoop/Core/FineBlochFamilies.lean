module

public import CoreLean.WilsonLoop.Core.BlochVertexFamilyConst
public import CoreLean.WilsonLoop.Core.FibreSymbolCoercive
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.Core.HessianDefectVertexFamily
public import CoreLean.WilsonLoop.Core.HessianDifference
public import CoreLean.WilsonLoop.Core.PseudoInverseFibreSymbol
public import CoreLean.WilsonLoop.Core.TowerGradientSymbol

/-!
# Families of operators on the fine lattices of the chain, and the fixed ones

Supplement `S-sec:symbols` ("Cosets", "Symbols", `S-eq:vertex-symbols`): the operators of a step
at `U = 1` as functions of a free `𝔤`-valued field on the bonds of the fine lattice, such as the
current, act between the `0`-forms and the `1`-forms of the fine lattice, read in the charts of
its sites and bonds by the cells of the top lattice `T^{(n+1)}`.  This file names the three kinds
of Bloch vertex families, and gives the fixed operators at `U = 1`, constant in the field: the
gradient `D(1)`, the reading `ι λ (b) = λ(b_-)` and the gauge parameter `φ = D(1)⁺`.

## Main definitions

* `ZeroCouplingSetting.IsBondBondFamily`, `ZeroCouplingSetting.IsSiteBondFamily`,
  `ZeroCouplingSetting.IsBondSiteFamily`.
* `ZeroCouplingSetting.fineGaugeParameterSymbol`: the symbol of `φ` at `U = 1`.

## Main statements

* `ZeroCouplingSetting.isSiteBondFamily_const_covariantDerivative_one`,
  `ZeroCouplingSetting.isSiteBondFamily_const_funLeftL2_snd`,
  `ZeroCouplingSetting.isBondSiteFamily_const_gaugeParameter_one`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("The operators", "Cosets", "Symbols"),
  `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation LinearMap

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The kinds of families -/

/-- **A Bloch vertex family of operators on the `1`-forms of the fine lattice** (Supplement
`S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`): along the chain for the step `n + 1`, the
operators `A_m(z)`, functions of a `𝔤`-valued field `z` on the bonds of the fine lattice, are a
Bloch vertex family with the symbols `s` under the translations of `T^{(n+1)}`, the bonds read in
the charts of its cells. -/
abbrev IsBondBondFamily (n : ℕ) (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))
    (s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ) : Prop :=
  IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m _ ↦ A m) s

/-- **A Bloch vertex family of maps from the `0`-forms to the `1`-forms of the fine lattice**, as
`IsBondBondFamily`. -/
abbrev IsSiteBondFamily (n : ℕ) (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)))
    (s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 → Fin (L ^ (n + 1 - 0))) 𝔤ᶜ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ) : Prop :=
  IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
    (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m _ ↦ A m) s

/-- **A Bloch vertex family of maps from the `1`-forms to the `0`-forms of the fine lattice**, as
`IsBondBondFamily`. -/
abbrev IsBondSiteFamily (n : ℕ) (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
        LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)))
    (s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ (Fin 4 → Fin (L ^ (n + 1 - 0))) 𝔤ᶜ) : Prop :=
  IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
    (fun m ↦ cellForm (Site (P.levelSize n m 0)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m _ ↦ A m) s

/-! ### The fixed operators at `U = 1` -/

/-- **The symbol of the gauge parameter `φ = D⁺` of the fine lattice at `U = 1`** (Supplement
`S-sec:symbols`, "The operators"), on the cells of the top lattice:
`(σ(p)^* σ(p))⁻¹ σ(p)^*` for the symbol `σ` of the gradient (`levelGaugeSymbol`), at `p ≢ 0`.

On the plane waves of the fine lattice itself `φ` is the scalar multiplier `gaugeParameterSymbol` at
the fine lattice angles (`PairConcrete.Data.gaugeParameter_planeWave_of_U_eq_one`).  Here `p` is a
momentum of the top lattice, and the symbol acts on the values on a cell, on which the fine waves
over `p` are mixed. -/
def fineGaugeParameterSymbol (n : ℕ) :
    EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) :=
  leastSquaresSymbol (LieSpace.realForm h𝔤) (LieSpace.realForm h𝔤) (P.levelGaugeSymbol n 0)

/-- On the fine lattice the gradient is `D̄_0(1)`. -/
theorem covariantDerivative_one_eq_chainLevelGaugeAction (n m : ℕ) :
    covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) =
      P.chainLevelGaugeAction n m 1 0 := by
  rw [P.chainLevelGaugeAction_one (Nat.zero_le _), pow_zero, Complex.ofReal_one]

/-- **The gradient of the fine lattice as a constant Bloch vertex family.** -/
theorem isSiteBondFamily_const_covariantDerivative_one (n : ℕ) :
    P.IsSiteBondFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap
        (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0))))
      (BlochVertexSymbols.const (P.levelGaugeSymbol n 0)) := by
  refine IsBlochVertexFamilyOn.const (C := fun m _ ↦ LinearMap.toContinuousLinearMap
    (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)))) ?_ ?_ ?_ (fun m _ ↦ ?_) ?_
  · exact (fun m ↦ RealForm.isComplexification_translation _ _ _)
  · exact (fun m ↦ isComplexification_siteTranslationRep _ _)
  · exact fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0
  · rw [LinearMap.coe_toContinuousLinearMap, covariantDerivative_one_eq_chainLevelGaugeAction]
    exact P.isIntertwiningMap_chainLevelGaugeAction_one _ (Nat.zero_le _)
  · simp only [LinearMap.coe_toContinuousLinearMap,
      covariantDerivative_one_eq_chainLevelGaugeAction]
    exact HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
      (P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _))
      (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ) {0}
      (P.continuous_levelGaugeSymbol n 0).continuousOn

/-- **The reading `ι λ (b) = λ(b_-)` at the base points of the fine bonds as a constant Bloch
vertex family**, with the symbol `u ↦ ((μ, t) ↦ u(t))`. -/
theorem isSiteBondFamily_const_funLeftL2_snd (n : ℕ) :
    P.IsSiteBondFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap (LieSpace.funLeftL2 h𝔤
        (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0))))
      (BlochVertexSymbols.const fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ
        (Prod.snd : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) → _)) := by
  refine IsBlochVertexFamilyOn.const (C := fun m _ ↦ LinearMap.toContinuousLinearMap (
      LieSpace.funLeftL2 h𝔤
        (Prod.snd : Fin 4 × Site (P.levelSize n m 0) → Site (P.levelSize n m 0)))) ?_ ?_ ?_
    (fun m _ ↦ ⟨fun _ _ ↦ by ext ⟨μ, x⟩ : 1; rfl⟩) ?_
  · exact (fun m ↦ RealForm.isComplexification_translation _ _ _)
  · exact (fun m ↦ isComplexification_siteTranslationRep _ _)
  · exact fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0
  refine (IsTorusSymbolAlong.const {0} _).congr (fun m q' q ↦ ?_) fun _ _ ↦ rfl
  rw [LinearMap.coe_toContinuousLinearMap, extendHom_funLeftL2]
  exact ((blochFibre_comp_funLeft_snd (c := P.towerChart n m 0 (Nat.zero_le _))
    (c' := P.towerBondChart n m 0 (Nat.zero_le _)) (χ := planeWave q') LinearMap.id).trans <|
      congrArg (· ∘ₗ LinearMap.funLeft ℂ 𝔤ᶜ Prod.snd) (blochFibre_id ..)).symm

/-- **The gauge parameter of the fine lattice at `U = 1` as a constant Bloch vertex family**
(Supplement `S-sec:symbols`, "The operators", "Cosets"), with the symbol
`fineGaugeParameterSymbol` (`HasFibreSymbol.isTorusSymbolAlong_pinv`). -/
theorem isBondSiteFamily_const_gaugeParameter_one (n : ℕ) :
    P.IsBondSiteFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap
        (gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0))))
      (BlochVertexSymbols.const (P.fineGaugeParameterSymbol n)) := by
  have hD (m : ℕ) : (P.levelSiteRep n m (.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (.id _) 0) (P.chainLevelGaugeAction n m 1 0) :=
    P.isIntertwiningMap_chainLevelGaugeAction_one _ (Nat.zero_le _)
  refine IsBlochVertexFamilyOn.const (C := fun m _ ↦ LinearMap.toContinuousLinearMap
    (gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0)))) ?_ ?_ ?_ (fun m _ ↦ ?_) ?_
  · exact (fun m ↦ RealForm.isComplexification_translation _ _ _)
  · exact fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0
  · exact (fun m ↦ isComplexification_siteTranslationRep _ _)
  · simp only [LinearMap.coe_toContinuousLinearMap, gaugeParameter,
      covariantDerivative_one_eq_chainLevelGaugeAction]
    exact (hD m).pinv (P.isUnitary_levelSiteRep n m _ 0) (P.isUnitary_levelBondRep n m _ 0)
  · simp only [LinearMap.coe_toContinuousLinearMap, gaugeParameter,
      covariantDerivative_one_eq_chainLevelGaugeAction]
    exact HasFibreSymbol.isTorusSymbolAlong_pinv
      (P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)) (.of_forall hD)
      (P.continuous_levelGaugeSymbol n 0).continuousOn
      (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ)
      fun p hp ↦ P.levelGaugeSymbol_injective n 0 (momentumDist_pos_iff.1 hp)

end CoreLean.WilsonLoop.ZeroCouplingSetting
