module

public import CoreLean.WilsonLoop.Core.CurrentOperatorVertices
public import CoreLean.WilsonLoop.Core.LandauOperatorVertices
public import CoreLean.WilsonLoop.Core.LevelLandauVertices
public import CoreLean.WilsonLoop.Core.LevelMinimiserOne
public import CoreLean.WilsonLoop.Core.LevelSecondCorrection

/-!
# The two regular insertions of a current in the step operator of a level

The operators `Δ'_π(1, c)` and `Δ^{(2)}_π(1, c) = 𝒫ᵀ Δ^{(2)}(1, c) 𝒫` of Core
`def:landau-operators`(i), (iii) in a free current `c` on the fine lattice, for the gauge parameter
`λ_A = G' R Dᵀ A` of the level at the trivial configuration.  Its symbol is continuous on the whole
torus, unlike that of `φ = D⁺`, as `G'` contains the constraint.  Both are Bloch vertex families in
the current.

## Main definitions

* `ZeroCouplingSetting.levelGaugeParameterOne`: the gauge parameter `λ_A = G' R Dᵀ A`.
* `ZeroCouplingSetting.levelSliceOne`: the operator `𝒫 = 1 - D G' R Dᵀ`.
* `ZeroCouplingSetting.levelDeltaPiOne`, `ZeroCouplingSetting.levelDelta2piOne`: `Δ'_π(1, c)` and
  `Δ^{(2)}_π(1, c)`.

## Main statements

* `ZeroCouplingSetting.exists_isBondSiteFamily_const_levelGaugeParameterOne`: the symbol of the
  gauge parameter.
* `ZeroCouplingSetting.exists_isBondBondFamily_levelDeltaPiOne`,
  `ZeroCouplingSetting.exists_isBondBondFamily_levelDelta2piOne`: the vertex families.

## References

Core `def:operators`(ii), (iii), `def:landau-operators`(i), (iii).  Supplement `S-eq:g-one-inverse`,
`S-prop:current-terms`(d), `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped LinearMap.ModuleTopology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **The gauge parameter `λ_A = G' R Dᵀ A` of the level `j` at the trivial configuration** (Core
`def:landau-operators`(i)), in the units of the fine lattice. -/
def levelGaugeParameterOne (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) :=
  Ring.inverse (P.levelDeltaPOne n m j) ∘ₗ P.levelROne n m j ∘ₗ
    (covariantDerivative G.lieInput_of_compactSpace 1
      (1 : Config N (P.levelSize n m 0))).adjoint

/-- **The operator `𝒫 = 1 - D G' R Dᵀ` of the level `j` at the trivial configuration** (Core
`def:landau-operators`(iii)). -/
def levelSliceOne (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  1 - covariantDerivative G.lieInput_of_compactSpace 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ
    P.levelGaugeParameterOne n m j

/-- **The first correction `Δ'_π(1, c)`** of the level by a free current `c`, linear in `c` (Core
`def:landau-operators`(i), Supplement `S-eq:g-one-inverse`): the operator of the Hessian difference
for the gauge parameter `λ_A = G' R Dᵀ A` (`PairConcrete.Data.deltaPiAt_eq_hessianDifferenceWith`),
in the units of the fine lattice. -/
def levelDeltaPiOne (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  hessianDifferenceOperator (covariantDerivative G.lieInput_of_compactSpace 1
      (1 : Config N (P.levelSize n m 0))) (P.levelGaugeParameterOne n m j) ∘ₗ
    hessianDefect G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0))

variable (n m j) in
/-- **The second correction `Δ^{(2)}_π(1, c) = 𝒫ᵀ Δ^{(2)}(1, c) 𝒫`** of the level by a free current
(Core `def:landau-operators`(iii), Supplement `S-eq:g-one-inverse`), with the operator `H` of the
pair `(1, 0)`. -/
def levelDelta2piOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.levelSliceOne n m j).adjoint ∘ₗ
    P.levelSecondCorrection n m j hj 1 (P.levelMinimiserOne n m j hj) c ∘ₗ P.levelSliceOne n m j

/-- **The form of `Δ^{(2)}_π(1, c)`** (Core `def:landau-operators`(iii)). -/
theorem inner_levelDelta2piOne (hj : j ≤ n)
    (c B A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    ⟪B, P.levelDelta2piOne n m j hj c A⟫ =
      ⟪P.levelMinimiserOne n m j hj (P.levelSecondOrderAt n m j hj 1 (P.levelSliceOne n m j A)
        (P.levelSliceOne n m j B)), c⟫ +
      ⟪P.levelMinimiserOne n m j hj (P.levelSecondOrderAt n m j hj 1 (P.levelSliceOne n m j B)
        (P.levelSliceOne n m j A)), c⟫ := by
  rw [levelDelta2piOne, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    inner_levelSecondCorrection, add_comm]

/-- The average `Q'(1)` of the `0`-forms, in the units of the levels, as a constant Bloch vertex
family. -/
theorem isBlochVertexFamilyAlong_const_seqComp_chainLevelGaugeAverage_one {n j : ℕ}
    (hj : j ≤ n + 1) {g : EuclideanSpace ℝ (Fin 4) →
      ((Fin 4 → Fin (L ^ (n + 1 - 0))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j)) g)
    (hc : Continuous g) (hp : MomentumPeriodic g) :
    IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ cellForm (Site (P.levelSize n m 0))) (fun m ↦ cellForm (Site (P.levelSize n m j)))
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
      (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
      (fun m ↦ P.levelSiteRep n m (.id _) j)
      (fun m _ _ ↦ LinearMap.toContinuousLinearMap (seqComp (P.chainLevelGaugeAverage n m 1) j))
      (BlochVertexSymbols.const g) := by
  refine IsBlochVertexFamilyOn.const (C := fun m _ ↦ LinearMap.toContinuousLinearMap
    (seqComp (P.chainLevelGaugeAverage n m 1) j)) ?_ ?_ ?_ (fun m _ ↦ ?_) ?_
  · exact fun m ↦ RealForm.isComplexification_translation _ _ _
  · exact fun m ↦ isComplexification_siteTranslationRep _ _
  · exact fun m ↦ isComplexification_siteTranslationRep _ _
  · exact P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj
  · exact hg.isTorusSymbolAlong_of_continuousOn hp {0} hc.continuousOn

/-- **The gauge parameter of the level as a constant Bloch vertex family** (Supplement
`S-sec:symbols`, "Symbols"), with a symbol continuous on the whole torus. -/
theorem exists_isBondSiteFamily_const_levelGaugeParameterOne (n j : ℕ) (hj : j ≤ n) :
    ∃ t, P.IsBondSiteFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelGaugeParameterOne n m j)) t := by
  have ht := hj.trans n.le_succ
  -- the symbols at `U = 1` form a setting of the Landau operators
  obtain ⟨S, κ, -, hh⟩ := P.exists_hasFibreSymbol_chainGaugeInvariantHessian_one n
  obtain ⟨gQ, hQ, hQc, hQp, -⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j ht
  obtain ⟨gP, hP, hPc, hPp⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j ht
  have hset := P.isLandauGaugeSetting_levelSymbols n j ht hh hQ hP
    (continuous_kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) S κ) hQc hPc
    (fun ℓ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ) hQp hPp
  have fD := P.isSiteBondFamily_const_covariantDerivative_one n
  simp only [covariantDerivative_one_eq_chainLevelGaugeAction] at fD
  have fP := P.isBlochVertexFamilyAlong_const_seqComp_chainLevelGaugeAverage_one ht hP hPc hPp
  have hr := isShiftReading_torusSymbolRegularSet (ι := Fin 4)
    fun m ↦ (P.chainScales n m).cellNum (n + 1)
  have hG := fD.ringInverse_constraintLaplacian (r := aseq 1 L j / (L : ℝ) ^ (2 * j)) hr fP
    (.of_forall fun m _ ↦ P.isUnit_levelDeltaPOne n m j)
    fun x _ ↦ (hset x.1).isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j)
  have hR := fD.landauProjection (r := aseq 1 L j / (L : ℝ) ^ (2 * j)) hr fP
    (.of_forall fun m _ ↦ P.isUnit_levelDeltaPOne n m j)
    (fun x _ ↦ (hset x.1).isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j))
    (.of_forall fun m _ ↦ isSymmetric_constraintLaplacian.isUnit_averageInverseSq
      (P.isUnit_levelDeltaPOne n m j) (P.isLandauGaugeSetting_one (m := m) ht).surjective_P)
    fun x _ ↦ (hset x.1).isUnit_averageInverseSq (P.aseq_div_L_pow_pos j)
  simp only [levelGaugeParameterOne, covariantDerivative_one_eq_chainLevelGaugeAction]
  exact ⟨_, hG.comp hr (hR.comp hr fD.adjoint)⟩

/-- **The operator `𝒫` of the level as a constant Bloch vertex family.** -/
theorem exists_isBondBondFamily_const_levelSliceOne (n j : ℕ) (hj : j ≤ n) :
    ∃ t, P.IsBondBondFamily n
      (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelSliceOne n m j)) t := by
  obtain ⟨_, hΛ⟩ := P.exists_isBondSiteFamily_const_levelGaugeParameterOne n j hj
  have hP := ((P.isSiteBondFamily_const_covariantDerivative_one n).comp hΛ).one_sub
  simp only [levelSliceOne, map_sub]
  exact ⟨_, hP⟩

/-- **`Δ'_π(1, c)` in a free current is a Bloch vertex family** (Core
`def:landau-operators`(i), Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`). -/
theorem exists_isBondBondFamily_levelDeltaPiOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelDeltaPiOne n m j (WithLp.toLp 2 c))) s :=
  let ⟨_, h⟩ := P.exists_isBondSiteFamily_const_levelGaugeParameterOne n j hj
  ⟨_, isBondBondFamily_hessianDifferenceOperator_one h⟩

/-- **`Δ^{(2)}_π(1, c)` in a free current is a Bloch vertex family** (Core
`def:landau-operators`(iii), Supplement `S-prop:current-terms`(d), `S-eq:vertex-symbols`). -/
theorem exists_isBondBondFamily_levelDelta2piOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsBondBondFamily n (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelDelta2piOne n m j hj (WithLp.toLp 2 c))) s := by
  obtain ⟨t, htc, htp, ht⟩ := P.exists_hasFibreSymbol_levelMinimiserOne n j hj
  obtain ⟨_, hS⟩ := P.exists_isBondBondFamily_levelSecondCorrection_one hj
    (fun m ↦ P.isIntertwiningMap_levelMinimiserOne (m := m) hj) ht htp htc.continuousOn
  obtain ⟨_, hP⟩ := P.exists_isBondBondFamily_const_levelSliceOne n j hj
  have h := hP.adjoint.comp (hS.comp hP)
  exact ⟨_, cast (congrArg (P.IsBondBondFamily n · _) (funext₂ fun m c ↦ rfl)) h⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
