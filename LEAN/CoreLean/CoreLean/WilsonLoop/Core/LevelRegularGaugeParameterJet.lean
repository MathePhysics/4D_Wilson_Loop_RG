module

public import CoreLean.WilsonLoop.Core.LevelFactorFamilies
public import CoreLean.WilsonLoop.Core.LevelOneLoopLandau
public import CoreLean.WilsonLoop.Core.OneLoopRegularPseudoInverse
public import CoreLean.WilsonLoop.Core.RegularGaugeParameterReal

/-!
# The regular gauge parameter along the background, to the first order

The regular gauge parameter `φ̃ = (DᵀD + a² Σ)⁻¹ Dᵀ` of the fine lattice, at the background `U(B)`
of the fields of the top lattice, has uniform one-loop bounds to the first order in `B`: the degree
`1` for `φ̃` and `0` for `D φ̃`, in the units of the top lattice, and the cost `1` of an insertion
(Supplement `S-prop:current-terms`(d)).  The weight `a ≠ 0` of the regulariser does not enter.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isOneLoopJet_topRegularGaugeParameter`.

## References

* Supplement `S-prop:current-terms`(d) ("replacing `φ_A` by its derivative ... raises the degree of
  its term by at most `1`"), `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter ContinuousLinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) (n m : ℕ)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The regular gauge parameter at `U(B)`** in the units of the top lattice. -/
def topRegularGaugeParameter (a : ℝ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ (n + 1))⁻¹ • configFamily (P.chainLandauConfig n m)
    (fun U ↦ regularGaugeParameter h𝔤 a (P.towerConfig n m U)) B

/-- The regulariser in the units of the top lattice. -/
def topRegulariser (a : ℝ) : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 (Site (P.levelSize n m 0)) :=
  ((L : ℝ) ^ (n + 1)) ^ 2 • LinearMap.toContinuousLinearMap
    (a ^ 2 • LieSpace.sumConstL2 h𝔤 (Site (P.levelSize n m 0)))

variable {n m}

theorem topRegularGaugeParameter_eq_regPinv (a : ℝ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :
    P.topRegularGaugeParameter n m a B =
      regPinv (P.topRegulariser n m a) (P.unitGradientFamily n m (n + 1) B) := by
  rw [topRegulariser, unitGradientFamily, regPinv_smul _ _ (P.L_pow_pos _).ne',
    topRegularGaugeParameter, configFamily, configFamily,
    ← toContinuousLinearMap_ringInverse_comp_adjoint, chainLevelGaugeAction_zero]
  rfl

theorem adjoint_topRegulariser (a : ℝ) :
    adjoint (P.topRegulariser n m a) = P.topRegulariser n m a := by
  rw [topRegulariser, map_smulₛₗ, ← LinearMap.adjoint_toContinuousLinearMap, map_smulₛₗ,
    LieSpace.adjoint_sumConstL2]
  rfl

section Zero

variable (h1 : P.chainLandauConfig n m 0 = 1)
include h1

theorem unitGradientFamily_zero_eq_covariantDerivative (j : ℕ) :
    P.unitGradientFamily n m j 0 = (L : ℝ) ^ j • LinearMap.toContinuousLinearMap
      (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0))) := by
  rw [P.unitGradientFamily_zero _ h1, unitGradientOne,
    covariantDerivative_one_eq_chainLevelGaugeAction]

theorem unitGradientFamily_zero_comp_topRegulariser (a : ℝ) (j : ℕ) :
    P.unitGradientFamily n m j 0 ∘L P.topRegulariser n m a = 0 := by
  rw [P.unitGradientFamily_zero_eq_covariantDerivative h1]
  ext1 f
  simp only [topRegulariser, map_smul, smul_comp, comp_smul, coe_comp, smul_apply,
    Function.comp_apply, LinearMap.coe_toContinuousLinearMap']
  rw [covariantDerivative_one_sumConstL2]
  simp

theorem isUnit_topLaplacian_zero {a : ℝ} (ha : a ≠ 0) :
    IsUnit (adjoint (P.unitGradientFamily n m (n + 1) 0) ∘L P.unitGradientFamily n m (n + 1) 0 +
      P.topRegulariser n m a) := by
  have h : adjoint (P.unitGradientFamily n m (n + 1) 0) ∘L P.unitGradientFamily n m (n + 1) 0 +
      P.topRegulariser n m a = ((L : ℝ) ^ (n + 1)) ^ 2 • LinearMap.toContinuousLinearMap
        (regularLaplacian h𝔤 a (1 : Config N (P.levelSize n m 0))) := by
    rw [P.unitGradientFamily_zero_eq_covariantDerivative h1, map_smulₛₗ,
      ← LinearMap.adjoint_toContinuousLinearMap, smul_comp, comp_smul, smul_smul,
      topRegulariser, regularLaplacian, map_add, smul_add, sq]
    rfl
  rw [h]
  exact ((isUnit_regularLaplacian_one h𝔤 ha).map
    (Module.End.toContinuousLinearMap
      (LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))))).smul
        (Units.mk0 _ (pow_ne_zero 2 (P.L_pow_pos _).ne'))

/-- `(DᵀD + Σ)⁻¹` on the kernel of `D(1)` has values in the constants. -/
theorem regKerInverse_topRegulariser_mem {a : ℝ} (ha : a ≠ 0)
    (f : LieSpace.L2 h𝔤 (Site (P.levelSize n m 0))) :
    ∃ X, regKerInverse (P.topRegulariser n m a) (P.unitGradientFamily n m (n + 1) 0) f =
      LieSpace.constL2 h𝔤 (Site (P.levelSize n m 0)) X := by
  have h := congr($(comp_regKerInverse (P.adjoint_topRegulariser a)
    (P.unitGradientFamily_zero_comp_topRegulariser h1 a _) (P.isUnit_topLaplacian_zero h1 ha)) f)
  rw [coe_comp, Function.comp_apply, zero_apply] at h
  generalize regKerInverse (P.topRegulariser n m a) (P.unitGradientFamily n m (n + 1) 0) f = x at h
  rw [P.unitGradientFamily_zero_eq_covariantDerivative h1] at h
  exact exists_eq_constL2_of_covariantDerivative_one_eq_zero h𝔤
    ((smul_eq_zero.1 h).resolve_left (P.L_pow_pos _).ne')

theorem pinv_unitGradientFamily_zero (j : ℕ) :
    (P.unitGradientFamily n m j 0).pinv = ((L : ℝ) ^ j)⁻¹ • LinearMap.toContinuousLinearMap
      (gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0))) := by
  rw [P.unitGradientFamily_zero_eq_covariantDerivative h1, pinv_smul]
  exact congrArg _ (ContinuousLinearMap.coe_injective (coe_pinv _))

theorem unitGradientFamily_zero_comp_pinv (j : ℕ) :
    P.unitGradientFamily n m j 0 ∘L (P.unitGradientFamily n m j 0).pinv =
      LinearMap.toContinuousLinearMap
        (covariantDerivative h𝔤 1 (1 : Config N (P.levelSize n m 0)) ∘ₗ
          gaugeParameter h𝔤 (1 : Config N (P.levelSize n m 0))) := by
  rw [P.pinv_unitGradientFamily_zero h1, P.unitGradientFamily_zero_eq_covariantDerivative h1,
    smul_comp, comp_smul, smul_smul, mul_inv_cancel₀ (P.L_pow_pos _).ne', one_smul]
  rfl

end Zero

variable (n) in
/-- The inverse on the constants has the symbol `0`. -/
theorem isOneLoopVertexFamily_regKerInverse_topRegulariser
    (h1 : ∀ m, P.chainLandauConfig n m 0 = 1) {a : ℕ → ℝ} (ha : ∀ m, a m ≠ 0) (w κ : ℝ) :
    IsOneLoopVertexFamily (E := LieSpace h𝔤) atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelSiteRep n m (.id _) 0)
      (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m _ _ ↦ regKerInverse
        (P.topRegulariser n m (a m)) (P.unitGradientFamily n m (n + 1) 0)) w κ 0 := by
  refine .const_of_forall_invariant ?_ ?_ (fun m _ ↦ ?_) (fun m _ g f ↦ ?_) w κ
  · exact fun m ↦ isComplexification_siteTranslationRep _ _
  · exact fun m ↦ isComplexification_siteTranslationRep _ _
  · refine isIntertwiningMap_regKerInverse (P.isUnitary_levelSiteRep n m (.id _) 0)
      (P.isUnitary_levelBondRep n m (.id _) 0) ?_ ?_
    · exact ((isIntertwiningMap_sumConstL2 h𝔤 _).smul _).smul _
    · rw [P.unitGradientFamily_zero _ (h1 m)]
      exact (P.isIntertwiningMap_chainLevelGaugeAction_one _ (Nat.zero_le _)).smul _
  · obtain ⟨X, hX⟩ := P.regKerInverse_topRegulariser_mem (h1 m) (ha m) f
    rw [hX]
    exact siteTranslationRep_constL2 h𝔤 _ g X

/-- The covariant derivative in the units of the top lattice, to the first order
(`exists_eventually_isOneLoopJet_unitGradientFamily_sub` for the level `n + 1`). -/
theorem exists_eventually_isOneLoopJet_unitGradientFamily_succ_sub [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n : ℕ,
      IsOneLoopJet atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m _ B ↦ P.unitGradientFamily n m (n + 1) B - P.unitGradientFamily n m (n + 1) 0)
        0 0 M := by
  obtain ⟨M, -, h⟩ := exists_eventually_isOneLoopJet_unitGradientFamily_sub (G := G) (L := L)
  refine ⟨|(L : ℝ)| * M, h.mono fun P h n ↦ ((h n n le_rfl).const_smul (L : ℝ)).congr
    fun m _ B ↦ ?_⟩
  rw [smul_sub]
  simp only [unitGradientFamily, smul_smul, ← pow_succ']

/-- **The regular gauge parameter along the background, to the first order** (Supplement
`S-prop:current-terms`(d)): `φ̃` has the degree `1` and `D φ̃` the degree `0`, both with the cost
`1` of an insertion, in the units of the top lattice, with a constant which depends on `L` and `G`
only. -/
theorem exists_eventually_isOneLoopJet_topRegularGaugeParameter [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ (n : ℕ) (a : ℕ → ℝ), (∀ m, a m ≠ 0) →
      IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
          (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelSiteRep n m (.id _) 0)
          (fun m _ B ↦ P.topRegularGaugeParameter n m (a m) B) 1 1 M ∧
        IsOneLoopJet atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
          (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
          (fun m ↦ P.levelBondRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
          (fun m _ B ↦ P.unitGradientFamily n m (n + 1) B ∘L
            P.topRegularGaugeParameter n m (a m) B) 0 1 M := by
  obtain ⟨M, h⟩ := exists_eventually_isOneLoopJet_unitGradientFamily_succ_sub (G := G) (L := L)
  set M₁ := 5 * (Real.pi / 2 + 4 * Real.pi ^ 2)
  set M₂ := 5 * (1 + 8 * Real.pi)
  refine ⟨max (M₁ + (36 * M₁ ^ 2 * M + 216 * M₁ ^ 2 * M * (1 + M₂)))
    (M₂ + 72 * (1 + M₂) * M * M₁), ?_⟩
  filter_upwards [h, eventually_analyticAt_chainLandauConfig] with P h han n a ha
  have h1 (m) := (han n m).1
  have hφ := (P.isOneLoopBondSite_gaugeParameter_one n 0).congr fun m _ _ ↦
    (P.pinv_unitGradientFamily_zero (h1 m) (n + 1)).symm
  have hR := (P.isOneLoopBondBond_comp_gaugeParameter_one n 0).congr fun m _ _ ↦
    (P.unitGradientFamily_zero_comp_pinv (h1 m) (n + 1)).symm
  simp only [P.topRegularGaugeParameter_eq_regPinv]
  exact ⟨((h n).regPinv (fun m ↦ P.isComplexification_levelBondRep n m _ 0)
      (fun m _ ↦ P.adjoint_topRegulariser (a m))
      (fun m _ ↦ P.unitGradientFamily_zero_comp_topRegulariser (h1 m) (a m) _)
      (fun m _ ↦ P.isUnit_topLaplacian_zero (h1 m) (ha m)) hφ zero_le_one hR
      (P.isOneLoopVertexFamily_regKerInverse_topRegulariser n h1 ha 1 0)).mono (le_max_left _ _),
    ((h n).comp_regPinv (fun m ↦ P.isComplexification_levelBondRep n m _ 0)
      (fun m _ ↦ P.adjoint_topRegulariser (a m))
      (fun m _ ↦ P.unitGradientFamily_zero_comp_topRegulariser (h1 m) (a m) _)
      (fun m _ ↦ P.isUnit_topLaplacian_zero (h1 m) (ha m)) hφ zero_le_one hR).mono
        (le_max_right _ _)⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
