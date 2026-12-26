module

public import CoreLean.WilsonLoop.Core.LevelFactorFamilies
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeParameter
public import CoreLean.WilsonLoop.Core.LevelSecondOrderBounds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry

/-!
# The second correction of the step by the current is a one-loop vertex family

The operator `Δ^{(2)}_π(1, c)` of a level is the form of the second-order part of the averages,
paired with `Hᵀ c`, between the projections `𝒫`.  At the current `c = L^{2(n+1)} Q̄_{n+1}ᵀ B` of a
field `B` of the top lattice, `Q H = 1` gives `Hᵀ c = L^{4j} c_j`, with `c_j` the current of the
level `j`.  By the bounds of the second-order part of the averages the family is a one-loop vertex
family with a constant which does not depend on the number of the levels.

## Main statements

* `ZeroCouplingSetting.adjoint_levelMinimiserOne_currentAverageField`: `Hᵀ c = L^{4j} c_j`.
* `ZeroCouplingSetting.levelSecondOrderPairing_one_currentAverageField`: the form in terms of the
  second derivative of the averages.
* `ZeroCouplingSetting.IsLevelLandauFactors.isOneLoopBondBond_levelDelta2piOne`: the bounds.

## References

* Core `def:landau-operators`(iii).  Supplement `S-eq:g-one-inverse`, `S-eq:current-leg`,
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- `Q̄_j(1) H = L^{2j}` on the fields of the level, read on its unit lattice. -/
theorem seqComp_chainLevelStep_one_comp_levelMinimiserOne (m : ℕ) (hj : j ≤ n) :
    seqComp (P.chainLevelStep n m 1) j ∘ₗ P.levelMinimiserOne n m j hj =
      (L : ℝ) ^ (2 * j) • (P.levelUnitForm1L2 n m j hj).toLinearEquiv.toLinearMap := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  have h := P.levelLayerAverageAt_one_comp_levelMinimiserOne (m := m) hj
  rw [levelLayerAverageAt_one] at h
  refine LinearMap.ext fun X ↦ ?_
  have hX := LinearMap.congr_fun h X
  have hX' := congrArg (fun Y ↦ (L : ℝ) ^ (2 * j) • P.levelUnitForm1L2 n m j hj Y) hX
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul, LinearMap.id_apply,
    mul_inv_cancel₀ (pow_ne_zero (2 * j) hL), one_smul] at hX'
  refine Eq.trans ?_ hX'
  exact ((P.levelUnitForm1L2 n m j hj).apply_symm_apply _).symm

/-- **`Hᵀ c = L^{4j} c_j` at the current of a field of the top lattice** (Core
`def:landau-operators`(iii), Supplement `S-eq:current-leg`). -/
theorem adjoint_levelMinimiserOne_currentAverageField (m : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    (P.levelMinimiserOne n m j hj).adjoint (WithLp.toLp 2 (P.currentAverageField n m B)) =
      (L : ℝ) ^ (4 * j) • (P.levelUnitForm1L2 n m j hj).symm
        (WithLp.toLp 2 (P.levelCurrentField n m (hj.trans n.le_succ) B)) := by
  change (P.levelMinimiserOne n m j hj).adjoint ((L : ℝ) ^ (2 * (n + 1 - 0)) •
      (seqCompFrom (P.chainLevelStep n m 1) (Nat.zero_le (n + 1))).adjoint
        (P.topFieldCast n m B)) =
    (L : ℝ) ^ (4 * j) • (P.levelUnitForm1L2 n m j hj).symm ((L : ℝ) ^ (2 * (n + 1 - j)) •
      (seqCompFrom (P.chainLevelStep n m 1) (hj.trans n.le_succ)).adjoint (P.topFieldCast n m B))
  rw [seqCompFrom_trans _ (Nat.zero_le j) (hj.trans n.le_succ), seqCompFrom_zero,
    LinearMap.adjoint_comp, LinearMap.comp_apply, map_smul, map_smul, smul_smul]
  refine (congrArg (_ • ·) (LinearMap.adjoint_adjoint_apply_of_comp_eq_smul
    (P.seqComp_chainLevelStep_one_comp_levelMinimiserOne m hj) _)).trans ?_
  rw [smul_smul, ← pow_add, ← pow_add]
  congr 2
  omega

/-- **The form of the second-order part of the averages at the current of a field of the top
lattice** (Core `def:landau-operators`(iii)): `L^{3j} L^{-(n+1)} / 2` times that of the second
derivative `S_j` at the current of the level. -/
theorem levelSecondOrderPairing_one_currentAverageField (m : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    P.levelSecondOrderPairing n m j hj 1 ((P.levelMinimiserOne n m j hj).adjoint
        (WithLp.toLp 2 (P.currentAverageField n m B))) =
      ((L : ℝ) ^ (3 * j) * (2 * (L : ℝ) ^ (n + 1))⁻¹) •
        (P.levelAverageSecond n m j).pairingOperator
          (WithLp.toLp 2 (P.levelCurrentField n m (hj.trans n.le_succ) B)) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  refine LinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
  rw [inner_levelSecondOrderPairing, P.adjoint_levelMinimiserOne_currentAverageField m hj,
    P.levelSecondOrderAt_one m hj, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map,
    LinearMap.inner_pairingOperator_left, ← mul_assoc]
  congr 1
  rw [show 4 * j = 3 * j + j by ring, pow_add]
  field_simp

/-- **The second-order part of the averages paired with the current of a field of the top lattice**
has one-loop bounds uniform in the levels (Supplement `S-prop:current-terms`(d)). -/
theorem isOneLoopBondBond_levelSecondOrderPairing_one (hj : j ≤ n) :
    P.IsOneLoopBondBond n (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelSecondOrderPairing n m j hj 1 ((P.levelMinimiserOne n m j hj).adjoint
        (WithLp.toLp 2 (P.currentAverageField n m B))))) 0 0
      ((L : ℝ) ^ 2 * levelSecondConst G L) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast P.odd_L.pos
  have hL : (0 : ℝ) < L := by linarith
  refine (((P.isOneLoopLevelBond_pairingOperator_levelAverageSecond (hj.trans n.le_succ)).const_smul
    ((L : ℝ) ^ (3 * j) * (2 * (L : ℝ) ^ (n + 1))⁻¹)).congr fun m _ B ↦ ?_).mono ?_
  · beta_reduce
    rw [P.levelSecondOrderPairing_one_currentAverageField m hj B, map_smul]
  · have hK := levelSecondConst_nonneg (G := G) (L := L)
    rw [abs_of_pos (by positivity)]
    have h : (L : ℝ) ^ (3 * j) * (2 * (L : ℝ) ^ (n + 1))⁻¹ *
        (((L : ℝ) ^ (2 * j))⁻¹ * (2 * (L : ℝ) ^ 2 * levelSecondConst G L)) =
        ((L : ℝ) ^ (n + 1 - j))⁻¹ * ((L : ℝ) ^ 2 * levelSecondConst G L) := by
      rw [show n + 1 = n + 1 - j + j by omega, Nat.add_sub_cancel, pow_add,
        show 3 * j = 2 * j + j by ring, pow_add]
      field_simp
    rw [h]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))

namespace IsLevelLandauFactors

variable {P} {M : ℝ}

/-- **The projection `𝒫 = 1 - D λ` of a level** has the degree `0`. -/
theorem isOneLoopBondBond_levelSliceOne (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) (κ : ℝ) :
    P.IsOneLoopBondBond n (fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelSliceOne n m j)) 0 κ
      (30 + M) := by
  refine ((P.isOneLoopLevelBond_seqComp_chainLevelStep (n := n) (Nat.zero_le _) κ).sub
    (h.isOneLoopBondBond_comp_levelLandauGaugeParameterOne hj κ)).congr fun m _ _ ↦ ?_
  rfl

/-- **The second correction `Δ^{(2)}_π(1, c)` of the step at the current of a field of the top
lattice is a one-loop vertex family** (Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`),
of the degree `0` and the cost `0`, with a constant which depends on `G`, `L` and the bounds of the
factors of the Landau gauge only. -/
theorem isOneLoopBondBond_levelDelta2piOne (h : P.IsLevelLandauFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopBondBond n (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelDelta2piOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 0
      (6 * (30 + M) * (6 * ((L : ℝ) ^ 2 * levelSecondConst G L +
        (L : ℝ) ^ 2 * levelSecondConst G L) * (30 + M))) := by
  have hP := h.isOneLoopBondBond_levelSliceOne hj 0
  have hS := P.isOneLoopBondBond_levelSecondOrderPairing_one hj
  refine (hP.adjoint.comp ((hS.add hS.adjoint).comp hP le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).congr fun m _ B ↦ ?_
  rfl

end IsLevelLandauFactors

end CoreLean.WilsonLoop.ZeroCouplingSetting
