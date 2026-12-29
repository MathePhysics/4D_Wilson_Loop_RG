module

public import CoreLean.WilsonLoop.Core.LevelSecondOrderRecursion

/-!
# The second-order part of the averages paired with the current is a one-loop vertex family

The second derivative `S_j` of the averages of the first `j` levels at `U = 1`, paired with the
current of the level `j` of a field `B` of the top lattice, is a one-loop vertex family with a
constant `L^{-2j}` times one which depends on `G` and `L` only.  By the recursion of `S_j` the
form is `L^{-2j} Q̄_jᵀ (C paired with the current) Q̄_j` plus `L⁻³` times the same form of the level
before: in the current of the level `j + 1` the average of one step costs `L⁻²`.

## Main statements

* `ZeroCouplingSetting.isOneLoopLevelBond_seqComp_chainLevelStep`: the averages `Q̄_j(1)`.
* `ZeroCouplingSetting.pairingOperator_levelAverageSecond_succ`: the recursion of the forms.
* `ZeroCouplingSetting.isOneLoopLevelBond_pairingOperator_levelAverageSecond`: the bounds.

## References

* Core `def:landau-operators`(ii), (iii), `prop:relative-average`(viii).  Supplement
  `S-prop:current-terms`(d), `S-eq:vertex-symbols`, `S-eq:current-leg`.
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

/-! ### The averages -/

/-- **The symbol of the average `Q̄_j(1)` is a regular factor**, with a numerical constant. -/
theorem isSingularFactor_levelAverageSymbol (hj : j ≤ n + 1) :
    IsSingularFactor 0 30 fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.levelAverageSymbol n j p) := by
  have := P.neZero_pow (n + 1 - j)
  have h1 : (1 : ℝ) ≤ (L ^ (n + 1 - j) : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hp : MomentumPeriodic fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (P.levelAverageSymbol n j p) := fun ℓ hℓ p ↦ by
    beta_reduce
    rw [P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ]
  have key := IsSingularFactor.of_phaseTwist (M := 6) (a := 0)
    (φ := fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
    (φ' := fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2) hp zero_le_two
    zero_le_two (fun a ↦ norm_boxPosition_le_two a.2) (fun b ↦ norm_boxPosition_le_two b.2)
    (fun q _ ↦ ?_) fun q hq ↦ ?_
  · exact key.mono (by norm_num)
  · rw [neg_zero, Real.rpow_zero, mul_one]
    exact (P.norm_cellL_levelAverageSymbol_le q hj).trans (by norm_num)
  · have h0 : 0 ≤ (momentumDist q)⁻¹ := inv_nonneg.2 hq.le
    refine (HasFDerivBound.of_forall_norm_le (K := 6) (by norm_num)
      (P.differentiableAt_phaseTwist_levelAverageSymbol q hj) fun u ↦
      (P.norm_fderiv_phaseTwist_levelAverageSymbol_le q u hj).trans ?_).mono ?_
    · gcongr
      exact div_le_self (by norm_num) h1
    · rw [neg_zero, Real.rpow_zero, mul_one]
      linarith

/-- **The averages `Q̄_j(1)` have one-loop bounds**, as constant families, with a numerical
constant. -/
theorem isOneLoopLevelBond_seqComp_chainLevelStep (hj : j ≤ n + 1) (κ : ℝ) :
    P.IsOneLoopLevelBond n (Nat.zero_le _) hj (fun m _ ↦ LinearMap.toContinuousLinearMap
      (seqComp (P.chainLevelStep n m 1) j)) 0 κ 30 := by
  have h0 := HasFibreSymbol.isTorusSymbolAlong_of_continuousOn
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj)
    (P.momentumPeriodic_levelAverageSymbol n j) {0}
    (P.continuous_levelAverageSymbol n j).continuousOn
  exact ⟨_, IsVertexFamilyAlong.const (E := LieSpace G.lieInput_of_compactSpace)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) 0)
    (fun m ↦ P.isComplexification_levelBondRep n m (.id _) j)
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (seqComp (P.chainLevelStep n m 1) j))
    (fun _ _ ↦ P.isIntertwiningMap_seqComp_chainLevelStep_one hj) h0,
    VertexSymbols.hasOneLoopDegree_const (P.isSingularFactor_levelAverageSymbol hj)⟩

/-! ### The recursion of the forms -/

/-- **The current of a level and that of the next one**: `Q̃_jᵀ c_{j+1} = L⁻² c_j` (Supplement
`S-eq:current-leg`). -/
theorem adjoint_chainLevelStep_levelCurrentField (m : ℕ) (hj : j + 1 ≤ n + 1)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    (P.chainLevelStep n m 1 j).adjoint (WithLp.toLp 2 (P.levelCurrentField n m hj B)) =
      ((L : ℝ) ^ 2)⁻¹ • WithLp.toLp 2 (P.levelCurrentField n m (Nat.le_of_succ_le hj) B) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  change (P.chainLevelStep n m 1 j).adjoint ((L : ℝ) ^ (2 * (n + 1 - (j + 1))) •
      (seqCompFrom (P.chainLevelStep n m 1) hj).adjoint (P.topFieldCast n m B)) =
    ((L : ℝ) ^ 2)⁻¹ • (L : ℝ) ^ (2 * (n + 1 - j)) •
      (seqCompFrom (P.chainLevelStep n m 1) (Nat.le_of_succ_le hj)).adjoint (P.topFieldCast n m B)
  rw [seqCompFrom_eq_comp (P.chainLevelStep n m 1) hj, LinearMap.adjoint_comp, map_smul, smul_smul,
    LinearMap.comp_apply]
  congr 1
  rw [show 2 * (n + 1 - j) = 2 * (n + 1 - (j + 1)) + 2 by omega, pow_add]
  field_simp

/-- **The recursion of the forms of the second-order parts** (Core `def:landau-operators`(iii)). -/
theorem pairingOperator_levelAverageSecond_succ (m : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
      LieSpace G.lieInput_of_compactSpace) :
    LinearMap.toContinuousLinearMap ((P.levelAverageSecond n m (j + 1)).pairingOperator
        (WithLp.toLp 2 (P.levelCurrentField n m (Nat.succ_le_succ hj) B))) =
      ((L : ℝ) ^ (2 * j))⁻¹ • (ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
          (seqComp (P.chainLevelStep n m 1) j)) ∘L
        (LinearMap.toContinuousLinearMap ((P.levelStepSecond n m j).pairingOperator
          (WithLp.toLp 2 (P.levelCurrentField n m (Nat.succ_le_succ hj) B))) ∘L
            LinearMap.toContinuousLinearMap (seqComp (P.chainLevelStep n m 1) j))) +
      ((L : ℝ) ^ 3)⁻¹ • LinearMap.toContinuousLinearMap
        ((P.levelAverageSecond n m j).pairingOperator
          (WithLp.toLp 2 (P.levelCurrentField n m (hj.trans n.le_succ) B))) := by
  refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
  rw [add_apply, inner_add_left, smul_apply, smul_apply, real_inner_smul_left,
    real_inner_smul_left, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.inner_pairingOperator_left]
  rw [P.levelAverageSecond_succ m hj, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, ← LinearMap.adjoint_inner_left (P.chainLevelStep n m 1 j),
    P.adjoint_chainLevelStep_levelCurrentField, real_inner_smul_left, ← mul_assoc]
  congr 2
  rw [← mul_inv, ← pow_succ']

/-! ### The bounds -/

variable (G L) in
/-- The constant of the bounds of the second-order part of one step, between the averages. -/
def levelSecondConst : ℝ :=
  6 * 30 * (6 * slotPairingConst (relLogSecond h𝔤 ((L - 1) / 2)) * 30)

omit [NeZero N] in
theorem levelSecondConst_nonneg : 0 ≤ levelSecondConst G L := by
  have := slotPairingConst_nonneg (relLogSecond (G := G) h𝔤 ((L - 1) / 2))
  unfold levelSecondConst
  positivity

include P in
/-- The bonds of the stencil of one step are at displacements of at most two blocks. -/
theorem abs_rep_add_le (s : Fin 4 × Site (4 * ((L - 1) / 2) + 2)) (μ : Fin 4) :
    |((AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2 μ +
      ((L - 1) / 2 : ℕ) : ℤ) : ℝ)| ≤ 2 * L := by
  have h1 := AxialReference.rep_range (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2 μ
  have h2 := P.two_mul_half_add_one
  have h3 : |AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2 μ +
      ((L - 1) / 2 : ℕ)| ≤ (2 * L : ℤ) := by
    rw [abs_le]
    omega
  exact_mod_cast h3

/-- **The second-order part of the averages of the first `j` levels, paired with the current of the
level, is a one-loop vertex family** (Supplement `S-prop:current-terms`(d)) with the constant
`2 L² L^{-2j}` times one which depends on `G` and `L` only. -/
theorem isOneLoopLevelBond_pairingOperator_levelAverageSecond (hj : j ≤ n + 1) :
    P.IsOneLoopLevelBond n (Nat.zero_le _) (Nat.zero_le _)
      (fun m B ↦ LinearMap.toContinuousLinearMap ((P.levelAverageSecond n m j).pairingOperator
        (WithLp.toLp 2 (P.levelCurrentField n m hj B)))) 0 0
      (((L : ℝ) ^ (2 * j))⁻¹ * (2 * (L : ℝ) ^ 2 * levelSecondConst G L)) := by
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast (by have := P.three_le_L; omega : 2 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  induction j with
  | zero =>
    -- there is no second-order part before the first step
    have h := (P.isOneLoopLevelBond_seqComp_chainLevelStep (n := n) (Nat.zero_le _) 0).const_smul 0
    rw [abs_zero, zero_mul] at h
    refine (h.congr fun m _ B ↦ ?_).mono ?_
    · beta_reduce
      rw [zero_smul, levelAverageSecond_zero]
      refine ContinuousLinearMap.ext fun A' ↦ ext_inner_right ℝ fun A ↦ ?_
      simp only [zero_apply, inner_zero_left, LinearMap.coe_toContinuousLinearMap',
        LinearMap.inner_pairingOperator_left, LinearMap.zero_apply, inner_zero_right]
    · have := levelSecondConst_nonneg (G := G) (L := L)
      positivity
  | succ j ih =>
    have hj' : j ≤ n := Nat.le_of_succ_le_succ hj
    have hS := P.isOneLoopLevelBond_seqComp_chainLevelStep (hj'.trans n.le_succ) 0
    have hC := P.isOneLoopLevelBond_pairingOperator_levelSlotBilinear Prod.fst
      (fun s ↦ AxialReference.rep (0 : Site (4 * ((L - 1) / 2) + 2)) ((L - 1) / 2) s.2)
      (relLogSecond h𝔤 ((L - 1) / 2)) hj' P.abs_rep_add_le
    have h := (hS.adjoint.comp (hC.comp hS le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
      (add_zero 0)).const_smul ((L : ℝ) ^ (2 * j))⁻¹
    refine ((h.add ((ih (hj'.trans n.le_succ)).const_smul ((L : ℝ) ^ 3)⁻¹)).congr
      fun m _ B ↦ (P.pairingOperator_levelAverageSecond_succ m hj' B).symm).mono ?_
    have hK := levelSecondConst_nonneg (G := G) (L := L)
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    change ((L : ℝ) ^ (2 * j))⁻¹ * levelSecondConst G L + _ ≤ _
    have h3 : ((L : ℝ) ^ 3)⁻¹ * (2 * (L : ℝ) ^ 2 * levelSecondConst G L) =
        2 * (L : ℝ)⁻¹ * levelSecondConst G L := by
      field_simp
    have h4 : ((L : ℝ) ^ (2 * (j + 1)))⁻¹ * (2 * (L : ℝ) ^ 2 * levelSecondConst G L) =
        ((L : ℝ) ^ (2 * j))⁻¹ * (2 * levelSecondConst G L) := by
      rw [mul_add, pow_add]
      field_simp
    have h5 : 2 * (L : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hL0]
      exact hL
    rw [h4, mul_left_comm (((L : ℝ) ^ 3)⁻¹), h3, ← mul_add]
    gcongr
    nlinarith

end CoreLean.WilsonLoop.ZeroCouplingSetting
