module

public import CoreLean.WilsonLoop.Core.ChainLandauOperatorsOne
public import CoreLean.WilsonLoop.Core.ConstantFieldsOne
public import CoreLean.WilsonLoop.Core.LandauGaugeOne
public import CoreLean.WilsonLoop.Core.LandauOperatorPositive

/-!
# The operators of a level at `U = 1` are positive definite on every torus

Core `def:operators` and `thm:propagators`(i) at `U = 1`: on every torus of the chain and at every
level `j ≤ n + 1`, in the units of the levels (`Core/ChainLandauOperatorsOne.lean`),

* `Δ'_𝖺(1) = DᵀD + 𝖺_j L^{-2j} P_jᵀP_j` (`levelDeltaPOne`) is positive definite and invertible;
* `R(1) = 1 - G'P_jᵀ(P_jG'²P_jᵀ)⁻¹P_jG'` (`levelROne`) is an orthogonal projection;
* `Δ_𝖺(1) = h(1) + D R(1) Dᵀ + L^{-2j} Q_jᵀQ_j` (`levelDeltaAOne`) is positive definite and
  invertible.

No hypothesis on the setting, the torus or the level is needed.  These operators are the abstract
operators of `Core/LandauOperatorPositive.lean` for `D = D̄_0(1)`, `D̄ = D̄_j(1)`, `P = P_j(1)`,
`Q = Q_j(1)`, `h = h(1) = 𝐇(1)`, and these maps form a setting of the Landau operators
(`isLandauGaugeSetting_one`):

* `h(1) = 𝐇(1)` is positive and `h D = 0` (`isPositive_levelHessian_one`,
  `gaugeInvariantHessian_comp_levelGaugeAction`);
* `Q_j D = D̄_j P_j` and `P_j P_jᵀ = 1` (`seqComp_chainLevelStep_one_comp_chainLevelGaugeAction`,
  `seqComp_chainLevelGaugeAverage_one_comp_adjoint`);
* the kernels of `D` and `D̄_j` are the constants (`ker_covariantDerivative_one`), on which `P_j` is
  `L^{2j}` (`seqComp_levelGaugeAverage_one_constL2`); so `ker D ∩ ker P_j = 0` and
  `ker D̄_j = P_j(ker D)`;
* a `1`-form `k` with `h k = 0` and `Dᵀ k = 0` is constant
  (`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), so `Q_j k = L^{2j} k` is a constant
  `1`-form (`seqComp_levelStep_one_constForm1L2`), orthogonal to the range of `D̄_j`
  (`adjoint_covariantDerivative_one_constForm1L2`); if it is in that range it vanishes, and so
  does `k`.

## Main statements

* `ZeroCouplingSetting.isLandauGaugeSetting_one`: the maps of the level `j ≤ n + 1` at `U = 1`
  form a setting of the Landau operators.
* `ZeroCouplingSetting.isUnit_levelDeltaPOne`: `Δ'_𝖺(1)` is invertible.
* `ZeroCouplingSetting.isSymmetricProjection_levelROne`: `R(1)` is an orthogonal projection.
* `ZeroCouplingSetting.isPositive_levelDeltaAOne`, `ZeroCouplingSetting.inner_levelDeltaAOne_pos`,
  `ZeroCouplingSetting.isUnit_levelDeltaAOne`: **`Δ_𝖺(1)` is positive, positive definite and
  invertible.**
* `ZeroCouplingSetting.isSymmetric_levelDeltaAOne`,
  `ZeroCouplingSetting.isSymmetric_levelBlockOperatorOne`: `Δ_𝖺(1)` and the block operator
  `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` are symmetric.

## References

* Core `def:operators`, `thm:propagators`(i).
* Supplement `S-eq:linear-setting`, `S-eq:covariance-of-average`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}

include P in
/-- The powers of the blocking factor are positive. -/
theorem L_pow_pos (k : ℕ) : 0 < (L : ℝ) ^ k :=
  pow_pos (Nat.cast_pos.2 P.odd_L.pos) k

include P in
/-- The coefficient `𝖺_j L^{-2j}` of the constraint form of the level `j`, in the units of the
levels, is positive. -/
theorem aseq_div_L_pow_pos (j : ℕ) : 0 < aseq 1 L j / (L : ℝ) ^ (2 * j) :=
  div_pos (aseq_pos one_pos L j) (P.L_pow_pos _)

/-! ### The constants -/

/-- **The kernel of `D̄_j(1)` is the constants** (`ker_covariantDerivative_one`). -/
theorem ker_chainLevelGaugeAction_one (hj : j ≤ n + 1) :
    ker (P.chainLevelGaugeAction n m 1 j) = range (LieSpace.constL2 hG _) := by
  rw [P.chainLevelGaugeAction_one hj m]
  exact ker_covariantDerivative_one hG (P.L_pow_pos _).ne'

/-- **`P_j(1)` is `L^{2j}` on the constants** (`seqComp_levelGaugeAverage_one_constL2`). -/
theorem seqComp_chainLevelGaugeAverage_one_constL2 (n m j : ℕ) (X : LieSpace hG) :
    seqComp (P.chainLevelGaugeAverage n m 1) j (LieSpace.constL2 hG _ X) =
      (L : ℝ) ^ (2 * j) • LieSpace.constL2 hG _ X := by
  rw [chainLevelGaugeAverage_one, seqComp_levelGaugeAverage_one_constL2 hG Average.logU_one,
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]

/-- **`Q_j(1)` is `L^{2j}` on the constant `1`-forms** (`seqComp_levelStep_one_constForm1L2`). -/
theorem seqComp_chainLevelStep_one_constForm1L2 (n m j : ℕ) (c : Fin 4 → LieSpace hG) :
    seqComp (P.chainLevelStep n m 1) j (LieSpace.constForm1L2 hG _ c) =
      (L : ℝ) ^ (2 * j) • LieSpace.constForm1L2 hG _ c := by
  change seqComp (levelStep hG _ _ _ _ _ (P.towerConfig n m 1)) j _ = _
  rw [towerConfig_one, seqComp_levelStep_one_constForm1L2 hG Average.logU_one,
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]

/-! ### The hypotheses of the abstract statements -/

/-- **`h(1)` is positive**: it is `𝐇(1)` (`chainGaugeInvariantHessian_one_eq_levelHessian`,
`isPositive_levelHessian_one`). -/
theorem isPositive_chainGaugeInvariantHessian_one (n m : ℕ) :
    (P.chainGaugeInvariantHessian n m 1).IsPositive := by
  rw [P.chainGaugeInvariantHessian_one_eq_levelHessian]
  exact isPositive_levelHessian_one hG

/-- **`D` and `P_j(1)` have no common kernel**: the kernel of `D` is the constants, on which `P_j`
is `L^{2j} ≠ 0`. -/
theorem eq_zero_of_chainLevelGaugeAction_one_eq_zero
    (y : LieSpace.L2 hG (Site (P.levelSize n m 0))) (hD : P.chainLevelGaugeAction n m 1 0 y = 0)
    (hP : seqComp (P.chainLevelGaugeAverage n m 1) j y = 0) : y = 0 := by
  obtain ⟨X, rfl⟩ := (P.ker_chainLevelGaugeAction_one (Nat.zero_le _)).le hD
  rw [P.seqComp_chainLevelGaugeAverage_one_constL2, smul_eq_zero] at hP
  have hX := congrArg (·.ofLp 0) (hP.resolve_left (P.L_pow_pos _).ne')
  simp only [LieSpace.ofLp_constL2_apply, PiLp.zero_apply] at hX
  rw [hX, map_zero]

/-- **`ker D̄_j(1) = P_j(1)(ker D)`**: both kernels are the constants, on which `P_j` is
`L^{2j} ≠ 0`. -/
theorem ker_chainLevelGaugeAction_one_le_map (hj : j ≤ n + 1) :
    ker (P.chainLevelGaugeAction n m 1 j) ≤
      (ker (P.chainLevelGaugeAction n m 1 0)).map (seqComp (P.chainLevelGaugeAverage n m 1) j) := by
  rw [P.ker_chainLevelGaugeAction_one hj]
  rintro _ ⟨X, rfl⟩
  refine ⟨LieSpace.constL2 hG _ (((L : ℝ) ^ (2 * j))⁻¹ • X),
    (P.ker_chainLevelGaugeAction_one (Nat.zero_le _)).ge ⟨_, rfl⟩, ?_⟩
  rw [P.seqComp_chainLevelGaugeAverage_one_constL2, map_smul, smul_smul,
    mul_inv_cancel₀ (P.L_pow_pos _).ne', one_smul]

/-- **`P_j(1)` is onto**: `P_j P_jᵀ = 1` (`seqComp_chainLevelGaugeAverage_one_comp_adjoint`). -/
theorem surjective_seqComp_chainLevelGaugeAverage_one (hj : j ≤ n + 1) :
    Function.Surjective (seqComp (P.chainLevelGaugeAverage n m 1) j) :=
  LinearMap.surjective_of_comp_eq_id _ _ (P.seqComp_chainLevelGaugeAverage_one_comp_adjoint m hj)

/-- **A `1`-form killed by `h(1)` and `Dᵀ` whose average `Q_j(1)k` is a gradient of the level `j`
vanishes**: `k` is constant (`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), so
`Q_j k = L^{2j} k` is a constant `1`-form of the level `j`
(`seqComp_chainLevelStep_one_constForm1L2`), killed by `D̄_jᵀ`
(`adjoint_covariantDerivative_one_constForm1L2`); if `Q_j k = D̄_j ω`, then `‖D̄_j ω‖² =
⟨ω, D̄_jᵀ Q_j k⟩ = 0`, so `Q_j k = 0` and `k = 0`. -/
theorem eq_zero_of_chainGaugeInvariantHessian_one_apply_eq_zero (hj : j ≤ n + 1)
    (k : LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0)))
    (hh : P.chainGaugeInvariantHessian n m 1 k = 0)
    (hD : (P.chainLevelGaugeAction n m 1 0).adjoint k = 0)
    (hQ : seqComp (P.chainLevelStep n m 1) j k ∈ range (P.chainLevelGaugeAction n m 1 j)) :
    k = 0 := by
  rw [P.chainGaugeInvariantHessian_one_eq_levelHessian] at hh
  rw [P.chainLevelGaugeAction_one (Nat.zero_le _) m, pow_zero, Complex.ofReal_one] at hD
  obtain ⟨c, rfl⟩ := (invariants_bondTranslationRep_id hG).le
    (ker_levelHessian_one_inf_ker_adjoint_le_invariants hG _ (Submodule.mem_inf.2 ⟨hh, hD⟩))
  obtain ⟨ω, hω⟩ := hQ
  rw [P.seqComp_chainLevelStep_one_constForm1L2] at hω
  have h0 : (P.chainLevelGaugeAction n m 1 j).adjoint (P.chainLevelGaugeAction n m 1 j ω) = 0 := by
    rw [hω, map_smul, P.chainLevelGaugeAction_one hj m,
      adjoint_covariantDerivative_one_constForm1L2, smul_zero]
  have h1 : P.chainLevelGaugeAction n m 1 j ω = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_right, h0, inner_zero_right]
  rw [h1, eq_comm, smul_eq_zero] at hω
  have hc := hω.resolve_left (P.L_pow_pos _).ne'
  rw [LieSpace.injective_constForm1L2 (hc.trans (map_zero _).symm), map_zero]

/-- **The maps of the level `j ≤ n + 1` at `U = 1` form a setting of the Landau operators**
(Core `thm:propagators`(i) at `U = 1`; Supplement `S-sec:symbols`, "Cosets"): `D = D̄_0(1)`,
`h = h(1)`, `Q = Q_j(1)`, `P = P_j(1)`, `D̄ = D̄_j(1)`. -/
theorem isLandauGaugeSetting_one (hj : j ≤ n + 1) :
    IsLandauGaugeSetting (P.chainLevelGaugeAction n m 1 0) (P.chainGaugeInvariantHessian n m 1)
      (seqComp (P.chainLevelStep n m 1) j) (seqComp (P.chainLevelGaugeAverage n m 1) j)
      (P.chainLevelGaugeAction n m 1 j) where
  isPositive_h := P.isPositive_chainGaugeInvariantHessian_one n m
  h_comp_D := gaugeInvariantHessian_comp_levelGaugeAction ..
  P_comp_adjoint := P.seqComp_chainLevelGaugeAverage_one_comp_adjoint m hj
  Q_comp_D := P.seqComp_chainLevelStep_one_comp_chainLevelGaugeAction m hj
  eq_zero_of_harmonic := P.eq_zero_of_chainGaugeInvariantHessian_one_apply_eq_zero hj
  ker_Dbar_le := P.ker_chainLevelGaugeAction_one_le_map hj
  eq_zero_of_ker_D_ker_P := P.eq_zero_of_chainLevelGaugeAction_one_eq_zero

/-! ### Positivity -/

/-- **`Δ'_𝖺(1)` of the level `j` is invertible** (Core `def:operators`(ii)): it is
`DᵀD + 𝖺_j L^{-2j} P_jᵀP_j` with `𝖺_j > 0`, and `D`, `P_j` have no common kernel
(`isUnit_constraintLaplacian`, `eq_zero_of_chainLevelGaugeAction_one_eq_zero`). -/
theorem isUnit_levelDeltaPOne (n m j : ℕ) : IsUnit (P.levelDeltaPOne n m j) :=
  isUnit_constraintLaplacian (P.aseq_div_L_pow_pos j) P.eq_zero_of_chainLevelGaugeAction_one_eq_zero

/-- **`R(1)` of the level `j ≤ n + 1` is an orthogonal projection** (Core `def:operators`(iii);
`IsLandauGaugeSetting.isSymmetricProjection_landauProjection`). -/
theorem isSymmetricProjection_levelROne (hj : j ≤ n + 1) :
    (P.levelROne n m j).IsSymmetricProjection :=
  (P.isLandauGaugeSetting_one hj).isSymmetricProjection_landauProjection (P.aseq_div_L_pow_pos j)

/-- **`Δ_𝖺(1)` of the level `j ≤ n + 1` is positive definite** (Core `def:operators`(iv),
`thm:propagators`(i) at `U = 1`), on every torus of the chain and for every setting
(`IsLandauGaugeSetting.inner_landauOperator_pos`). -/
theorem inner_levelDeltaAOne_pos (hj : j ≤ n + 1)
    {x : LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0))} (hx : x ≠ 0) :
    0 < ⟪x, P.levelDeltaAOne n m j x⟫ :=
  (P.isLandauGaugeSetting_one hj).inner_landauOperator_pos (P.aseq_div_L_pow_pos j)
    (inv_pos.2 (P.L_pow_pos _)) hx

/-- **`Δ_𝖺(1)` of the level `j ≤ n + 1` is invertible** (Core `thm:propagators`(i) at `U = 1`;
`IsLandauGaugeSetting.isUnit_landauOperator`). -/
theorem isUnit_levelDeltaAOne (hj : j ≤ n + 1) : IsUnit (P.levelDeltaAOne n m j) :=
  (P.isLandauGaugeSetting_one hj).isUnit_landauOperator (P.aseq_div_L_pow_pos j)
    (inv_pos.2 (P.L_pow_pos _))

/-- **`Δ_𝖺(1)` of the level `j ≤ n + 1` is positive** (Core `def:operators`(iv);
`IsLandauGaugeSetting.isPositive_landauOperator`). -/
theorem isPositive_levelDeltaAOne (hj : j ≤ n + 1) : (P.levelDeltaAOne n m j).IsPositive :=
  (P.isLandauGaugeSetting_one hj).isPositive_landauOperator (P.aseq_div_L_pow_pos j)
    (inv_pos.2 (P.L_pow_pos _)).le

/-! ### Symmetry -/

/-- **`Δ_𝖺(1)` of the level `j ≤ n + 1` is symmetric** (`isPositive_levelDeltaAOne`). -/
theorem isSymmetric_levelDeltaAOne (hj : j ≤ n + 1) : (P.levelDeltaAOne n m j).IsSymmetric :=
  (P.isPositive_levelDeltaAOne hj).isSymmetric

/-- **The block operator `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level `j ≤ n + 1` is symmetric**
(Core `eq:unit-form`): `Δ_𝖺(1)` is (`isSymmetric_levelDeltaAOne`), and so are the operators
`(Q T⁻¹ Qᵀ)⁻¹` of symmetric `T` (`LinearMap.IsSymmetric.blockFormInverse`). -/
theorem isSymmetric_levelBlockOperatorOne (hj : j ≤ n + 1) :
    (P.levelBlockOperatorOne n m j).IsSymmetric :=
  ((P.isSymmetric_levelDeltaAOne hj).blockFormInverse _).sub
    (LinearMap.IsSymmetric.id.smul (conj_trivial _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
