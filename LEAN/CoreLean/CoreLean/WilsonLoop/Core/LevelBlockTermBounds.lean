module

public import CoreLean.WilsonLoop.Core.LevelBlockTermOne
public import CoreLean.WilsonLoop.Core.LevelCurrentTermBounds
public import CoreLean.WilsonLoop.Core.LevelStepOperatorBounds

/-!
# The block term of the form of a step has one-loop bounds along the current of a coarse field

The block term of the form of the step `j + 1` at `U = 1` in the independent current `c` is
`(Q G₁(1, c) Qᵀ)⁻¹ - 1` in the units of the lattice `T^{(j)}` (Core `eq:unit-form`).  Along the
current `c = Qᵀ B` of a field `B` of the top lattice, `a_j⁻² G₁(1, c)` has one-loop bounds, so has
its average, and the inverse of the average at `c = 0` is bounded uniformly in the level by the
lower bound of `Q Δ_𝖺⁻¹ Qᵀ`.  So the block term has one-loop bounds with a constant which depends on
`G`, `L` and the bounds of the Landau gauge only.

## Main definitions

* `ZeroCouplingSetting.IsLevelStepFactors`: the bounds of the Landau gauge of a level, with that of
  `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹`.

## Main statements

* `ZeroCouplingSetting.exists_eventually_isLevelStepFactors`: they hold for all the levels with one
  constant.
* `ZeroCouplingSetting.IsLevelStepFactors.isOneLoopFineBond_levelBlockTermOne`: the bounds of the
  block term.

## References

* Core `eq:unit-form`, `def:unit-form`(ii).  Supplement `S-prop:current-terms`(b), (d),
  `S-eq:two-brackets`.
-/

@[expose] public section

open EuclideanSpace Filter Representation AddAction ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤
local notation "cellForm " D:max => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-! ### The inverse of the covariance of the average -/

variable (n j) in
/-- **The symbol of `Q̄_j Δ_𝖺(1)⁻¹ Q̄_jᵀ`** (`hasFibreSymbol_averageCovariance_levelDeltaAOne`). -/
def levelCovarianceSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) →
      G.lieCSubmodule G.lieInput_of_compactSpace) :=
  (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).averageCovariance
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelDeltaASymbol n j p)
      (P.levelAverageSymbol n j p)

theorem momentumPeriodic_levelCovarianceSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelCovarianceSymbol n j) := fun ℓ hℓ p ↦ by
  simp only [levelCovarianceSymbol, P.momentumPeriodic_levelDeltaASymbol n j ℓ hℓ p,
    P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ p]

/-- The symbol of the average `Q̄_j(1)` is onto at every momentum. -/
theorem surjective_levelAverageSymbol (hj : j ≤ n + 1) (p : EuclideanSpace ℝ (Fin 4)) :
    Function.Surjective (P.levelAverageSymbol n j p) := by
  obtain ⟨q, hq, hqc, hqp, hqs⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  have h := (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj).unique
    (P.tendsto_chainScales_cellNum n (n + 1)) hq (P.continuous_levelAverageSymbol n j) hqc
    (P.momentumPeriodic_levelAverageSymbol n j) hqp
  exact h ▸ hqs p

theorem isUnit_levelCovarianceSymbol (hj : j ≤ n + 1) (p : EuclideanSpace ℝ (Fin 4)) :
    IsUnit (P.levelCovarianceSymbol n j p) :=
  ((P.isPosDef_levelDeltaASymbol hj p).averageCovariance
    (P.surjective_levelAverageSymbol hj p)).isUnit

/-- **`(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` in the units of the level**, on the periodic parts of the fields. -/
theorem ringInverse_averageCovarianceL_unit (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Ring.inverse (averageCovarianceL (landauOperatorL (adjoint (P.unitCurvature n j p) ∘L
        P.unitCurvature n j p) (P.unitGradient n j p) (P.unitAverage n j p)
          (P.unitGaugeAverage n j p) 1 1) (P.unitAverage n j p)) =
      ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) • phaseTwist (fun b ↦ boxPosition _ b.2)
        (fun b ↦ boxPosition _ b.2)
        (fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (Ring.inverse (P.levelCovarianceSymbol n j p))) p := by
  have hL : ((((L : ℝ) ^ j) ^ 2)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (pow_pos (P.L_pow_pos j) 2).ne'
  simp only [RealForm.cellL_ringInverse]
  rw [averageCovarianceL_unit, Ring.inverse_smul (Complex.ofReal_ne_zero.2 hL),
    phaseTwist_ringInverse, Complex.ofReal_inv, inv_inv]
  rfl

variable (n j) in
/-- `(Q̄_j Δ_𝖺(1)⁻¹ Q̄_jᵀ)⁻¹`, in the units of the level, is a singular factor of the degree `0`. -/
def IsLevelCovarianceFactor (M : ℝ) : Prop :=
  IsSingularFactor 0 M fun p ↦
    ((((L : ℝ) ^ j) ^ 2 : ℝ) : ℂ) • (𝔤ᵣ).cellL 𝔤ᵣ (Ring.inverse (P.levelCovarianceSymbol n j p))

/-- **The bounds of the operators of a step** (Supplement `S-prop:current-terms`(d)): those of the
Landau gauge of the level, and that of the inverse `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` in the units of the level. -/
structure IsLevelStepFactors (P : ZeroCouplingSetting G L) (n j : ℕ) (M : ℝ) : Prop where
  toIsLevelLandauFactors : P.IsLevelLandauFactors n j M
  ringInverse_covariance : P.IsLevelCovarianceFactor n j M

variable {P} in
/-- The bound of `(Q Δ_𝖺⁻¹ Qᵀ)⁻¹` from the uniform bounds of the data of the Landau gauge. -/
theorem isLevelCovarianceFactor_of_isUniformLandau {c K : ℝ}
    (hu : ∀ p, IsUniformLandau c 16 (P.unitCurvature n j) (P.unitGradient n j) (P.unitAverage n j)
      (P.unitGaugeAverage n j) p) (hK : c⁻¹ * c⁻¹ ≤ K)
    (hK' : 4 * c⁻¹ ^ 3 * (2 * c⁻¹ ^ 2 * uniformLandauConst c 16 + c⁻¹ * 16) ≤ K) :
    P.IsLevelCovarianceFactor n j (5 * K) := by
  have hn (p) := (hu p).norm_ringInverse_averageCovarianceL_le.trans hK
  have hd (p) := (hu p).hasFDerivBound_ringInverse_averageCovarianceL.mono hK'
  have hp : MomentumPeriodic fun p ↦ (𝔤ᵣ).cellL 𝔤ᵣ (Ring.inverse (P.levelCovarianceSymbol n j p)) :=
    fun ℓ hℓ p ↦ by
      beta_reduce
      rw [P.momentumPeriodic_levelCovarianceSymbol n j ℓ hℓ p]
  have h2 (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) := norm_boxPosition_le_two b.2
  exact (IsRegularFactor.of_smul_phaseTwist hp zero_le_two zero_le_two h2 h2
    (P.ringInverse_averageCovarianceL_unit n j) hn hd).isSingularFactor.mono (le_of_eq (by ring))

/-- **The bounds of the operators of a step hold for all the levels with one constant**, which
depends on `L` and `G` only. -/
theorem exists_eventually_isLevelStepFactors [ConnectedSpace G.carrier] :
    ∃ M, 0 ≤ M ∧ ∀ᶠ P in regime G L, ∀ n j : ℕ, j ≤ n → P.IsLevelStepFactors n j M := by
  obtain ⟨M, hM, h⟩ := exists_eventually_isLevelLandauFactors (G := G) (L := L)
  obtain ⟨c, hc, hu⟩ := exists_eventually_isUniformLandau (G := G) (L := L)
  obtain ⟨K, hK, hK'⟩ : ∃ K, c⁻¹ * c⁻¹ ≤ K ∧
      4 * c⁻¹ ^ 3 * (2 * c⁻¹ ^ 2 * uniformLandauConst c 16 + c⁻¹ * 16) ≤ K :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hK0 : 0 ≤ K := (mul_self_nonneg _).trans hK
  refine ⟨M + 5 * K, by positivity, ?_⟩
  filter_upwards [h, hu] with P h hu n j hj
  have hL : ((L : ℝ) ^ (n + 1 - j))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast P.odd_L.pos))
  have hf := h n j (hj.trans n.le_succ)
  have hM' : M ≤ M + 5 * K := by linarith
  have hc : P.IsLevelCovarianceFactor n j (5 * K) := isLevelCovarianceFactor_of_isUniformLandau
    (fun p ↦ (hu n j (hj.trans n.le_succ) p).mono (by linarith)) hK hK'
  exact
    { toIsLevelLandauFactors :=
        { gaugeParameter := hf.gaugeParameter.mono hM'
          comp_gaugeParameter := hf.comp_gaugeParameter.mono hM'
          propagator := hf.propagator.mono hM'
          average := hf.average.mono hM'
          minimiser := hf.minimiser.mono hM' }
      ringInverse_covariance := IsSingularFactor.mono hc (by linarith) }

/-! ### The covariance along the current -/

namespace IsLevelStepFactors

variable {P} {M : ℝ}

/-- `a_j⁻² Q̄_j G₁(1, c) Q̄_jᵀ`, on the fields of the level `j`, has one-loop bounds. -/
theorem isOneLoopLevelBond_averageCovariance (h : P.IsLevelStepFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopLevelBond n (hj.trans n.le_succ) (hj.trans n.le_succ)
      (fun m B ↦ ((P.chainScales n m).spacing j ^ 2)⁻¹ • LinearMap.toContinuousLinearMap
        ((P.levelStepOperatorOne n m j hj
          (WithLp.toLp 2 (P.currentAverageField n m B))).averageCovariance
            (seqComp (P.chainLevelStep n m 1) j))) 0 1
      (6 * 30 * (6 * stepPropagatorConst G L M * 30)) := by
  have hQ := P.isOneLoopLevelBond_seqComp_chainLevelStep (n := n) (hj.trans n.le_succ) 1
  have hG := h.toIsLevelLandauFactors.isOneLoopBondBond_ringInverse_levelStepOperatorOne hj
  refine (hQ.comp (hG.comp hQ.adjoint le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).congr fun m _ B ↦ ?_
  beta_reduce
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  rfl

/-- The constant of the bounds of the inverse of the covariance of a step. -/
def _root_.CoreLean.WilsonLoop.stepCovarianceInvConst (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) (M : ℝ) : ℝ :=
  M + 4 * M ^ 2 * (6 * 30 * (6 * stepPropagatorConst G L M * 30)) +
    16 * M ^ 3 * (6 * 30 * (6 * stepPropagatorConst G L M * 30)) ^ 2

/-- **`(a_j⁻² Q̄_j G₁(1, c) Q̄_jᵀ)⁻¹` has one-loop bounds** (Supplement
`S-prop:current-terms`(d)). -/
theorem isOneLoopLevelBond_ringInverse_averageCovariance (h : P.IsLevelStepFactors n j M)
    (hj : j ≤ n) :
    P.IsOneLoopLevelBond n (hj.trans n.le_succ) (hj.trans n.le_succ)
      (fun m B ↦ Ring.inverse (((P.chainScales n m).spacing j ^ 2)⁻¹ •
        LinearMap.toContinuousLinearMap ((P.levelStepOperatorOne n m j hj
          (WithLp.toLp 2 (P.currentAverageField n m B))).averageCovariance
            (seqComp (P.chainLevelStep n m 1) j)))) 0 1 (stepCovarianceInvConst G L M) := by
  have hj' : j ≤ n + 1 := hj.trans n.le_succ
  have hL : (((L : ℝ) ^ j) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_pos (P.L_pow_pos j) 2).ne'
  have hr (m) := P.isComplexification_levelBondRep n m (.id _) j
  have hu (m) : IsUnit ((P.levelDeltaAOne n m j).averageCovariance
      (seqComp (P.chainLevelStep n m 1) j)) :=
    (P.isPositive_levelDeltaAOne hj').isUnit_averageCovariance (P.isUnit_levelDeltaAOne hj')
      (P.surjective_seqComp_chainLevelStep_one m hj')
  -- the covariance at the current `0`
  have h0 (m) : ((P.chainScales n m).spacing j ^ 2)⁻¹ • LinearMap.toContinuousLinearMap
      ((P.levelStepOperatorOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m
        0))).averageCovariance (seqComp (P.chainLevelStep n m 1) j)) =
      (((L : ℝ) ^ j) ^ 2)⁻¹ • LinearMap.toContinuousLinearMap
        ((P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j)) := by
    have ha := (P.chainScales n m).spacing_pos 0
    rw [map_zero, WithLp.toLp_zero, levelStepOperatorOne_zero,
      LinearMap.averageCovariance_smul (inv_ne_zero (pow_pos ha 2).ne'), inv_inv, map_smul,
      smul_smul, P.chainScales_spacing_sq n m j, mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_pos ha 2).ne', mul_one, pow_mul']
  have hG := P.isOneLoopLevelBond_ringInverse_smul hj'
    (fun m ↦ ((hr m).isIntertwiningMap_extendHom_iff (hr m)).1 (by
      rw [RealForm.extendHom_self]
      exact P.isIntertwiningMap_translation_extend_averageCovariance hj' m))
    hu (P.hasFibreSymbol_averageCovariance_levelDeltaAOne hj')
    (P.momentumPeriodic_levelCovarianceSymbol n j)
    (P.continuous_averageCovariance_levelDeltaASymbol hj')
    (P.isUnit_levelCovarianceSymbol hj') hL (w := 0) (M := M)
    (by rw [inv_inv]; exact h.ringInverse_covariance) 1
  have key := (h.isOneLoopLevelBond_averageCovariance hj).ringInverse_of_const
    (.of_forall fun m _ ↦ by
    beta_reduce
    rw [h0]
    exact IsUnit.smul (Units.mk0 _ hL) ((hu m).map (Module.End.toContinuousLinearMap _)))
    (hG.congr fun m _ _ ↦ by beta_reduce; rw [h0]) le_rfl le_rfl
  rw [zero_add, zero_add] at key
  exact key

/-- **The block term of the form of a step has one-loop bounds** along the current of a field of the
top lattice (Core `eq:unit-form`; Supplement `S-prop:current-terms`(d)), of the degree `0` and the
cost `1`, with a constant which depends on `G`, `L` and `M` only. -/
theorem isOneLoopFineBond_levelBlockTermOne (h : P.IsLevelStepFactors n j M) (hj : j ≤ n) :
    P.IsOneLoopFineBond n j hj (fun m B ↦ LinearMap.toContinuousLinearMap
      (P.levelBlockTermOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)))) 0 1
      (6 * 1 * (6 * stepCovarianceInvConst G L M * 1) + 1) := by
  have hu := P.isOneLoopVertexFamily_levelUnitForm1L2_symm hj 1
  have hE := h.isOneLoopLevelBond_ringInverse_averageCovariance hj
  have hid := IsOneLoopVertexFamily.id (E := LieSpace G.lieInput_of_compactSpace) (l := atTop)
    (c := fun m ↦ P.levelBondChart n m j hj) (e₀ := 𝔤ᵣ)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤) 1
  refine ((hu.comp (hE.comp hu.adjoint le_rfl le_rfl (add_zero 0)) le_rfl le_rfl
    (add_zero 0)).adjoint.sub hid).congr fun m _ B ↦ ?_
  have hL := (P.L_pow_pos (2 * j)).ne'
  let u := (P.levelUnitForm1L2 n m j hj).symm
  let q := seqComp (P.chainLevelStep n m 1) j
  let T := P.levelStepOperatorOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B))
  -- the covariance on the unit lattice is that of the level, transported
  have hc : P.levelStepCovarianceOne n m j hj (WithLp.toLp 2 (P.currentAverageField n m B)) =
      u.toLinearEquiv.conj (((P.chainScales n m).spacing j ^ 2)⁻¹ • T.averageCovariance q) := by
    have h1 : T.averageCovariance (P.levelLayerAverageAt n m j hj 1) =
        (((L : ℝ) ^ (2 * j))⁻¹ * ((L : ℝ) ^ (2 * j))⁻¹) •
          u.toLinearEquiv.conj (T.averageCovariance q) := by
      rw [levelLayerAverageAt_one, LinearMap.averageCovariance, LinearMap.averageCovariance]
      refine LinearMap.ext fun f ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearIsometryEquiv.adjoint_smul_comp]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul,
        LinearEquiv.conj_apply_apply]
      rfl
    have h2 : ((L : ℝ) ^ j) ^ 4 * (((L : ℝ) ^ (2 * j))⁻¹ * ((L : ℝ) ^ (2 * j))⁻¹) = 1 := by
      field_simp
      ring
    rw [levelStepCovarianceOne, h1, smul_smul (((L : ℝ) ^ j) ^ 4), h2, one_smul, map_smul]
  have hi : LinearMap.toContinuousLinearMap (P.levelBlockTermOne n m j hj
      (WithLp.toLp 2 (P.currentAverageField n m B))) =
        ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (u.toLinearEquiv.conj
          (Ring.inverse (((P.chainScales n m).spacing j ^ 2)⁻¹ • T.averageCovariance q)))) - 1 := by
    rw [levelBlockTermOne, hc, LinearEquiv.ringInverse_conj, map_sub]
    exact congrArg (· - 1) (LinearMap.adjoint_toContinuousLinearMap _).symm
  beta_reduce
  rw [hi]
  refine congrArg (ContinuousLinearMap.adjoint · - 1) ?_
  rw [← map_smul, ← LinearMap.toContinuousLinearMap_ringInverse]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf : ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
      u.toLinearEquiv.toLinearMap) f = u.symm f := ext_inner_right ℝ fun Y ↦
    (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (u.symm.inner_map_eq_flip f Y).symm
  exact congrArg (fun X ↦ u (Ring.inverse (((P.chainScales n m).spacing j ^ 2)⁻¹ •
    T.averageCovariance q) X)) hf

end IsLevelStepFactors

end CoreLean.WilsonLoop.ZeroCouplingSetting
