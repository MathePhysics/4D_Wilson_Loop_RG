module

public import CoreLean.WilsonLoop.Core.ChainSeqOperatorsOne
public import CoreLean.WilsonLoop.Core.FullSeqMinimiser
public import CoreLean.WilsonLoop.Core.LevelLandauExpansion

/-!
# The form `(Q G Qᵀ)⁻¹` of the levels is that of the Core's `(Q G_π Q^*)⁻¹`

Supplement `S-prop:top-level`(c) bounds the vertices of `(Q G Qᵀ)⁻¹ - 𝖺`, with `G⁻¹` of
`S-eq:pbg-propagators` at `U(B)` and its current, by the bounds of Core `thm:landau-operators`(iii),
(iv) for `(Q G_π Q^*)⁻¹`.  The operators of the levels (`levelLandauPrecision`) are written in the
units of a level and with the composites of the steps, those of the Core on a sequence of domains.
This file proves that they agree at the gauge fields near `1`, at every level `j ≤ n + 1`, the top
level included: on a full sequence of the order `j`,

`((Q G_π Q^*)⁻¹)_ℝ = a_j⁻² (Q̃ G Q̃ᵀ)⁻¹`,

read on the bonds of `T^{(j)}`.

## Main statements

* `ZeroCouplingSetting.landauPrecision_eq_smul_levelLandauPrecision`: the operator `Δ_𝖺 - Δ'_π` of a
  full sequence at spacing `1` is `L^{-2j} G⁻¹`.
* `ZeroCouplingSetting.compressL2_landauLayerInverse_eq_levelLandauPrecision`: the identity at a
  real pair of the Landau gauge where the steps preserve `𝔤`.
* `ZeroCouplingSetting.landauMinimiser_valL2_eq_levelLandauMinimiser`: there `H_π` is `L^{2j}` times
  the minimiser `H` of the level.
* `ZeroCouplingSetting.eventually_isRealLandauPair_and_bondAverageL2_eq_nhds_one`: the hypotheses of
  the two identities hold at the gauge fields near `1`.
* `ZeroCouplingSetting.eventually_compressL2_landauLayerInverse_eq_levelLandauPrecision`: **the
  identity at the gauge fields near `1`**, in the regime.

## References

* Supplement `S-eq:pbg-propagators`, `S-prop:top-level`(b), (c), `S-lem:top-taylor`(ii).
* Core `def:landau-operators`(ii), (iii), `thm:landau-operators`(iii), (iv).
-/

@[expose] public section

open Filter LinearMap
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceIndex SequenceAverages
  SequenceOperators WalkLocal WilsonLoop MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The block averages of the levels below the order of a full sequence preserve `𝔤`** where the
transports of the averages of the sequence lie in `G`. -/
theorem SequenceOperators.HasTransportsIn.qpStep_mem_lie {S : SeqDom} {p : ℕ}
    {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    {U : Config N (SequenceAverages.N0 S)} (hT : HasTransportsIn G S inN log U)
    (hG : G.LieInput) (h : S.IsFull p) {i : ℕ} (hi : i < p)
    {l : Form0 N (nn (hS S) S.mT S.k i)} (hl : ∀ x, l x ∈ G.lie)
    (y : Site (nn (hS S) S.mT S.k (i + 1))) :
    QpStep (hS S) S.mT S.k i (Mpow (hS S) S.mT S.k inN log U i) l y ∈ G.lie :=
  QpStep_mem_lie hG (fun y x ↦ hT (h.bptEquiv.symm 0) i (by rwa [h.bpt_scale]) y x) hl y

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

variable (P : ZeroCouplingSetting G L) {n m j : ℕ}
  (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R)

/-- **The pair `(U, J(U))` of a sequence of domains on the torus of the chain**, with `𝖺 = 1` and
the group mean of the setting. -/
abbrev chainLandauPair (U : Config N (P.chainScales n m).size) :
    PairConcrete.Data D.toSeqDom N :=
  pairData D.toSeqDom P.r (U.cast D.size_eq_N0)
    (current (aC D.toSeqDom) h𝔤 (U.cast D.size_eq_N0)) 1

variable {P D} {U : Config N (P.chainScales n m).size} (h : D.toSeqDom.IsFull j)

/-- **`G⁻¹` of the level `j` in the units of the spacing `1`** (Supplement `S-eq:pbg-propagators`):
it is `L^{2j}` times the operator of the spacing `1`, at the configurations with values in `G`. -/
theorem levelLandauPrecision_eq_smul_landauPrecision [ConnectedSpace G.carrier]
    (hU : LatticeKappa.IsGField G U) :
    P.levelLandauPrecision n m U j = ((L : ℝ) ^ j) ^ 2 • landauPrecision h𝔤 (P.towerConfig n m U)
      (seqComp (P.chainLevelStep n m U) j) (seqComp (P.chainLevelGaugeAverage n m U) j)
      (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j)) := by
  rw [landauPrecision, ← landauOperator_sub_hessianDifferenceOperator_smul (P.L_pow_pos j).ne'
    (isSymmetric_levelHessian h𝔤 _), P.pow_sq_mul_aseq_div, ← pow_mul, mul_comm j 2,
    mul_one_div_cancel (P.L_pow_pos _).ne', levelLandauPrecision_eq_landauOperator hU,
    levelUnitGaugeAction, chainLevelGaugeAction_zero, ← pow_mul, mul_comm j 2]

/-- **The operator `Δ_𝖺 - Δ'_π` of a full sequence is `G⁻¹` of the level** (Supplement
`S-eq:pbg-propagators`): at the spacing `1` it is `L^{-2j}` times the operator in the units of the
level `j`, where the averages are the composites of the steps. -/
theorem landauPrecision_eq_smul_levelLandauPrecision [ConnectedSpace G.carrier]
    (hd : (P.chainLandauPair D U).IsRealLandauPair h𝔤)
    (hQ : h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0) =
      seqComp (P.chainLevelStep n m U) j) :
    h.landauPrecision h𝔤 (P.chainLandauPair D U) =
      ((L : ℝ) ^ (2 * j))⁻¹ • P.levelLandauPrecision n m U j := by
  have hU : LatticeKappa.IsGField G U := (LatticeKappa.isGField_cast _).1 hd.isGField
  have hP : h.siteAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0) =
      seqComp (P.chainLevelGaugeAverage n m U) j :=
    h.siteAverageL2_eq_seqComp h𝔤 fun _ hi _ hl y ↦
      hd.hasTransportsIn.qpStep_mem_lie h𝔤 h hi hl y
  have hK : P.levelLandauPrecision n m U j =
      ((L : ℝ) ^ j) ^ 2 • h.landauPrecision h𝔤 (P.chainLandauPair D U) :=
    (levelLandauPrecision_eq_smul_landauPrecision hU).trans
      (congrArg (((L : ℝ) ^ j) ^ 2 • ·)
        (congrArg₂ (landauPrecision h𝔤 (P.towerConfig n m U) · · _ _) hQ hP).symm)
  rw [← pow_mul, mul_comm j 2] at hK
  exact (eq_inv_smul_iff₀ (P.L_pow_pos _).ne').2 hK.symm

/-- **`((Q G_π Q^*)⁻¹)_ℝ = a_j⁻² (Q̃ G Q̃ᵀ)⁻¹`** on a full sequence of the order `j` on the torus of
the chain, read on the bonds of `T^{(j)}` (Core `def:landau-operators`(iii); Supplement
`S-prop:top-level`(b)), at a real pair of the Landau gauge where the steps of the levels preserve
`𝔤`. -/
theorem compressL2_landauLayerInverse_eq_levelLandauPrecision [ConnectedSpace G.carrier]
    (hd : (P.chainLandauPair D U).IsRealLandauPair h𝔤)
    (hQ : h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0) =
      seqComp (P.chainLevelStep n m U) j) :
    compressL2 h𝔤 ((landauLayerInverse D.toSeqDom h𝔤 (U.cast D.size_eq_N0)).restrictScalars ℝ) =
      (h.lbondL2 h𝔤).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing j ^ 2)⁻¹ • (P.levelLandauPrecision n m U j).blockFormInverse
          (seqComp (P.chainLevelStep n m U) j)) := by
  have e : (h.landauPrecision h𝔤 (P.chainLandauPair D U)).blockFormInverse
      (h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0)) =
        ((L : ℝ) ^ (2 * j))⁻¹ •
          (P.levelLandauPrecision n m U j).blockFormInverse (seqComp (P.chainLevelStep n m U) j) :=
    (congrArg₂ LinearMap.blockFormInverse (landauPrecision_eq_smul_levelLandauPrecision h hd hQ)
      hQ).trans (blockFormInverse_smul (inv_ne_zero (P.L_pow_pos _).ne') _ _)
  refine (h.compressL2_retainedLayerInverseL_gpi hd).trans ?_
  rw [inv_chainScales_spacing_sq, mul_smul, ← D.a0_toSeqDom]
  exact congrArg (fun T ↦ (h.lbondL2 h𝔤).symm.toLinearEquiv.conj ((a0 D.toSeqDom ^ 2)⁻¹ • T)) e

/-- **The minimiser `H_π` of a full sequence of the order `j` is `L^{2j}` times the minimiser `H` of
the level** on the real fields (Core `def:landau-operators`(iii); Supplement `S-eq:pbg-propagators`,
`S-prop:top-level`(c)), read on the bonds of `T^{(j)}`, at a real pair of the Landau gauge where the
steps of the levels preserve `𝔤`. -/
theorem landauMinimiser_valL2_eq_levelLandauMinimiser [ConnectedSpace G.carrier]
    (hd : (P.chainLandauPair D U).IsRealLandauPair h𝔤)
    (hQ : h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0) =
      seqComp (P.chainLevelStep n m U) j) (w : LieSpace.L2 h𝔤 (LBond D.toSeqDom)) :
    landauMinimiser D.toSeqDom h𝔤 (U.cast D.size_eq_N0) (valL2 h𝔤 _ w) =
      valForm1L2 h𝔤 _ ((L : ℝ) ^ (2 * j) • P.levelLandauMinimiser n m U j (h.lbondL2 h𝔤 w)) := by
  have e : (h.landauPrecision h𝔤 (P.chainLandauPair D U)).constrainedMinimiser
      (h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (U.cast D.size_eq_N0)) =
        P.levelLandauMinimiser n m U j :=
    (congrArg₂ LinearMap.constrainedMinimiser
      (landauPrecision_eq_smul_levelLandauPrecision h hd hQ) hQ).trans
        (constrainedMinimiser_smul (inv_ne_zero (P.L_pow_pos _).ne') _ _)
  exact (h.dirichletHpi_valL2 hd w).trans (congrArg (fun T : _ →ₗ[ℝ] _ ↦
    valForm1L2 h𝔤 _ ((L : ℝ) ^ (2 * j) • T (h.lbondL2 h𝔤 w))) e)

variable (G L) in
/-- **The gauge fields near `1` are in the domain of the two identities**: in the regime, on every
torus of the chain and every full sequence of domains of an order `j`, for the gauge fields `U` in a
neighbourhood of `1`, the pair `(U, J(U))` is a real pair of the Landau gauge, and the averages of
the sequence are the composites of the steps of the levels. -/
theorem eventually_isRealLandauPair_and_bondAverageL2_eq_nhds_one [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ (n m : ℕ)
      (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) {j : ℕ}
      (h : D.toSeqDom.IsFull j), ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
        (P.chainLandauPair D U.toConfig).IsRealLandauPair h𝔤 ∧
          h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU
            (U.toConfig.cast D.size_eq_N0) = seqComp (P.chainLevelStep n m U.toConfig) j := by
  obtain ⟨M, -, H⟩ := DomainSeq.exists_eventually_isRealLandauPair_nhds_one (G := G) h𝔤 L
  filter_upwards [eventually_le_pow_e G L M] with P hP n m D j h
  have ht : Tendsto (fun U : GField G (P.chainScales n m).size ↦ U.toConfig.cast D.size_eq_N0)
      (𝓝 1) (𝓝 1) :=
    ((Config.continuous_cast _).comp GField.continuous_toConfig).tendsto' _ _ (by
      rw [Function.comp_apply, GField.toConfig_one, Config.cast_one])
  filter_upwards [H rfl D hP (by have := P.twentySeven_le_R; omega) P.isLogRadius,
    ht.eventually (eventually_Qstep_Mpow_mem_lie_nhds_one h𝔤 P.isLogRadius
      fun _ hi ↦ (P.chainScales n m).four_mul_blockRadius_add_four_le_nn hi)] with U hU hQ
  exact ⟨hU, h.bondAverageL2_eq_seqComp h𝔤 fun i hi ↦ hQ hU.isGField i (hi.trans_le h.le_k)⟩

variable (G L) in
/-- **`((Q G_π Q^*)⁻¹)_ℝ = a_j⁻² (Q̃ G Q̃ᵀ)⁻¹` at the gauge fields near `1`** (Core
`thm:landau-operators`(iv), Supplement `S-prop:top-level`(b)): in the regime, on every torus of the
chain and every full sequence of domains of an order `j ≤ n + 1`, for the gauge fields `U` in a
neighbourhood of `1`. -/
theorem eventually_compressL2_landauLayerInverse_eq_levelLandauPrecision
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ (n m : ℕ)
      (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) {j : ℕ}
      (h : D.toSeqDom.IsFull j), ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1,
        compressL2 h𝔤 ((landauLayerInverse D.toSeqDom h𝔤
            (U.toConfig.cast D.size_eq_N0)).restrictScalars ℝ) =
          (h.lbondL2 h𝔤).symm.toLinearEquiv.conj (((P.chainScales n m).spacing j ^ 2)⁻¹ •
            (P.levelLandauPrecision n m U.toConfig j).blockFormInverse
              (seqComp (P.chainLevelStep n m U.toConfig) j)) := by
  filter_upwards [eventually_isRealLandauPair_and_bondAverageL2_eq_nhds_one G L] with P H n m D j h
  filter_upwards [H n m D h] with U hU
  exact compressL2_landauLayerInverse_eq_levelLandauPrecision h hU.1 hU.2

end WilsonLoop.ZeroCouplingSetting

end CoreLean
