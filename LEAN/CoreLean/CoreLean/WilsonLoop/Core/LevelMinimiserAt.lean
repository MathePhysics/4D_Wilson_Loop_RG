module

public import CoreLean.WilsonLoop.Core.LevelCurrentTerm
public import CoreLean.WilsonLoop.Core.LevelLandauAnalytic
public import CoreLean.WilsonLoop.Core.LevelStepOperatorAt

/-!
# The minimiser `H` of a level near the trivial configuration

The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` of Core `def:landau-operators`(ii) at a configuration `V`
near `1`, on the `𝔤`-valued functions (`levelMinimiserAt`), is a right inverse of the average
`Q(V)`, and it is real analytic along real analytic families of configurations through `1`.  These
are the properties of `H` which its first derivative in the background rests on (Supplement
`S-prop:current-terms`(d)).

## Main statements

* `ZeroCouplingSetting.IsRealLevelConfig.levelLayerAverageAt_comp_eq_id`: an operator on the
  `𝔤`-valued functions is a right inverse of `Q(V)`, if it is the restriction of one on the matrix
  valued functions.
* `ZeroCouplingSetting.IsRealLevelConfig.levelLayerAverageAt_comp_levelMinimiserAt`: `Q H = 1`.
* `ZeroCouplingSetting.analyticAt_levelMinimiserAt`: the analyticity.

## References

* Core `def:landau-operators`(ii), `thm:landau-operators`(i); Supplement
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete SequenceAverages
  SequenceIndex SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}

local notation "h𝔤" => G.lieInput_of_compactSpace

namespace IsRealLevelConfig

variable {V : Config N (P.levelSize n m 0)} (h : P.IsRealLevelConfig hj V)
include h

/-- **A right inverse of the average `Q(V)` on the `𝔤`-valued functions** (Core
`def:landau-operators`(ii), (iv)): if `T` is a right inverse on the functions with values in
`𝔤^c` and is `H` on the `𝔤`-valued ones, then `Q(V) H = 1`. -/
theorem levelLayerAverageAt_comp_eq_id
    {T : (LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))}
    {H : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))}
    (hT : ∀ B, T (valL2 h𝔤 (LBond (P.levelSeq n m j hj)) B) =
      valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj))
        (H (P.levelLayerIsometry n m j hj B)))
    (hQ : ∀ B, piFun h𝔤 (LBond (P.levelSeq n m j hj)) (Qseq (P.levelSeq n m j hj)
        (P.levelUnitDataAt n m j hj V).pair.inN (P.levelUnitDataAt n m j hj V).pair.log
          (P.levelUnitDataAt n m j hj V).pair.U (T (valL2 h𝔤 _ B))) =
      piFun h𝔤 (LBond (P.levelSeq n m j hj)) (valL2 h𝔤 _ B)) :
    P.levelLayerAverageAt n m j hj V ∘ₗ H = LinearMap.id := by
  have hQ' : PreservesLie G (Qseq (P.levelSeq n m j hj) (P.levelUnitDataAt n m j hj V).pair.inN
      (P.levelUnitDataAt n m j hj V).pair.log (P.levelUnitDataAt n m j hj V).pair.U ∘ₗ
        (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
          (Site (P.levelSize n m 0))).toLinearMap) := by
    rw [P.levelUnitDataAt_pair_U n m j hj V]
    exact h.preservesLie_Qseq
  refine LinearMap.ext fun f ↦ ?_
  let B := (P.levelLayerIsometry n m j hj).symm f
  have hB : P.levelLayerIsometry n m j hj B = f :=
    (P.levelLayerIsometry n m j hj).apply_symm_apply f
  have h3 : Qseq (P.levelSeq n m j hj) (P.levelUnitDataAt n m j hj V).pair.inN
      (P.levelUnitDataAt n m j hj V).pair.log (P.levelUnitDataAt n m j hj V).pair.U
        (T (valL2 h𝔤 _ B)) =
      valL2 h𝔤 _ (layerAverageL2 (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair.inN
        (P.levelUnitDataAt n m j hj V).pair.log (P.levelUnitDataAt n m j hj V).pair.U (H f)) := by
    rw [hT, hB]
    exact (P.levelUnitDataAt n m j hj V).pair.qseq_valForm1L2 h𝔤 hQ' _
  have h4 := (congrArg (piFun h𝔤 (LBond (P.levelSeq n m j hj))) h3).symm.trans (hQ B)
  rw [piFun_valL2, piFun_valL2] at h4
  have h5 := (projL2_valL2 _).symm.trans ((congrArg (projL2 h𝔤 _) h4).trans (projL2_valL2 _))
  exact (congrArg (P.levelLayerIsometry n m j hj) h5).trans hB

/-- **`Q(V) H(V) = 1`**: the average of the minimiser (Core `def:landau-operators`(ii)). -/
theorem levelLayerAverageAt_comp_levelMinimiserAt :
    P.levelLayerAverageAt n m j hj V ∘ₗ P.levelMinimiserAt n m j hj V = LinearMap.id :=
  h.levelLayerAverageAt_comp_eq_id (P.Hpi_levelUnitDataAt_valL2 hj h.agreesWithHolomorphic
    h.retainedLandauRealAt h.innerLandauInvertible) fun B ↦
      Q_Hop (piFun_idem h𝔤 (LBond (P.levelSeq n m j hj)))
        h.innerLandauInvertible.isUnit_qseq_gpi_qseqStar (valL2 h𝔤 _ B)

end IsRealLevelConfig

open scoped Matrix.Norms.L2Operator in
/-- **`H(V)` is real analytic in the configuration near `1`** (Core `thm:landau-operators`(i),
Supplement `S-prop:current-terms`(d)): along a real analytic family `U(p)` of configurations of the
torus through `1` whose values near the base point have the properties of `IsRealLevelConfig`. -/
theorem analyticAt_levelMinimiserAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
    {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1)
    (hr : ∀ᶠ p in 𝓝 p₀, P.IsRealLevelConfig hj (P.towerConfig n m (U p))) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap
      (P.levelMinimiserAt n m j hj (P.towerConfig n m (U p)))) p₀ := by
  let U' : E → Config N (P.chainScales n m).size := fun p ↦
    (P.towerConfig n m (U p)).cast (P.chainScales n m).size_eq_nn.symm
  have hU' : U' = U := funext fun p ↦ (Config.cast_cast _ _ _).trans (Config.cast_rfl _)
  have hH (μ : LBond (P.levelSeq n m j hj) → Matrix (Fin N) (Fin N) ℂ) :
      AnalyticAt ℝ (F := Form1 N (SequenceAverages.N0 (P.levelSeq n m j hj))) (fun p ↦
        Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj (U' p)).pair μ) p₀ := by
    simp only [levelUnitData_pair_eq_withPair]
    exact (inputsAnalyticAt_levelUnitData_pair hj (hU' ▸ hU) (hU' ▸ h1)).analyticAt_hpi_apply _
      (by rw [hU', h1]; exact P.innerLandauInvertible_levelUnitData_one n m j hj) μ
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  have ha := ((LinearMap.toContinuousLinearMap (projForm1L2 h𝔤
    (SequenceAverages.N0 (P.levelSeq n m j hj)))).analyticAt _).comp
      (hH (valL2 h𝔤 (LBond (P.levelSeq n m j hj)) ((P.levelLayerIsometry n m j hj).symm f)))
  refine ha.congr ?_
  filter_upwards [hr] with p hp
  have hT : Hpi (P.levelSeq n m j hj) h𝔤
      (P.levelUnitDataAt n m j hj (P.towerConfig n m (U p))).pair =
        Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj (U' p)).pair := rfl
  have e := (LinearMap.congr_fun hT (valL2 h𝔤 (LBond (P.levelSeq n m j hj))
    ((P.levelLayerIsometry n m j hj).symm f))).symm.trans
      (P.Hpi_levelUnitDataAt_valL2 hj hp.agreesWithHolomorphic hp.retainedLandauRealAt
        hp.innerLandauInvertible ((P.levelLayerIsometry n m j hj).symm f))
  have e' := (congrArg (projForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj))) e).trans
    (projForm1L2_valForm1L2 _)
  have hf : (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm)
      ((P.levelLayerIsometry n m j hj).symm f) = f :=
    (P.levelLayerIsometry n m j hj).apply_symm_apply f
  rw [hf] at e'
  exact e'

end CoreLean.WilsonLoop.ZeroCouplingSetting
