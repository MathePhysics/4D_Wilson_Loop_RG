module

public import CoreLean.WilsonLoop.Core.LevelMinimiserAt
public import CoreLean.WilsonLoop.Core.StepFormTermsAnalytic

/-!
# The minimiser `H₁` of a level near the trivial configuration

At a configuration `V` near `1` where the inverses of Core `def:landau-operators`(iv) exist, the
operator `H₁(V, 𝐉(V))` of the pair of a level is `levelG1MinimiserAt` on the `𝔤`-valued functions.
It is a right inverse of the average `Q(V)`, it is real analytic along real analytic families
through `1`, and at `1` it is the minimiser `H` of Core `def:landau-operators`(iii).  So the second
term `⟨H₁ h C̃^{(2)}(B, B'), c⟩` of Core `eq:unit-form` in a free current `c` is the form of
`levelCurrentTermAt` (Supplement `S-prop:current-terms`(b)).

## Main statements

* `ZeroCouplingSetting.IsRealLevelConfig.stepH1_levelUnitDataAt_valL2`.
* `ZeroCouplingSetting.IsRealLevelConfig.levelLayerAverageAt_comp_levelG1MinimiserAt`: `Q H₁ = 1`.
* `ZeroCouplingSetting.levelG1MinimiserAt_one`: `H₁(1) = H(1)`.
* `ZeroCouplingSetting.IsRealLevelConfig.reFormL2Operator_unitFormCurrentWith_stepH1`: the operator
  of the current term.
* `ZeroCouplingSetting.analyticAt_levelG1MinimiserAt`: the analyticity.

## References

* Core `def:landau-operators`(iii), (iv), `thm:landau-operators`(i), `eq:unit-form`; Supplement
  `S-prop:current-terms`(b), (d).
-/

@[expose] public section

open Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices PairConcrete
  SequenceAverages SequenceIndex SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}

local notation "h𝔤" => G.lieInput_of_compactSpace

omit [CompactSpace G.carrier] in
/-- **`H₁` reads only the projection of a function onto `𝔤^c`** (Core
`def:landau-operators`(iv)). -/
theorem _root_.CoreLean.PairConcrete.apply_piFun_of_eq_H1 {S : SeqDom} {hG : G.LieInput}
    {d : PairConcrete.Data S N}
    {T : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
    (h : T = H1 S hG d) (C : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    T (piFun hG (LBond S) C) = T C := by
  rw [h]
  simp only [H1, Hop, LinearMap.comp_apply, cinv_P (piFun_idem hG (LBond _))]

/-- **`H₁ = H` at the trivial configuration**, where the current vanishes (Core
`def:landau-operators`(iii), (iv)). -/
theorem levelG1MinimiserAt_one :
    P.levelG1MinimiserAt n m j hj 1 = P.levelMinimiserAt n m j hj 1 := by
  rw [levelG1MinimiserAt, levelMinimiserAt, levelGpiInverseAt_one, levelG1InverseAt_one]

namespace IsRealLevelConfig

variable {V : Config N (P.levelSize n m 0)} (h : P.IsRealLevelConfig hj V)
include h

/-- `H₁(V, 𝐉(V))` with the inverses of the step is that of Core `def:landau-operators`(iv). -/
theorem stepH1_levelUnitDataAt [ConnectedSpace G.carrier]
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤) :
    (P.levelUnitDataAt n m j hj V).pair.stepH1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.J =
      H1 (P.levelSeq n m j hj) h𝔤 (P.levelUnitDataAt n m j hj V).pair := by
  have hU (μ : Fin 4) (x : Site (SequenceAverages.N0 (P.levelSeq n m j hj))) :
      (P.levelUnitDataAt n m j hj V).pair.U μ x ∈ G.complexified := by
    rw [P.levelUnitDataAt_pair_U n m j hj V]
    exact G.carrier_le_complexified (h.isGField μ x)
  have hJ : (P.levelUnitDataAt n m j hj V).pair.J =
      current (aC (P.levelSeq n m j hj)) h𝔤 (P.levelUnitDataAt n m j hj V).pair.U :=
    DomainSeq.stepData_J_current h𝔤 (P.levelTorus n m j hj) P.r (Nat.succ_le_succ hj) _
  exact Data.stepH1_current_eq_H1 hU hJ hK

/-- **`H₁(V, 𝐉(V))` on the `𝔤`-valued functions** is `levelG1MinimiserAt`, the bonds of the layer
read on the unit lattice of the level. -/
theorem stepH1_levelUnitDataAt_valL2 [ConnectedSpace G.carrier]
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    (B : LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj))) :
    (P.levelUnitDataAt n m j hj V).pair.stepH1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.J
        (valL2 h𝔤 (LBond (P.levelSeq n m j hj)) B) =
      valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj))
        (P.levelG1MinimiserAt n m j hj V (P.levelLayerIsometry n m j hj B)) :=
  (LinearMap.congr_fun (h.stepH1_levelUnitDataAt hK) _).trans
    (P.H1_levelUnitDataAt_valL2 hj h.agreesWithHolomorphic h.retainedLandauRealAt hK B)

/-- **`Q(V) H₁(V) = 1`**: the average of the minimiser (Core `def:landau-operators`(iv)). -/
theorem levelLayerAverageAt_comp_levelG1MinimiserAt
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤) :
    P.levelLayerAverageAt n m j hj V ∘ₗ P.levelG1MinimiserAt n m j hj V = LinearMap.id :=
  h.levelLayerAverageAt_comp_eq_id (P.H1_levelUnitDataAt_valL2 hj h.agreesWithHolomorphic
    h.retainedLandauRealAt hK) fun B ↦
      Q_Hop (piFun_idem h𝔤 (LBond (P.levelSeq n m j hj))) hK.isUnit_QG1Q (valL2 h𝔤 _ B)

/-- **The operator of the current term `⟨H₁ h C̃^{(2)}(B, B'), c⟩`** of Core `eq:unit-form` at a
configuration `V` near `1`, in a free current `c` (Supplement `S-prop:current-terms`(b)). -/
theorem reFormL2Operator_unitFormCurrentWith_stepH1 [ConnectedSpace G.carrier]
    (hK : (P.levelUnitDataAt n m j hj V).pair.LandauInvertible (S := P.levelSeq n m j hj) h𝔤)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    reFormL2Operator h𝔤 (unitFormCurrentWith (P.levelUnitDataAt n m j hj V)
        ((P.levelUnitDataAt n m j hj V).pair.stepH1 h𝔤 (P.levelUnitDataAt n m j hj V).pair.J)
        (valForm1L2 h𝔤 _ c)) =
      P.levelCurrentTermAt n m j hj V (P.levelG1MinimiserAt n m j hj V) c := by
  exact P.reFormL2Operator_unitFormCurrentWith_levelUnitDataAt hj V
    (h.stepH1_levelUnitDataAt_valL2 hK) (apply_piFun_of_eq_H1 (h.stepH1_levelUnitDataAt hK)) c

end IsRealLevelConfig

variable (P n m j) in
/-- The data of a level read a configuration of the chain through the tower and back. -/
theorem cast_towerConfig (U : Config N (P.chainScales n m).size) :
    (P.towerConfig n m U).cast (P.chainScales n m).size_eq_nn.symm = U :=
  (Config.cast_cast _ _ _).trans (Config.cast_rfl _)

/-- **The inverses of Core `def:landau-operators`(iv) exist near `1`** along a real analytic family
of configurations. -/
theorem eventually_landauInvertible_levelUnitDataAt_towerConfig {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p₀ : E} {U : E → Config N (P.chainScales n m).size}
    (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1) :
    ∀ᶠ p in 𝓝 p₀, (P.levelUnitDataAt n m j hj (P.towerConfig n m (U p))).pair.LandauInvertible
      (S := P.levelSeq n m j hj) h𝔤 :=
  (P.eventually_landauInvertible_levelUnitData_of_tendsto n m j hj
    (Config.AnalyticFamilyAt.tendsto hU h1)).mono fun p hp ↦
      Eq.subst (motive := fun V ↦ (P.levelUnitData n m j hj V).pair.LandauInvertible
        (S := P.levelSeq n m j hj) h𝔤) (P.cast_towerConfig n m (U p)).symm hp

open scoped Matrix.Norms.L2Operator in
/-- **`H₁(V)` is real analytic in the configuration near `1`** (Core `thm:landau-operators`(i),
Supplement `S-prop:current-terms`(d)): along a real analytic family `U(p)` of configurations of the
torus through `1` whose values near the base point are in `G` and have the properties of
`IsRealLevelConfig`. -/
theorem analyticAt_levelG1MinimiserAt [ConnectedSpace G.carrier] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
    {U : E → Config N (P.chainScales n m).size} (hU : Config.AnalyticFamilyAt U p₀) (h1 : U p₀ = 1)
    (hr : ∀ᶠ p in 𝓝 p₀, P.IsRealLevelConfig hj (P.towerConfig n m (U p))) :
    AnalyticAt ℝ (fun p ↦ LinearMap.toContinuousLinearMap
      (P.levelG1MinimiserAt n m j hj (P.towerConfig n m (U p)))) p₀ := by
  let U' : E → Config N (P.chainScales n m).size := fun p ↦
    (P.towerConfig n m (U p)).cast (P.chainScales n m).size_eq_nn.symm
  have hU' : U' = U := funext fun p ↦ P.cast_towerConfig n m (U p)
  have hUc : ∀ᶠ p in 𝓝 p₀, ∀ σ w, U' p σ w ∈ G.complexified := hr.mono fun p hp σ w ↦ by
    change (P.towerConfig n m (U p)).cast _ σ w ∈ _
    rw [Config.cast_apply_eq]
    exact G.carrier_le_complexified (hp.isGField _ _)
  refine analyticAt_toContinuousLinearMap_iff.2 fun f ↦ ?_
  have ha := ((LinearMap.toContinuousLinearMap (projForm1L2 h𝔤
    (SequenceAverages.N0 (P.levelSeq n m j hj)))).analyticAt _).comp
      (analyticAt_stepH1_levelUnitData hj (U := U') (hU' ▸ hU) (hU' ▸ h1) hUc
        (valL2 h𝔤 (LBond (P.levelSeq n m j hj)) ((P.levelLayerIsometry n m j hj).symm f)))
  refine ha.congr ?_
  filter_upwards [hr, eventually_landauInvertible_levelUnitDataAt_towerConfig (hj := hj) hU h1]
    with p hp hK
  have hT : (P.levelUnitDataAt n m j hj (P.towerConfig n m (U p))).pair.stepH1 h𝔤
      (P.levelUnitDataAt n m j hj (P.towerConfig n m (U p))).pair.J =
        (P.levelUnitData n m j hj (U' p)).pair.stepH1 h𝔤 (P.levelUnitData n m j hj (U' p)).J := rfl
  have e := (LinearMap.congr_fun hT (valL2 h𝔤 (LBond (P.levelSeq n m j hj))
    ((P.levelLayerIsometry n m j hj).symm f))).symm.trans
      (hp.stepH1_levelUnitDataAt_valL2 hK ((P.levelLayerIsometry n m j hj).symm f))
  have e' := (congrArg (projForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj))) e).trans
    (projForm1L2_valForm1L2 _)
  rw [LinearIsometryEquiv.apply_symm_apply] at e'
  exact e'

end CoreLean.WilsonLoop.ZeroCouplingSetting
