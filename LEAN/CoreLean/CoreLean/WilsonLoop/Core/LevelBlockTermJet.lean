module

public import CoreLean.WilsonLoop.Core.LevelBlockTermAt
public import CoreLean.WilsonLoop.Core.LevelCurrentTermBounds
public import CoreLean.WilsonLoop.Core.LevelStepPropagatorJet

/-!
# The block term of a step at the background has a one-loop mixed jet

The operator `(Q G₁(U(x), c(y)) Qᵀ)⁻¹ - 1` of the first term of Core `eq:unit-form`, at the
background `U(x)` and at the current `c(y) = Q_{n+1}ᵀ y`, on the lattice `T^{(j)}` with the spacing
`1` (Supplement `S-prop:current-terms`(b), (d)).  In the units of the level the covariance is
`Q̂ N̂⁻¹ Q̂ᵀ` for the average `Q̂` of the chain and the operator `N̂` of
`IsLevelLandauMixedJets.isOneLoopMixedJet_ringInverse_covariance`, transported by the isometry of
the two presentations of the bonds.  It is invertible near `(0, 0)`, where the form of the step is
real analytic (`eventually_regInvertible_levelUnitData`).

## Main statements

* `ZeroCouplingSetting.eventually_regInvertible_backgroundConfig`: the operators of the step are
  invertible near `(0, 0)`.
* `ZeroCouplingSetting.IsLevelLandauMixedJets.isOneLoopMixedJet_levelBlockTermAt`: the mixed jet.

## References

* Core `eq:unit-form`, `def:unit-form`(ii); Supplement `S-prop:current-terms`(b), (c), (d).
-/

@[expose] public section

open Filter ContinuousLinearMap Representation
open scoped Ring Topology InnerProductSpace

noncomputable section

/-- **The transpose of the inverse of the covariance of an average under a change of units**: for an
isometric equivalence `e` with `s Q = e q` and for `N = t T`, the operator
`(t⁻¹ s² Q T⁻¹ Qᵀ)⁻ᵀ` is the transpose of `e (q N⁻¹ qᵀ)⁻¹ eᵀ`. -/
theorem LinearIsometryEquiv.toContinuousLinearMap_adjoint_ringInverse_averageCovariance
    {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [CompleteSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
    [CompleteSpace F'] (e : F ≃ₗᵢ[ℝ] F') {T : Module.End ℝ E} {N : E →L[ℝ] E} {Q : E →ₗ[ℝ] F'}
    {q : E →L[ℝ] F} {s t : ℝ} (hQ : s • Q = e.toLinearEquiv.toLinearMap ∘ₗ q.toLinearMap)
    (ht : t ≠ 0) (hN : t • LinearMap.toContinuousLinearMap T = N) :
    LinearMap.toContinuousLinearMap (LinearMap.adjoint
        (t⁻¹ • s ^ 2 • T.averageCovariance Q)⁻¹ʳ) =
      adjoint (LinearMap.toContinuousLinearMap e.toLinearEquiv.toLinearMap ∘L
        (Ring.inverse (q ∘L Ring.inverse N ∘L adjoint q) ∘L
          adjoint (LinearMap.toContinuousLinearMap e.toLinearEquiv.toLinearMap))) := by
  have h1 : t⁻¹ • s ^ 2 • T.averageCovariance Q =
      e.toLinearEquiv.conj (t⁻¹ • T.averageCovariance q.toLinearMap) := by
    rw [_root_.map_smul, LinearMap.averageCovariance, e.smul_comp_comp_adjoint_eq_conj _ hQ]
    rfl
  have h2 : LinearMap.toContinuousLinearMap (t⁻¹ • T.averageCovariance q.toLinearMap) =
      q ∘L Ring.inverse N ∘L adjoint q := by
    rw [← hN, Ring.inverse_smul ht, ← LinearMap.toContinuousLinearMap_ringInverse, smul_comp,
      comp_smul, _root_.map_smul]
    rfl
  rw [h1, LinearEquiv.ringInverse_conj, ← h2, ← LinearMap.toContinuousLinearMap_ringInverse]
  refine (LinearMap.adjoint_toContinuousLinearMap _).symm.trans (congrArg adjoint ?_)
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf : adjoint (LinearMap.toContinuousLinearMap e.toLinearEquiv.toLinearMap) f = e.symm f :=
    ext_inner_right ℝ fun Y ↦
      (ContinuousLinearMap.adjoint_inner_left _ _ _).trans (e.symm.inner_map_eq_flip f Y).symm
  exact congrArg (fun X ↦ e (Ring.inverse (t⁻¹ • T.averageCovariance q.toLinearMap) X)) hf.symm

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable (P) in
open scoped Matrix.Norms.L2Operator in
/-- **The operators of the step are invertible at the background near `(0, 0)`** (Supplement
`S-prop:current-terms`(c)), for the currents `c` of an analytic family which vanishes at `0`. -/
theorem eventually_regInvertible_of_analyticAt {n m j : ℕ} (hj : j ≤ n)
    {c : P.TopFieldPair n m → P.LevelCurrents n m j hj} (hc : AnalyticAt ℝ c 0) (hc0 : c 0 = 0) :
    ∀ᶠ p in 𝓝 0, (P.levelUnitData n m j hj (P.chainLandauConfig n m p.1)).pair.RegInvertible h𝔤
      (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) (c p)) := by
  have hU : Config.AnalyticFamilyAt
      (fun p : P.TopFieldPair n m ↦ P.chainLandauConfig n m p.1) 0 := fun σ w ↦
    (P.analyticAt_chainLandauConfig n m σ w).comp_of_eq analyticAt_fst rfl
  have hv : AnalyticAt ℝ (fun p ↦ LieSpace.valForm1L2 h𝔤
      (SequenceAverages.N0 (P.levelSeq n m j hj)) (c p)) 0 :=
    ((LieSpace.valForm1L2 h𝔤
      (SequenceAverages.N0 (P.levelSeq n m j hj))).toContinuousLinearMap.analyticAt _).comp hc
  have hv0 : LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) (c 0) = 0 := by
    rw [hc0, map_zero]
  exact eventually_regInvertible_levelUnitData hj hU (P.chainLandauConfig_zero n m) hv hv0

variable (P) in
/-- **The operators of the step are invertible at the background near `(0, 0)`** (Supplement
`S-prop:current-terms`(c)). -/
theorem eventually_regInvertible_backgroundConfig (n m j : ℕ) (hj : j ≤ n) :
    ∀ᶠ p : P.TopFieldPair n m in 𝓝 0,
      (P.levelUnitDataAt n m j hj (P.backgroundConfig n m p.1)).pair.RegInvertible h𝔤
        (LieSpace.valForm1L2 h𝔤 _ (P.freeCurrent n m p.2)) := by
  let c : P.TopFieldPair n m →L[ℝ] P.LevelCurrents n m j hj :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.toContinuousLinearMap ∘L
      P.currentAverageField n m ∘L ContinuousLinearMap.snd ℝ _ _
  refine (P.eventually_regInvertible_of_analyticAt hj (c.analyticAt 0) (map_zero c)).mono
    fun p hp ↦ ?_
  have e : (P.towerConfig n m (P.chainLandauConfig n m p.1)).cast
      (P.chainScales n m).size_eq_nn.symm = P.chainLandauConfig n m p.1 :=
    (Config.cast_cast _ _ _).trans (Config.cast_rfl _)
  exact Eq.subst (motive := fun V ↦ (P.levelUnitData n m j hj V).pair.RegInvertible h𝔤
    (LieSpace.valForm1L2 h𝔤 (SequenceAverages.N0 (P.levelSeq n m j hj)) (c p))) e.symm hp

/-- **The block term of the step in the units of the level**: `(Q̂ N̂⁻¹ Q̂ᵀ)⁻ᵀ - 1`, transported to
the unit lattice, with the operator `N̂` of the step in the units of the level
(`IsRealLevelConfig.smul_levelStepOperatorAt`). -/
theorem IsRealLevelConfig.toContinuousLinearMap_levelBlockTermAt {m : ℕ} {hj : j ≤ n}
    {p : P.TopFieldPair n m} (h : P.IsRealLevelConfig hj (P.backgroundConfig n m p.1))
    (hU : seqComp (P.chainLevelStep n m (P.chainLandauConfig n m p.1)) j =
      LieSpace.compressForm1L2 h𝔤 ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        MultiscaleAverages.Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU
            (P.backgroundConfig n m p.1) j).restrictScalars ℝ)) :
    LinearMap.toContinuousLinearMap
        (P.levelBlockTermAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)) =
      adjoint (LinearMap.toContinuousLinearMap (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L
        (Ring.inverse (P.levelAverageFamily n m j p.1 ∘L Ring.inverse
          (P.unitLandauOperator n m j p.1 + P.stepCurrentPart n m j hj p) ∘L
            adjoint (P.levelAverageFamily n m j p.1)) ∘L
          adjoint (LinearMap.toContinuousLinearMap
            (P.levelUnitForm1L2 n m j hj).symm.toLinearMap))) - 1 := by
  have ht : ((L : ℝ) ^ j * (P.chainScales n m).spacing 0) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_pos (P.L_pow_pos j) ((P.chainScales n m).spacing_pos 0)).ne'
  have hs : (P.chainScales n m).spacing j ^ 2 =
      ((L : ℝ) ^ j * (P.chainScales n m).spacing 0) ^ 2 := by
    rw [P.chainScales_spacing_sq, mul_pow, ← pow_mul, mul_comm 2 j]
  have h' := (P.levelUnitForm1L2 n m j
    hj).symm.toContinuousLinearMap_adjoint_ringInverse_averageCovariance
      (q := P.levelAverageFamily n m j p.1) (P.smul_levelLayerAverageAt_towerConfig (hj := hj) hU)
      ht (h.smul_levelStepOperatorAt hU)
  rw [levelBlockTermAt, map_sub, levelStepCovarianceAt, hs,
    show ((L : ℝ) ^ j) ^ 4 = ((L : ℝ) ^ (2 * j)) ^ 2 by ring]
  exact congrArg (· - 1) h'

/-- **The block term of the step at the background has a one-loop mixed jet** (Core `eq:unit-form`,
Supplement `S-prop:current-terms`(b), (d)), of the degree `0` and the cost `1` of an insertion, if
the part `W(x, y)` of the operator of the step has one. -/
theorem IsLevelLandauMixedJets.isOneLoopMixedJet_levelBlockTermAt {γ M M' : ℝ} {hj' : j ≤ n + 1}
    (h : P.IsLevelLandauMixedJets n j hj' γ M) (hj : j ≤ n)
    (hJ : ∀ m, P.levelCurrentAt n m (P.backgroundConfig n m 0) = 0)
    (hr : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0, P.IsRealLevelConfig hj (P.backgroundConfig n m x))
    (hU : ∀ m, ∀ᶠ x in 𝓝 0, seqComp (P.chainLevelStep n m (P.chainLandauConfig n m x)) j =
      LieSpace.compressForm1L2 h𝔤 ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        MultiscaleAverages.Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT
          (P.chainScales n m).k (Average.InBall P.r) Average.logU
            (P.backgroundConfig n m x) j).restrictScalars ℝ))
    (hW : P.IsBondBondMixedJet n (fun m p ↦ P.stepCurrentPart n m j hj p) 0 1 M') :
    IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.levelBondChart n m j hj)
      𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j) (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
        (P.levelBlockTermAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2))) 0 1
      (6 * 1 * (6 * (coerciveInverseJetConst γ (6 * M *
        (6 * (6 * coerciveInverseJetConst 1 (1 + 6 * M * M') * M) * M))) * 1) + 1) := by
  have hu := (P.isOneLoopVertexFamily_levelUnitForm1L2_symm hj 1).isOneLoopMixedJet_snd
  have hE := h.isOneLoopMixedJet_ringInverse_covariance hj hJ hW
  have hid := (IsOneLoopVertexFamily.id (E := LieSpace G.lieInput_of_compactSpace) (l := atTop)
    (c := fun m ↦ P.levelBondChart n m j hj) (e₀ := 𝔤ᵣ)
    (fun m ↦ isComplexification_bondTranslationRep (P.levelFineSiteHom n m j) h𝔤)
      1).isOneLoopMixedJet_snd
  have h1 := hE.comp hu.adjoint le_rfl le_rfl (add_zero 0)
  have h2 := (hu.comp h1 le_rfl le_rfl (add_zero 0)).adjoint
  have h3 := h2.sub hid
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hr] with m hm _
  filter_upwards [eventually_fst hm, eventually_fst (hU m)] with p hp hUp
  exact hp.toContinuousLinearMap_levelBlockTermAt hUp

end CoreLean.WilsonLoop.ZeroCouplingSetting
