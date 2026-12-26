module

public import CoreLean.WilsonLoop.Core.LevelBlockTermJet
public import CoreLean.WilsonLoop.Core.LevelRegularStepGammaAt

/-!
# The operator of the step at the background as a one-loop mixed jet

The operator `Γ̃^{(j)}(U(x), c(y))` of the step with the regular gauge parameter, at the background
`U(x)` and the free current `c(y) = Q_{n+1}ᵀ y` of two fields of the top lattice, has one-loop
bounds to the first order in `x` and in `y` (Supplement `S-prop:current-terms`(d)), if the three
terms of Core `eq:unit-form` and the map `C` of the star bonds have.  It is the symmetric part of
`C(V)ᵀ B̃(V, c) C(V)` near `0` (`IsRealLevelConfig.levelRegularStepGamma_eq`).

## Main statements

* `ZeroCouplingSetting.eventually_levelRegularStepGamma_eq_levelRegularFactorAt`.
* `ZeroCouplingSetting.isOneLoopMixedJet_levelCurrentTermAt`: the current term, from its pairing.
* `ZeroCouplingSetting.isOneLoopMixedJet_levelRegularFactorAt`,
  `ZeroCouplingSetting.isOneLoopMixedJet_levelRegularStepGamma`.

## References

* Supplement `S-prop:current-terms`(b), (d); Core `eq:unit-form`, `def:unit-walks`(iii).
-/

@[expose] public section

open Filter Representation AddAction ContinuousLinearMap
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **Near `(0, 0)` the operator of the step at the background is the symmetric part of
`C(V)ᵀ B̃(V, c) C(V)`** (Core `def:unit-walks`(iii), Supplement `S-prop:current-terms`(b)). -/
theorem eventually_levelRegularStepGamma_eq_levelRegularFactorAt [ConnectedSpace G.carrier]
    {m : ℕ} (hj : j ≤ n) (hU : Config.AnalyticFamilyAt (P.chainLandauConfig n m) 0)
    (hr : ∀ᶠ x in 𝓝 0, P.IsRealLevelConfig hj (P.backgroundConfig n m x)) :
    ∀ᶠ p : P.TopFieldPair n m in 𝓝 0,
      P.levelRegularStepGamma n m j hj (P.chainLandauConfig n m p.1) (P.freeCurrent n m p.2) =
        (2 : ℝ)⁻¹ • (P.levelRegularFactorAt n m j hj (P.backgroundConfig n m p.1)
            (P.freeCurrent n m p.2) +
          (P.levelRegularFactorAt n m j hj (P.backgroundConfig n m p.1)
            (P.freeCurrent n m p.2)).adjoint) := by
  have h1 := P.chainLandauConfig_zero n m
  have hG : ∀ᶠ x in 𝓝 0, LatticeKappa.IsGField G (P.chainLandauConfig n m x) :=
    hr.mono fun x hx σ w ↦ by
      have h : (P.backgroundConfig n m x).cast (P.chainScales n m).size_eq_nn.symm σ w ∈
          G.carrier := by
        rw [Config.cast_apply_eq]
        exact hx.isGField _ _
      rwa [P.cast_towerConfig n m] at h
  have hK := eventually_landauInvertible_levelUnitDataAt_towerConfig (hj := hj) hU h1
  have hV := eventually_isRealUnitAverage_levelUnitData hj hU.continuousFamilyAt h1 hG
  filter_upwards [eventually_fst hr, eventually_fst hK, eventually_fst hV,
    P.eventually_regInvertible_backgroundConfig n m j hj] with p hr hK hV hR
  convert hr.levelRegularStepGamma_eq (c := P.freeCurrent n m p.2) hK hR hV

/-- **The current term of the step at the background has a one-loop mixed jet** (Core
`eq:unit-form`, Supplement `S-prop:current-terms`(b), (d)), if the pairing of the second-order part
of the averages with the field `a₀⁴ a_j⁻¹ H(x)ᵀ c(y)` has one. -/
theorem isOneLoopMixedJet_levelCurrentTermAt (hj : j ≤ n) {κ M : ℝ}
    {H : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))}
    (h : IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
        ((P.levelUnitSecondOrderAt n m j hj (P.backgroundConfig n m p.1)).pairingOperator
          (((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
            (H m p.1).adjoint (P.freeCurrent n m p.2)))) 0 κ M) :
    IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
      (fun m ↦ P.levelFineBondRep n m j)
      (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
        (P.levelCurrentTermAt n m j hj (P.backgroundConfig n m p.1) (H m p.1)
          (P.freeCurrent n m p.2))) 0 κ M := by
  refine h.adjoint.congr_of_eventuallyEq (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)
  beta_reduce
  rw [levelCurrentTermAt, map_smul, LinearMap.adjoint_toContinuousLinearMap, map_smul, map_smul,
    map_smul]

/-- The constant of the one-loop bounds of `C(V)ᵀ B̃(V, c) C(V)` from those of the block term, the
current term, the gauge-fixing term and `C`. -/
def regularFactorJetConst (M₁ M₂ M₃ M₄ : ℝ) : ℝ :=
  6 * M₄ * (6 * (M₁ + 2 * M₂ + M₃) * M₄)

section Factor

variable (hj : j ≤ n) {κ M₁ M₂ M₃ M₄ : ℝ}
  (hB : IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) (LieSpace.realForm G.lieInput_of_compactSpace)
    (LieSpace.realForm G.lieInput_of_compactSpace) (fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ P.levelFineBondRep n m j)
    (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
      (P.levelBlockTermAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2))) 0 κ M₁)
  (hC : IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) (LieSpace.realForm G.lieInput_of_compactSpace)
    (LieSpace.realForm G.lieInput_of_compactSpace) (fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ P.levelFineBondRep n m j)
    (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
      (P.levelCurrentTermAt n m j hj (P.backgroundConfig n m p.1)
        (P.levelG1MinimiserAt n m j hj (P.backgroundConfig n m p.1)) (P.freeCurrent n m p.2)))
          0 κ M₂)
  (hG : IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) (LieSpace.realForm G.lieInput_of_compactSpace)
    (LieSpace.realForm G.lieInput_of_compactSpace) (fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ P.levelFineBondRep n m j)
    (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
      (P.levelReFormOperatorAt unitFormGauge n m j hj (P.backgroundConfig n m p.1))) 0 κ M₃)
  (hS : IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) (LieSpace.realForm G.lieInput_of_compactSpace)
    (LieSpace.realForm G.lieInput_of_compactSpace)
    (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
    (fun m ↦ P.levelFineBondRep n m j)
    (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
      (P.levelStarProjAt n m j hj (P.backgroundConfig n m p.1))) 0 κ M₄)
include hB hC hG hS

/-- **`C(V)ᵀ B̃(V, c) C(V)` has a one-loop mixed jet** (Supplement `S-prop:current-terms`(d)). -/
theorem isOneLoopMixedJet_levelRegularFactorAt :
    IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart n m j hj)
      (fun m ↦ P.levelStarChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
        (P.levelRegularFactorAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
      0 κ (regularFactorJetConst M₁ M₂ M₃ M₄) := by
  have h1 := ((hB.sub (hC.const_smul 2)).add hG).mono
    (M' := M₁ + 2 * M₂ + M₃) (le_of_eq (by rw [abs_two]))
  have h2 := hS.adjoint.comp (h1.comp hS le_rfl le_rfl (add_zero 0)) le_rfl le_rfl (add_zero 0)
  refine h2.congr_of_eventuallyEq (.of_forall fun m _ ↦ .of_forall fun p ↦ ?_)
  beta_reduce
  rw [levelRegularFactorAt, levelRegularFormAt]
  rfl

/-- **The operator `Γ̃^{(j)}(U(x), c(y))` of the step at the background has a one-loop mixed jet**
(Supplement `S-prop:current-terms`(b), (d)). -/
theorem isOneLoopMixedJet_levelRegularStepGamma [ConnectedSpace G.carrier]
    (hU : ∀ m, Config.AnalyticFamilyAt (P.chainLandauConfig n m) 0)
    (hr : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0, P.IsRealLevelConfig hj (P.backgroundConfig n m x)) :
    IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart n m j hj)
      (fun m ↦ P.levelStarChart n m j hj) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
      (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
        (P.levelRegularStepGamma n m j hj (P.chainLandauConfig n m p.1) (P.freeCurrent n m p.2)))
      0 κ (regularFactorJetConst M₁ M₂ M₃ M₄) := by
  have h := isOneLoopMixedJet_levelRegularFactorAt hj hB hC hG hS
  have h' := ((h.add h.adjoint).const_smul (2 : ℝ)⁻¹).mono
    (M' := regularFactorJetConst M₁ M₂ M₃ M₄)
      (le_of_eq (by rw [abs_of_pos (by positivity)]; ring))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [hr] with m hm _
  filter_upwards [eventually_levelRegularStepGamma_eq_levelRegularFactorAt hj (hU m) hm] with p hp
  beta_reduce
  rw [hp, map_smul, map_add, ← LinearMap.adjoint_toContinuousLinearMap]

end Factor

end CoreLean.WilsonLoop.ZeroCouplingSetting
