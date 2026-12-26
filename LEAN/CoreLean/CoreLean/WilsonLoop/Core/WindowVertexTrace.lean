module

public import CoreLean.WilsonLoop.Core.LevelDelta2Jet
public import CoreLean.WilsonLoop.Core.LevelMinimiserTranspose
public import CoreLean.WilsonLoop.Core.LevelSecondOrderJet
public import CoreLean.WilsonLoop.Core.WindowVertexJet

/-!
# The current term at the background, and the operators of the vertex of the window

The pairing of the second-order part of the averages with the field `a₀⁴ a_j⁻¹ H₁(U(x))ᵀ c(y)` has
a one-loop mixed jet, since that field is the current leg of the minimiser `H₁(U(x))`
(`exists_eventually_isBoundedFieldJet_currentLeg`).  With it the operators of the step at the
background have one (Supplement `S-prop:current-terms`(d)).

## Main statements

* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_pairing_levelG1MinimiserAt`.
* `ZeroCouplingSetting.exists_eventually_isWindowVertexJet`.

## References

* Supplement `S-prop:current-terms`(b), (d), `S-eq:theta-trace`, `S-eq:current-leg`.
-/

@[expose] public section

open Filter Representation AddAction Topology Module

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LevelAction LinearMap.ModuleTopology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The pairing of the second-order part of the averages with the current leg of `H₁(U(x))` has a
one-loop mixed jet** (Supplement `S-prop:current-terms`(d), the current term of Core
`eq:unit-form`), of the degree `0` in which an insertion costs nothing. -/
theorem exists_eventually_isOneLoopMixedJet_pairing_levelG1MinimiserAt [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
          ((P.levelUnitSecondOrderAt n m j hj (P.backgroundConfig n m p.1)).pairingOperator
            (((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
              (P.levelG1MinimiserAt n m j hj (P.backgroundConfig n m p.1)).adjoint
                (P.freeCurrent n m p.2)))) 0 0 M := by
  obtain ⟨C, -, hC⟩ :=
    exists_eventually_isOneLoopMixedJet_pairingOperator_levelUnitSecondOrderAt (G := G) (L := L)
  obtain ⟨M, hM⟩ := exists_eventually_isBoundedFieldJet_currentLeg (G := G) (L := L)
  refine ⟨C * M, ?_⟩
  filter_upwards [hC, hM, eventually_isRealLevelConfig_chainLandauConfig] with P hC hM hr n j hj
  have hr' : ∀ᶠ m in atTop, ∀ᶠ x in 𝓝 0, P.IsRealLevelConfig hj (P.backgroundConfig n m x) :=
    (hr n).mono fun m hm ↦ hm j hj
  have hw := hM n j hj (fun m x ↦ LinearMap.toContinuousLinearMap
    (P.levelG1MinimiserAt n m j hj (P.backgroundConfig n m x))) (hr'.mono fun m hm ↦
      (analyticAt_levelG1MinimiserAt (P.analyticAt_chainLandauConfig n m)
        (P.chainLandauConfig_zero n m) hm).contDiffAt) ?_ ?_
  · have h := hC n j hj hw
    exact h
  · refine .of_forall fun m ↦ ?_
    have h1 : P.backgroundConfig n m 0 = 1 := by
      rw [backgroundConfig, P.chainLandauConfig_zero n m, towerConfig_one]
    beta_reduce
    rw [h1, ← levelG1MinimiserAt_one]
    rfl
  · refine hr'.mono fun m hm ↦ ?_
    filter_upwards [hm, eventually_landauInvertible_levelUnitDataAt_towerConfig (hj := hj)
      (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m)] with x hx hK
    exact hx.levelLayerAverageAt_comp_levelG1MinimiserAt hK

/-- **The operators of the vertex of the window have one-loop bounds to the first order in the
background and in the current** (Supplement `S-prop:current-terms`(d)), with a constant which
depends on `G` and `L` only. -/
theorem exists_eventually_isWindowVertexJet [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ j : ℕ, P.IsWindowVertexJet j M := by
  obtain ⟨M₂, hD⟩ := exists_eventually_isOneLoopMixedJet_levelDelta2piFreeAt (G := G) (L := L)
  obtain ⟨M₁, hC⟩ :=
    exists_eventually_isOneLoopMixedJet_pairing_levelG1MinimiserAt (G := G) (L := L)
  obtain ⟨M, hM⟩ :=
    exists_eventually_isOneLoopMixedJet_levelRegularStepGamma (G := G) (L := L) M₂ M₁
  refine ⟨M, ?_⟩
  filter_upwards [hD, hC, hM] with P hD hC hM j
  exact (P.isWindowVertexJet_iff j M).2 (hM j j le_rfl
    ((hD j j le_rfl).mono_degree zero_le_one) ((hC j j le_rfl).mono_degree zero_le_one))

end CoreLean.WilsonLoop.ZeroCouplingSetting
