module

public import CoreLean.WilsonLoop.Core.LevelLocalOperatorJets
public import CoreLean.WilsonLoop.Core.WindowVertexBounds

/-!
# The operators of the vertex of the window to the first order

The operators `Γ̃^{(j)}(U(x), Q_{j+1}ᵀ y)` of the last level (`windowVertexFamily`) have one-loop
bounds to the first order in the background `x` and in the current `y`, with a constant which
depends on `G` and `L` only (Supplement `S-prop:current-terms`(d)).

## Main statements

* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_levelRegularStepGamma`: at every level
  `j ≤ n`, from the bounds of the two parts which contain the second-order part of the averages.
* `ZeroCouplingSetting.isWindowVertexJet_iff`: the family of the window is that of the last level.

## References

* Supplement `S-prop:current-terms`(b), (d); Core `eq:unit-form`, `def:unit-walks`(iii).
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

/-- **The block term of the step at the background has a one-loop mixed jet** (Core `eq:unit-form`,
Supplement `S-prop:current-terms`(b), (d)), with a constant which depends on `G`, `L` and that of
the part `Δ^{(2)}_π` of the operator of the step. -/
theorem exists_eventually_isOneLoopMixedJet_levelBlockTermAt [ConnectedSpace G.carrier] (M₂ : ℝ) :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        (P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
          0 1 ((L : ℝ) ^ (2 * (n + 1 - j)) * M₂) →
      IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
          (P.levelBlockTermAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
        0 1 M := by
  obtain ⟨γ, M, hL⟩ := exists_eventually_isLevelLandauMixedJets (G := G) (L := L)
  obtain ⟨MW, -, hW⟩ := exists_eventually_isBondBondMixedJet_stepCurrentPart (G := G) (L := L)
  refine ⟨6 * 1 * (6 * (coerciveInverseJetConst γ (6 * M *
    (6 * (6 * coerciveInverseJetConst 1 (1 + 6 * M * (MW + M₂)) * M) * M))) * 1) + 1, ?_⟩
  filter_upwards [hL, hW, eventually_isRealLevelConfig_chainLandauConfig,
    eventually_analyticAt_levelCurrentAt] with P hL hW hr hJ n j hj hD
  exact (hL n j hj).isOneLoopMixedJet_levelBlockTermAt hj (fun m ↦ (hJ n m).1)
    ((hr n).mono fun m hm ↦ hm j hj)
      (fun m ↦ (P.eventually_seqComp_chainLevelStep_chainLandauConfig n m).mono fun x hx ↦
        hx j (hj.trans n.le_succ)) (hW n j hj M₂ hD)

/-- **The operator `Γ̃^{(j)}(U(x), c(y))` of the step at the background has a one-loop mixed jet**
(Supplement `S-prop:current-terms`(d)), with a constant which depends on `G`, `L` and those of
the two parts linear in the current which contain the second-order part of the averages: the part
`Δ^{(2)}_π` of the operator of the step, and the pairing of the second-order part with the field
`a₀⁴ a_j⁻¹ H₁(U(x))ᵀ c(y)`. -/
theorem exists_eventually_isOneLoopMixedJet_levelRegularStepGamma [ConnectedSpace G.carrier]
    (M₂ M₂' : ℝ) :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        (P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
          0 1 ((L : ℝ) ^ (2 * (n + 1 - j)) * M₂) →
      IsOneLoopMixedJet atTop (fun m ↦ P.levelBondChart n m j hj)
        (fun m ↦ P.levelBondChart n m j hj) 𝔤ᵣ 𝔤ᵣ (fun m ↦ P.levelFineBondRep n m j)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
          ((P.levelUnitSecondOrderAt n m j hj (P.backgroundConfig n m p.1)).pairingOperator
            (((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
              (P.levelG1MinimiserAt n m j hj (P.backgroundConfig n m p.1)).adjoint
                (P.freeCurrent n m p.2)))) 0 1 M₂' →
      IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart n m j hj)
        (fun m ↦ P.levelStarChart n m j hj) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
        (fun m ↦ P.levelStarRep n m j hj (P.levelTranslationHom n m j))
        (fun m _ (p : P.TopFieldPair n m) ↦ LinearMap.toContinuousLinearMap
          (P.levelRegularStepGamma n m j hj (P.chainLandauConfig n m p.1)
            (P.freeCurrent n m p.2))) 0 1 M := by
  obtain ⟨MB, hB⟩ := exists_eventually_isOneLoopMixedJet_levelBlockTermAt (G := G) (L := L) M₂
  obtain ⟨MG, -, hG⟩ := exists_eventually_isOneLoopJet_unitFormGauge (G := G) (L := L)
  obtain ⟨MS, -, hS⟩ := exists_eventually_isOneLoopJet_levelStarProjAt (G := G) (L := L)
  refine ⟨regularFactorJetConst MB M₂' MG MS, ?_⟩
  filter_upwards [hB, hG, hS, eventually_isRealLevelConfig_chainLandauConfig]
    with P hB hG hS hr n j hj hD hC
  have hG' := ((hG n j hj).1.isOneLoopMixedJet_fst
    ((hG n j hj).2.mono fun m hm _ ↦ hm 2)).mono_degree zero_le_one
  have hS' := ((hS n j hj).1.isOneLoopMixedJet_fst
    ((hS n j hj).2.mono fun m hm _ ↦ hm 2)).mono_degree zero_le_one
  have hC' := isOneLoopMixedJet_levelCurrentTermAt hj
    (H := fun m x ↦ P.levelG1MinimiserAt n m j hj (P.backgroundConfig n m x)) hC
  have hr' := (hr n).mono fun m hm ↦ hm j hj
  exact isOneLoopMixedJet_levelRegularStepGamma hj (hB n j hj hD) hC' hG' hS'
    (P.analyticAt_chainLandauConfig n) hr'

/-- The family of the vertex of the window is the operator of the step of the last level. -/
theorem isWindowVertexJet_iff (P : ZeroCouplingSetting G L) (j : ℕ) (M : ℝ) :
    P.IsWindowVertexJet j M ↔
      IsOneLoopMixedJet atTop (fun m ↦ P.levelStarChart j m j le_rfl)
        (fun m ↦ P.levelStarChart j m j le_rfl) 𝔤ᵣ 𝔤ᵣ
        (fun m ↦ P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j))
        (fun m ↦ P.levelStarRep j m j le_rfl (P.levelTranslationHom j m j))
        (fun m _ (p : P.TopFieldPair j m) ↦ LinearMap.toContinuousLinearMap
          (P.levelRegularStepGamma j m j le_rfl (P.chainLandauConfig j m p.1)
            (P.freeCurrent j m p.2))) 0 1 M := by
  have e : (fun m (_ : Site ((P.chainScales j m).cellNum (j + 1))) (p : P.TopFieldPair j m) ↦
      P.windowVertexFamily j m p) = fun m _ p ↦ LinearMap.toContinuousLinearMap
        (P.levelRegularStepGamma j m j le_rfl (P.chainLandauConfig j m p.1)
          (P.freeCurrent j m p.2)) :=
    funext fun m ↦ funext fun _ ↦ funext fun p ↦
      congrArg (fun c ↦ LinearMap.toContinuousLinearMap (P.levelRegularStepGamma j m j le_rfl
        (P.chainLandauConfig j m p.1) c)) (P.toLp_currentAverageField j m p.2).symm
  rw [IsWindowVertexJet, e]

end CoreLean.WilsonLoop.ZeroCouplingSetting
