module

public import CoreLean.WilsonLoop.Core.LevelAverageSecondJet
public import CoreLean.WilsonLoop.Core.LevelMinimiserAt
public import CoreLean.WilsonLoop.Core.LevelMinimiserTranspose
public import CoreLean.WilsonLoop.Core.LevelStepPropagatorJet

/-!
# The operator `Δ^{(2)}_π(U(x), c(y))` to the first order in the background and the current

The second-order part of the averages enters the form of a step through
`Δ^{(2)}_π(V, c) = 𝒫(V)ᵀ Δ^{(2)}(V, c) 𝒫(V)`, the operator of the form
`(A, A') ↦ ⟨H(V) C^{(2)}(V)(𝒫 A, 𝒫 A'), c⟩` made symmetric. At the background `V = U(x)` of a field
`x` of the top lattice and the current `c(y) = Q_{n+1}ᵀ y` of a field `y` it is a product of
operators whose mixed jets are known: those of `𝒫(U(x))`, and that of the form
`⟨a₀⁴ a_j⁻¹ H(U(x))ᵀ c(y), S_j(U(x))⟩`, which needs only the current leg
`a₀⁴ a_j⁻¹ H(U(x))ᵀ c(y)` in the norm of the supremum.

## Main statements

* `ZeroCouplingSetting.HasRealSteps.levelDelta2piFreeAt_eq`: `Δ^{(2)}_π(V, c)` by the second-order
  part of the averages.
* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_levelPcalAt`: the mixed jet of
  `𝒫(U(x))`.
* `ZeroCouplingSetting.exists_eventually_isOneLoopMixedJet_levelDelta2piFreeAt`: **the mixed jet of
  `Δ^{(2)}_π(U(x), c(y))`**.

## References

* Core `def:landau-operators`(iii).
* Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`, `S-eq:current-leg`.
-/

@[expose] public section

open Filter Representation AddAction
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction LevelAction LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **`Δ^{(2)}_π(V, c)` by the second-order part of the averages** (Core
`def:landau-operators`(iii)): it is `𝒫ᵀ (F + Fᵀ) 𝒫` with `F` the operator of the form
`(A, A') ↦ ⟨w, S_j(V)(A, A')⟩` in the current leg `w = a₀⁴ a_j⁻¹ H(V)ᵀ c`, up to the factor
`L^{2(n+1)} / 2`. -/
theorem HasRealSteps.levelDelta2piFreeAt_eq (hj : j ≤ n) {V : Config N (P.levelSize n m 0)}
    (hV : P.HasRealSteps n m j V)
    (c : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :
    LinearMap.toContinuousLinearMap (P.levelDelta2piFreeAt n m j hj V c) =
      ((L : ℝ) ^ (2 * (n + 1)) / 2) •
        (ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap (P.levelPcalAt n m j hj V)) ∘L
          ((LinearMap.toContinuousLinearMap ((P.levelAverageSecondAt n m j V).pairingOperator
              (P.levelUnitForm1L2 n m j hj (((P.chainScales n m).spacing 0 ^ 4 *
                ((P.chainScales n m).spacing j)⁻¹) • (P.levelMinimiserAt n m j hj V).adjoint c))) +
            ContinuousLinearMap.adjoint (LinearMap.toContinuousLinearMap
              ((P.levelAverageSecondAt n m j V).pairingOperator (P.levelUnitForm1L2 n m j hj
                (((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
                  (P.levelMinimiserAt n m j hj V).adjoint c))))) ∘L
          LinearMap.toContinuousLinearMap (P.levelPcalAt n m j hj V))) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.odd_L.pos.ne'
  have h (A B : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) :
      ⟪P.levelMinimiserAt n m j hj V (P.levelSecondOrderAt n m j hj V A B), c⟫ =
        ((L : ℝ) ^ (2 * (n + 1)) / 2) * ⟪P.levelUnitForm1L2 n m j hj
          (((P.chainScales n m).spacing 0 ^ 4 * ((P.chainScales n m).spacing j)⁻¹) •
            (P.levelMinimiserAt n m j hj V).adjoint c), P.levelAverageSecondAt n m j V A B⟫ := by
    rw [← LinearMap.adjoint_inner_right, P.levelSecondOrderAt_eq_levelAverageSecondAt hj
      hV.contDiffAt_Bseq, P.spacing_zero_pow_mul_inv_spacing, map_smul, real_inner_smul_left,
      LinearIsometryEquiv.inner_map_eq_flip, real_inner_comm, LinearMap.smul_apply,
      LinearMap.smul_apply, real_inner_smul_right, ← mul_assoc]
    congr 1
    field_simp
    ring
  refine ContinuousLinearMap.ext fun A ↦ ext_inner_left ℝ fun B ↦ ?_
  refine (P.inner_levelDelta2piFreeAt hj V c B A).trans ?_
  rw [h, h, smul_apply, real_inner_smul_right, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply, add_apply,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [LinearMap.inner_pairingOperator_left, real_inner_comm _ (P.levelPcalAt n m j hj V B),
    LinearMap.inner_pairingOperator_left]
  ring

/-- **The mixed jet of `𝒫(U(x)) = 1 - D λ`** (Supplement `S-prop:current-terms`(d); Core
`def:landau-operators`), with a bound which depends on `L` and `G` only. -/
theorem exists_eventually_isOneLoopMixedJet_levelPcalAt [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        (P.levelPcalAt n m j hj (P.backgroundConfig n m p.1))) 0 0 M := by
  obtain ⟨γ, M, h⟩ := exists_eventually_isLevelLandauMixedJets (G := G) (L := L)
  refine ⟨1 + M, ?_⟩
  filter_upwards [h, eventually_isRealLevelConfig_chainLandauConfig] with P h hr n j hj
  have h1 := (IsOneLoopVertexFamily.id (l := atTop)
    (c := fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (e₀ := 𝔤ᵣ) (E := LieSpace h𝔤)
    (ρ := fun m ↦ P.levelBondRep n m (.id _) 0)
    (fun m ↦ P.isComplexification_levelBondRep n m _ 0) 0).isOneLoopJet.isOneLoopMixedJet_fst
      (.of_forall fun _ _ ↦ contDiffAt_const)
  refine (h1.sub (h n j hj).gradient_comp_gaugeParameter).congr_of_eventuallyEq ?_
  filter_upwards [hr n] with m hm _
  filter_upwards [(continuous_fst.tendsto (0 : _ × _)).eventually (hm j hj)] with p hp
  exact hp.toContinuousLinearMap_levelPcalAt P

/-- **`Δ^{(2)}_π(U(x), c(y))` as a one-loop mixed jet** (Core `def:landau-operators`(iii),
Supplement `S-prop:current-terms`(d), `S-eq:g-one-inverse`): with the background `U(x)` of a field
`x` of the top lattice and the current `c(y)` of a field `y`, the operator has the degree `0`, an
insertion costs nothing, and at the level `j` the bound is `L^{2(n+1-j)} M` with `M` from `G` and
`L`. In the units of the level the operator of the step carries the factor `L^{-2(n+1-j)}`, so its
bound is uniform in `j`. -/
theorem exists_eventually_isOneLoopMixedJet_levelDelta2piFreeAt [ConnectedSpace G.carrier] :
    ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n j (hj : j ≤ n),
      P.IsBondBondMixedJet n (fun m p ↦ LinearMap.toContinuousLinearMap
        (P.levelDelta2piFreeAt n m j hj (P.backgroundConfig n m p.1) (P.freeCurrent n m p.2)))
          0 0 ((L : ℝ) ^ (2 * (n + 1 - j)) * M) := by
  obtain ⟨Mₗ, hleg⟩ := exists_eventually_hasBoundedMixedPart_currentLeg G L
  obtain ⟨C, hC0, hC⟩ :=
    exists_eventually_isOneLoopMixedJet_pairingOperator_levelAverageSecondAt G L
  obtain ⟨Mₚ, hPcal⟩ := exists_eventually_isOneLoopMixedJet_levelPcalAt (G := G) (L := L)
  refine ⟨6 * Mₚ * (6 * (C * (Mₗ + 1)) * Mₚ), ?_⟩
  filter_upwards [hleg, hC, hPcal, eventually_isRealLevelConfig_chainLandauConfig,
    eventually_analyticAt_chainLandauConfig, eventually_forall_isRealStep_chainLevelConfig G L]
    with P hleg hC hPcal hr han hreal n j hj
  let H (m : ℕ) (x : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) :=
    LinearMap.toContinuousLinearMap (P.levelMinimiserAt n m j hj (P.backgroundConfig n m x))
  have h1 := hleg n j hj H
    ((hr n).mono fun m hm ↦ (analyticAt_levelMinimiserAt (han n m).2 (han n m).1
      (hm j hj)).contDiffAt)
    (.of_forall fun m ↦ by
      simp only [H, backgroundConfig, P.towerConfig_chainLandauConfig_zero n m]
      rfl)
    ((hr n).mono fun m hm ↦ (hm j hj).mono fun x hx ↦ hx.levelLayerAverageAt_comp_levelMinimiserAt)
  have h2 := h1.funLeft (fun m ↦ P.isCellReindex_bondCastEquiv hj m)
  have hT : (fun m ↦ ContinuousLinearMap.funLeft ℝ (LieSpace h𝔤)
      (Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)) ∘L (currentLegCoeff L n j •
        (fieldMapL2 h𝔤 (P.levelUnitForm1L2 n m j hj).symm.toLinearMap ∘L
          P.levelCurrentField n m (hj.trans n.le_succ)))) =
      fun m ↦ currentLegCoeff L n j • P.levelCurrentField n m (hj.trans n.le_succ) := by
    funext m
    rw [P.fieldMapL2_levelUnitForm1L2_symm hj]
    refine ContinuousLinearMap.ext fun y ↦ funext fun b ↦ ?_
    change currentLegCoeff L n j • P.levelCurrentField n m _ y ((Site.bondCastEquiv _).symm
      (Site.bondCastEquiv _ b)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  rw [hT] at h2
  have h3 := hC n j (hj.trans n.le_succ) h2
  have h4 := (((hPcal n j hj).adjoint.comp ((h3.add h3.adjoint).comp (hPcal n j hj) le_rfl le_rfl
    (add_zero 0)) le_rfl le_rfl (add_zero 0)).const_smul ((L : ℝ) ^ (2 * (n + 1)) / 2))
  refine (h4.congr_of_eventuallyEq ?_).mono ?_
  · filter_upwards [hreal n] with m hm _
    filter_upwards [(continuous_fst.tendsto (0 : _ × _)).eventually hm] with p hp
    have hV : P.HasRealSteps n m j (P.backgroundConfig n m p.1) := fun i hi ↦
      (hp i (by omega)).2.1
    refine (hV.levelDelta2piFreeAt_eq hj (P.freeCurrent n m p.2)).trans ?_
    rw [← P.toLp_comp_bondCastEquiv hj]
    rfl
  · have hL : (0 : ℝ) < L := Nat.cast_pos.2 P.odd_L.pos
    have hr : |currentLegCoeff L n j| ≤ 1 := P.abs_currentLegCoeff_le_one hj
    have hM₀ := h1.nonneg
    have e : (L : ℝ) ^ (2 * (n + 1)) * ((L : ℝ) ^ (2 * j))⁻¹ = (L : ℝ) ^ (2 * (n + 1 - j)) := by
      rw [← pow_sub₀ _ hL.ne' (by omega)]
      congr 1
      omega
    rw [abs_of_nonneg (by positivity), ← e]
    calc _ = (L : ℝ) ^ (2 * (n + 1)) * ((L : ℝ) ^ (2 * j))⁻¹ *
          (6 * Mₚ * (6 * (C * (Mₗ + |currentLegCoeff L n j|)) * Mₚ)) := by ring
      _ ≤ _ := by
        have := mul_self_nonneg Mₚ
        have h5 : Mₚ * Mₚ * (C * (Mₗ + |currentLegCoeff L n j|)) ≤ Mₚ * Mₚ * (C * (Mₗ + 1)) := by
          gcongr
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

end CoreLean.WilsonLoop.ZeroCouplingSetting
