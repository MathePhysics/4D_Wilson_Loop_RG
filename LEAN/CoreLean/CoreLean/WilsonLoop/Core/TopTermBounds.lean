module

public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelMinimiserMatrixElements
public import CoreLean.WilsonLoop.Core.TopAnalyticVertices
public import CoreLean.WilsonLoop.Core.TopCurrentBounds
public import CoreLean.WilsonLoop.Core.TopCurrentVertices
public import CoreLean.WilsonLoop.Core.TopExpansionVertices
public import CoreLean.WilsonLoop.Core.TopMixedVertices
public import CoreLean.WilsonLoop.Core.TopQuadraticVertices

/-!
# The expansion of the form of the top level and the bounds of its four terms

The two estimates from which `Core/TopFormAssembly.lean` proves the bounds `S-eq:top-vertices` for
the vertices of the transverse form of the top level, as separate statements: the expansion of the
form into its four terms, and the bounds of the terms, whose vertices are in
`Core/TopAnalyticVertices.lean`, `Core/TopCurrentVertices.lean`, `Core/TopQuadraticVertices.lean`
and `Core/TopMixedVertices.lean`.

## Main statements

* `ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms`: the
  expansion `S-eq:top-expansion`.
* `ZeroCouplingSetting.eventually_hasTopFibreVertexBoundsAlong_levelAnalyticTerm`,
  `…_cosetLevelCurrentTerm`, `…_cosetLevelQuadraticTerm`, `…_cosetLevelMixedTerm`: the four items of
  the proof of `S-eq:top-vertices`.

## Implementation notes

*Uniformity in the label.*  The constants are chosen before the level, the torus and the label `q`.
So are the source's: the constants of `S-prop:top-level` (b)–(d) do not depend on `p₀`, and the
compact set of `p₀` in its statement is used for the integral of `S-eq:top-integral` only.  The
fields enter through their suprema, which are those of a plane wave for every `q`.  The gauge
parameter, `(DᵀD)⁻¹Dᵀ`, is singular at the momentum `0` of its argument.  At the momentum `q'` of
the external fields it acts on the minimiser of a transverse field, where it is bounded
(`S-lem:gauge-parameter`), and at the momenta `q' ± q` of the internal line it costs at most
`d(q' ± q)⁻²`, the weight of the second vertex (`topVertexWeight`).  No other momentum occurs in the
mixed second vertex, so nothing depends on the size of `q` or of `2q`.

*The two modes.*  The source separates the modes `p ± p₀` of `H^{[1]}z` by `2p₀ ≠ 0`
(`S-lem:top-taylor` (iii)).  Here the vertices are complex linear derivatives in the direction of
one wave (`complexVertex`, `complexVertex₂`), which have one mode.

## References

* Supplement `S-lem:top-representation`, `S-lem:gauge-parameter`, `S-lem:top-taylor`,
  `S-prop:top-level` (b), (c), `S-eq:top-expansion`, `S-eq:top-vertices`, `S-eq:defect-bloch`.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- **The expansion of the form of the top level** (Supplement `S-eq:top-expansion`): in the regime,
at every level and on the tested fibres, the vertices of first and second order of
`P_T Δ̃_{n+1} P_T` are `L^{-2(n+1)}` times those of the sum of the four terms.  This is the bound of
the vertices of the difference with the constant `0`
(`hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms`). -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q B ↦ P.levelSplitFormFamily n m q (n + 1) B -
          (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q (n + 1) B) 0 := by
  filter_upwards [eventually_act_levelLandauConfig_eq_self,
    eventually_isRegularStep_Mpow_chainLandauConfig,
    eventually_isLinearGaugeSetting_chainLandauConfig] with P hinv hreg hset n
  refine hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms
    (fun m ↦ (hreg n m).mono fun B hB i hi ↦ hB i (Nat.lt_succ_iff.1 hi))
    (fun m q ↦ eventually_isTopTranslationInvariant_chainLandauConfig_planeWaveAverage
      (hinv n m n le_rfl) q) fun m q ↦ ?_
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually (hset n m)] with B hB O hO
  exact hB (AddMonoidHom.id _) (planeWave q)
    (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO (n + 1) le_rfl

/-- **The analytic term** `P_T ((Q G Qᵀ)⁻¹ - 1) P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "The analytic term"): by `S-lem:top-taylor` (ii) its vertices are bounded
without the weight. -/
theorem eventually_hasTopFibreVertexBoundsAlong_levelAnalyticTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.levelAnalyticTerm n m · (n + 1))) C := by
  obtain ⟨a, ha₀, ha⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_toWithInner_le
  obtain ⟨b, hb₀, hb⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_le_toWithInner
  obtain ⟨ρ, hρ, M, hM⟩ :=
    exists_hasBoundedHolomorphicMatrixElements_levelAnalyticTerm (G := G) (L := L)
  filter_upwards [hM, eventually_isCovariantNear_levelTransverseTermFamily_levelAnalyticTerm]
    with P hM hτ
  exact ⟨_, fun n ↦ P.hasTopFibreVertexBoundsAlong_levelAnalyticTerm ha₀ hb₀ hρ ha hb
    (fun m ↦ hM n m _ le_rfl) fun m ↦ hτ n m _ le_rfl⟩

/-- **The current term** `-P_T H₁ᵀ K(1, J(U)) H₁ P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "First order in `J` at `U = 1`"): its vertices are those of `K(1, J^{[1]})`
and `K(1, J^{[2]})` between minimisers of transverse fields, bounded without the weight by
`S-lem:gauge-parameter` and `S-eq:defect-bloch`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  obtain ⟨a, ha₀, ha⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_toWithInner_le
  obtain ⟨b, hb₀, hb⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_le_toWithInner
  let ι := LinearMap.toContinuousLinearMap (LieSpace.realForm G.lieInput_of_compactSpace).incl
  obtain ⟨C, hC₀, hC⟩ := exists_eventually_norm_levelLandauMinimiser_one_le (G := G) (L := L)
  obtain ⟨J₁, hJ₁, h₁⟩ := exists_eventually_norm_fderiv_levelUnitCurrent_le (G := G) (L := L)
  obtain ⟨J₂, hJ₂, h₂⟩ := exists_eventually_norm_fderiv_fderiv_levelUnitCurrent_le (G := G) (L := L)
  filter_upwards [hC, h₁, h₂, eventually_isEquivariantNear_levelUnitCurrent] with P hC h₁ h₂ hτ
  exact ⟨_, fun n ↦ P.hasTopFibreVertexBoundsAlong_cosetLevelCurrentTerm n ha₀ hb₀ (norm_nonneg ι)
    hC₀ hJ₁ hJ₂ ha hb ι.le_opNorm (fun m ↦ hC n m _ le_rfl) (h₁ n) (h₂ n) fun m ↦ hτ n m _⟩

/-- **The quadratic term** `-P_T H₁ᵀ K' C_G K' H₁ P_T` satisfies `S-eq:top-vertices` (Supplement
`S-prop:top-level` (c), "The term `H^*K'C_GK'H` at `U = 1`"): its first vertices vanish, and the
second is bounded by the energy of the constrained covariance on the internal lines `q' ± q`. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  obtain ⟨a, ha₀, ha⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_toWithInner_le
  obtain ⟨b, hb₀, hb⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_le_toWithInner
  let ι := LinearMap.toContinuousLinearMap (LieSpace.realForm G.lieInput_of_compactSpace).incl
  obtain ⟨C, hC₀, hC⟩ := exists_eventually_norm_levelLandauMinimiser_one_le (G := G) (L := L)
  obtain ⟨C₁, _, hC₁⟩ :=
    exists_eventually_sq_norm_le_inner_levelLandauPrecision_one (G := G) (L := L)
  obtain ⟨J₁, hJ₁, h₁⟩ := exists_eventually_norm_fderiv_levelUnitCurrent_le (G := G) (L := L)
  filter_upwards [hC, hC₁, h₁, eventually_isEquivariantNear_levelUnitCurrent] with P hC hC₁ h₁ hτ
  exact ⟨_, fun n ↦ P.hasTopFibreVertexBoundsAlong_cosetLevelQuadraticTerm n ha₀ hb₀ (norm_nonneg ι)
    hC₀ hJ₁ ha hb ι.le_opNorm (fun m ↦ hC n m _ le_rfl) (fun m ↦ hC₁ n m _ le_rfl) (h₁ n)
    fun m ↦ hτ n m _⟩

/-- **The mixed term** `-P_T (Hᵀ K(U, J(U)) H - H₁ᵀ K(1, J(U)) H₁) P_T` satisfies
`S-eq:top-vertices` (Supplement `S-prop:top-level` (c), "First order in `J` and in `U`"): its first
vertices vanish, and in the second the other derivative falls on `H`, on `D` or on the gauge
parameter, at the internal lines `q' ± q`.  The defect of the Hessian is a bracket with the current
followed by `D` (`hessianDefect_eq`), so that its transports need no derivative of their own. -/
theorem eventually_hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, ∀ n : ℕ,
      HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
        (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
          (P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q) · (n + 1))) C := by
  obtain ⟨a, ha₀, ha⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_toWithInner_le
  obtain ⟨b, hb₀, hb⟩ := (LieSpace.realForm G.lieInput_of_compactSpace).exists_norm_le_toWithInner
  let ι := LinearMap.toContinuousLinearMap (LieSpace.realForm G.lieInput_of_compactSpace).incl
  obtain ⟨C, _, hC⟩ := exists_eventually_norm_levelLandauMinimiser_one_le (G := G) (L := L)
  obtain ⟨D₁, _, hD⟩ := exists_eventually_norm_fderiv_levelUnitGaugeAction_le (G := G) (L := L)
  obtain ⟨H₁, _, hH⟩ := exists_eventually_norm_fderiv_levelLandauMinimiser_le (G := G) (L := L)
  obtain ⟨J₁, hJ₁, h₁⟩ := exists_eventually_norm_fderiv_levelUnitCurrent_le (G := G) (L := L)
  filter_upwards [hC, hD, hH, h₁, eventually_chainLandauConfig_translation,
    eventually_isEquivariantNear_levelUnitCurrent] with P hC hD hH h₁ hτ hJ
  exact ⟨_, fun n ↦ P.hasTopFibreVertexBoundsAlong_cosetLevelMixedTerm n ha₀ hb₀ (norm_nonneg ι)
    (le_max_right C 1) hJ₁ ha hb ι.le_opNorm (fun m x ↦ (hC n m _ le_rfl x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (fun m ↦ (hD n m).2) (fun m ↦ hH n m _ le_rfl) (h₁ n) (hτ n) fun m ↦ hJ n m _⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
