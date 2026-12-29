module

public import CoreLean.WilsonLoop.Core.LevelFormInverseMatrixElements
public import CoreLean.WilsonLoop.Core.LevelLandauCovariance
public import CoreLean.WilsonLoop.Core.TopFormAssembly
public import CoreLean.WilsonLoop.Core.TopTransverseMinimiser
public import CoreLean.WilsonLoop.Core.TransverseBlochField
public import CoreLean.WilsonLoop.Core.VertexNormBounds

/-!
# The vertices of the analytic term of the form of the top level

Supplement `S-prop:top-level`(c), "The analytic term": the kernels of the vertices of
`P_T ((Q G Qᵀ)⁻¹ - 1) P_T` along the background `U(B)` are bounded, without the weight of
`S-eq:top-vertices`.  The family is covariant under the translations of the top lattice
(`Core/LevelLandauCovariance.lean`), its matrix elements extend holomorphically to a uniform disc
(`Core/LevelFormInverseMatrixElements.lean`), so that by Cauchy's estimate its first two derivatives
at `B = 0` are bounded, and these bounds give those of the fibres (`Core/VertexNormBounds.lean`).

## Main statements

* `ZeroCouplingSetting.eventually_isCovariantNear_levelTransverseTermFamily_levelAnalyticTerm`: the
  family of the analytic term is covariant under the translations of the top lattice.
* `ZeroCouplingSetting.hasTopFibreVertexBoundsAlong_levelAnalyticTerm`: **the bounds of the vertices
  of the analytic term**, for one setting and one level.

## References

* Supplement `S-prop:top-level`(c), "The analytic term", `S-lem:top-taylor`(ii),
  `S-eq:top-vertices`.
-/

@[expose] public section

open Filter Representation
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

variable (P : ZeroCouplingSetting G L) {n m : ℕ}

/-- The family of a term is the term between the projections `P_T`. -/
theorem levelTransverseTermFamily_eq_comp {j : ℕ}
    (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (A : Config N (P.chainScales n m).size →
      Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j)))) :
    P.levelTransverseTermFamily n m q j A = fun B ↦
      LinearMap.toContinuousLinearMap
          (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) ∘L
        configFamily (P.chainLandauConfig n m) A B ∘L
          LinearMap.toContinuousLinearMap
            (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j) :=
  rfl

/-- **The family of the analytic term is covariant under the translations of the top lattice**, near
`B = 0`: so are `(Q G Qᵀ)⁻¹` at `U(B)`, which is a gauge field, and `P_T` at `U = 1`. -/
theorem eventually_isCovariantNear_levelTransverseTermFamily_levelAnalyticTerm
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ (n m : ℕ), ∀ j ≤ n + 1,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
        (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
          (P.levelBondRep n m (AddMonoidHom.id _) j) (P.levelBondRep n m (AddMonoidHom.id _) j)
          (P.levelTransverseTermFamily n m q j (P.levelAnalyticTerm n m · j)) 0 := by
  filter_upwards [eventually_chainLandauConfig_translation (G := G) (L := L)]
    with P hP n m j hj q
  have hT := (isIntertwiningMap_id (P.levelBondRep n m (AddMonoidHom.id _) j)).sub
    (P.isIntertwiningMap_cosetLevelRangeProj_one (m := m) (AddMonoidHom.id _) (planeWave q) hj)
  obtain ⟨B, hB, h⟩ := (P.isGaugeTranslationCovariant_levelAnalyticTerm (m := m)
    (AddMonoidHom.id _) hj).exists_isTranslationCovariant
  have hA : IsGaugeTranslationCovariant G ((P.fineTranslationHom n m).comp (AddMonoidHom.id _))
      (P.levelBondRep n m (AddMonoidHom.id _) j) (P.levelBondRep n m (AddMonoidHom.id _) j)
      fun U ↦ P.cosetLevelTransverseCompression n m (AddMonoidHom.id _) (planeWave q) j
        (P.levelAnalyticTerm n m U j) :=
    ((IsTranslationCovariant.const hT).comp
      (hB.comp (.const hT))).isGaugeTranslationCovariant_of_eq fun U hU ↦ by
        rw [cosetLevelTransverseCompression, h U hU]
        rfl
  exact hA.isCovariantNear_configFamily (P.eventually_isGField_chainLandauConfig n m) (hP n m)

/-- **The bounds of the vertices of the analytic term** (Supplement `S-prop:top-level`(c), "The
analytic term"), for one setting and one level: where the matrix elements of the analytic term have
holomorphic extensions to a disc of radius `ρ` with the bound `M`, on every torus, the vertices of
`P_T ((Q G Qᵀ)⁻¹ - 1) P_T` satisfy `S-eq:top-vertices` with a constant which depends only on `ρ`,
`M` and the comparison of the norms on `𝔤` and `𝔤^c`. -/
theorem hasTopFibreVertexBoundsAlong_levelAnalyticTerm {a b ρ M : ℝ} (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hρ : 0 < ρ) (ha : ∀ v : 𝔤ᶜ, ‖(LieSpace.realForm lie).toWithInner v‖ ≤ a * ‖v‖)
    (hb : ∀ v : 𝔤ᶜ, ‖v‖ ≤ b * ‖(LieSpace.realForm lie).toWithInner v‖)
    (hM : ∀ m, HasBoundedHolomorphicMatrixElements (configFamily (P.chainLandauConfig n m)
      (P.levelAnalyticTerm n m · (n + 1))) 0 ρ M)
    (hτ : ∀ (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))),
      (translation ℝ (LieSpace lie) (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)))).IsCovariantNear
        (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
        (P.levelTransverseTermFamily n m q (n + 1) (P.levelAnalyticTerm n m · (n + 1))) 0) :
    HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1) (P.levelAnalyticTerm n m · (n + 1)))
      (b * 2 * a * (2 * (M / ρ) + 4 * (4 * M / ρ ^ 2))) := by
  have hM₀ := (hM 0).nonneg hρ
  have hF (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
      HasBoundedHolomorphicMatrixElements
        (P.levelTransverseTermFamily n m q (n + 1) (P.levelAnalyticTerm n m · (n + 1))) 0 ρ M := by
    have hT := ContinuousLinearMap.opNorm_le_bound (LinearMap.toContinuousLinearMap
      (1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 (n + 1))) zero_le_one
      fun x ↦ (P.norm_one_sub_cosetLevelRangeProj_one_le (planeWave q) le_rfl x).trans_eq
        (one_mul _).symm
    rw [levelTransverseTermFamily_eq_comp]
    exact (hM m).comp_contraction hT hT
  have h := hasTopFibreVertexBoundsAlong_of_norm_fderiv_le (l := atTop) (LieSpace.realForm lie)
    (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
    (fun m ↦ P.isComplexification_levelBondRep n m (AddMonoidHom.id _) (n + 1)) hτ ha₀ hb₀
    (C₁ := M / ρ) (C₂ := 4 * M / ρ ^ 2) (by positivity) (by positivity) ha hb
    (fun m q B ↦ ContinuousLinearMap.le_of_opNorm_le _ ((hF m q).norm_fderiv_le hρ) B)
    fun m q B B' ↦ (ContinuousLinearMap.le_opNorm₂ _ B B').trans (by
      gcongr
      exact (hF m q).norm_fderiv_fderiv_le (contDiffAt_levelTransverseTermFamily fun f ↦
        analyticAt_levelAnalyticTerm_apply (P.analyticAt_chainLandauConfig n m)
          (P.chainLandauConfig_zero n m) le_rfl f) hρ)
  convert h using 3
  exact congrArg (b * ·) (sqrt_card_topBondCell L n).symm

end CoreLean.WilsonLoop.ZeroCouplingSetting
