module

public import CoreLean.WilsonLoop.Core.ExpFieldTranslation
public import CoreLean.WilsonLoop.Core.LevelLandauLift
public import CoreLean.WilsonLoop.Core.LevelLiftOrbit
public import CoreLean.WilsonLoop.Core.LevelMinimiserData

/-!
# The configuration in the Landau gauge is a gauge transform of that of each level

Supplement `S-lem:level-lift`(i), in the Landau gauge: the configuration `U(B) = e^{ia₀𝓗_k(B)}`
of the window (`ZeroCouplingSetting.chainLandauConfig`) is, for real `B` near `0`, the transform by
a gauge transformation with values in `G` of the configuration `U^L_{j+1}(B_{j+1}(B))` in the
Landau gauge of the level `j + 1` (`ZeroCouplingSetting.levelLandauConfig`) at the lift
`B_{j+1}(B) = (1/i) log M^{j+1}(U(B))` (`ZeroCouplingSetting.levelLandauLift`).  With the
invariance of the lift under the translations which fix `B`, this is what the comparison of the
terms of the current of the window with the functions of the levels uses
(`Core/WindowLift.lean`).

## Main statements

* `Scales.chartAverage_fieldEquiv_translation_centre`: the chart average commutes with the
  translations (Core `lem:average`(iv) in the charts at `1`).
* `Scales.centre_eq_cellCentreHom_zero`: the centres of the cells as fine points.
* `ZeroCouplingSetting.eventually_expField_levelLandauLift`: `e^{iB_{j+1}(B)} = M^{j+1}(U(B))` near
  `0`.
* `ZeroCouplingSetting.eventually_exists_chainLandauConfig_eq_gauge_levelLandauConfig`:
  **`S-lem:level-lift`(i) in the Landau gauge.**
* `ZeroCouplingSetting.eventually_fieldEquiv_translation_levelLandauLift_planeWaveAverage`,
  `ZeroCouplingSetting.eventually_kerAverage_levelLandauLift_planeWaveAverage`: `B_{j+1}(P_q B)` is
  invariant under the translations `T_p` read on `T^{(j+1)}`, so that the average over them fixes
  it.

## Implementation notes

The source proves `S-lem:level-lift`(i) for the moved minimiser `U_j(e^{iB_j(B)})` of the level in
the axial gauge; the configuration of the level in the Landau gauge is a transform of it by a gauge
transformation with values in `G` (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`),
so the statement here is the source's, read on the configurations of the levels in the Landau
gauge, which are the ones the functions of the levels read (`windowLevelCurrentTerm`).

The proof is the source's: `U(B)` is a critical configuration of the torus sequence of the order
`n + 1` (`eventually_criticalField_chainLandauConfig`), so the minimal configuration of its
averages of the order `j + 1`, the data `e^{iB_{j+1}(B)}` (`eventually_expField_levelLandauLift`),
lies in its orbit under the group `𝒢_𝐁` of the torus sequence of the order `j + 1`
(`prop:comparison`(i) and `thm:minimiser`(ii):
`IsCritical.restrict_stepBackgroundField_torus_mem_orbit`); that minimal configuration is the moved
minimiser of the level.

## References

* Supplement `S-lem:level-lift`(i), `S-lem:top-taylor`(i).
* Core `lem:minimal-sums`(ii), `prop:comparison`(i), `thm:minimiser`(ii), `lem:average`(iv).
-/

@[expose] public section

open Filter Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The chart average and the translations -/

section Translation

variable {G : GaugeGroup N} (hG : G.LieInput) [CompactSpace G.carrier] {r : ℝ}
  (hr : G.IsLogRadius r)

/-- **The chart average commutes with the translations** (Core `lem:average`(iv), read in the
charts at `1`): for the translation `θ_a` of `T^{(i)}` by `a`, lifted to the fine lattice as the
translation by the centre of the cell of `a` (`CubeGrid.liftSymm_translation`),
`(1/i) log M^i(e^{i θ̂_a A}) = θ_a (1/i) log M^i(e^{iA})` (`Scales.fieldAverage_pullback`,
`expField_fieldEquiv_translation`, `logField_pullback_translation_inv`). -/
theorem Scales.chartAverage_fieldEquiv_translation_centre {S : Scales} {i : ℕ} (hi : i ≤ S.k)
    (a : Site (S.cellNum i)) (A : Fin 4 × Site S.size → LieSpace hG) :
    S.chartAverage hG hr i hi
        ((LatticeSymm.translation ((S.cells i hi).centre a)).fieldEquiv (LieSpace hG) A) =
      (LatticeSymm.translation a).fieldEquiv (LieSpace hG) (S.chartAverage hG hr i hi A) := by
  rw [Scales.chartAverage, expField_fieldEquiv_translation,
    show (LatticeSymm.translation ((S.cells i hi).centre a))⁻¹ =
      (S.cells i hi).liftSymm ((LatticeSymm.translation a)⁻¹ : LatticeSymm (S.cellNum i)) from
      (CubeGrid.liftSymm_inv (S.cells i hi) (LatticeSymm.translation a)).symm,
    fieldAverage_pullback]
  exact logField_pullback_translation_inv hG a _

end Translation

/-- **The centre of a cell of `T^{(i)}` is the fine point of `T^{(0)}` with its centre**
(`Scales.centre_cellCentreHom` at `j = 0`, `Scales.centre_cells_zero`). -/
theorem Scales.centre_eq_cellCentreHom_zero (S : Scales) {i : ℕ} (hi : i ≤ S.k)
    (a : Site (S.cellNum i)) :
    (S.cells i hi).centre a = S.cellCentreHom (Nat.zero_le i) hi a := by
  rw [← S.centre_cellCentreHom (Nat.zero_le i) hi a, Scales.centre_cells_zero]
  exact funext fun σ ↦ ZMod.natCast_zmod_val _

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The data of `U(B)` at the levels -/

/-- **`e^{iB_{j+1}(B)} = M^{j+1}(U(B))` near `B = 0`** (the definition of the lift, Supplement
`S-lem:level-lift`, inverted by Core `lem:logarithm`(ii)): in the regime, on every torus of the
chain and at every level `j + 1 ≤ n + 1`, the data `e^{iB_{j+1}(B)}` of the lift in the Landau gauge
(`levelLandauLift`) are the averages of the order `j + 1` of `e^{iB_0(B)}`, which lie in the ball
of the logarithm near `B = 0` (`analyticAt_fieldAverage_apply`, `expField_logField`). -/
theorem eventually_expField_levelLandauLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m j : ℕ, ∀ hj : j ≤ n,
      ∀ᶠ B in 𝓝 0, expField G.lieInput_of_compactSpace 1 (P.levelLandauLift n m j hj B) =
        fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj)
          (expField G.lieInput_of_compactSpace 1 (P.landauLift n m B)) := by
  filter_upwards [eventually_landauLift_zero, eventually_analyticAt_landauLift] with P h0 han
    n m j hj
  have hV : ∀ σ w, AnalyticAt ℝ (fun B ↦ (((expField G.lieInput_of_compactSpace 1
      (P.landauLift n m B) : GField G (P.chainScales n m).size) σ w : GLN) : Mat)) 0 :=
    fun σ w ↦ (analyticAt_expField_apply _ 1 σ w _).comp (han n m)
  have h1 : (expField G.lieInput_of_compactSpace 1 (P.landauLift n m 0) :
      GField G (P.chainScales n m).size) = 1 := by
    rw [h0 n m]
    exact expField_zero _ _
  have hnear (μ : Fin 4) (x : Site ((P.chainScales n m).cellNum (j + 1))) :
      ∀ᶠ B in 𝓝 0, ‖((fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
        (Nat.succ_le_succ hj) (expField G.lieInput_of_compactSpace 1 (P.landauLift n m B)) μ x :
          GLN) : Mat) - 1‖ ≤ P.r := by
    refine ((analyticAt_fieldAverage_apply _ P.isLogRadius hV h1 _ μ x).continuousAt.sub
      continuousAt_const).norm.eventually (Iic_mem_nhds ?_)
    simp only [Pi.sub_apply]
    rw [h1]
    -- `erw`: the level is reached through `Nat.succ_le_succ hj : j.succ ≤ n.succ`, which is a
    -- proof of `j + 1 ≤ (P.chainScales n m).k` only up to unfolding `chainScales`.
    erw [fieldAverage_one]
    simpa using P.isLogRadius.pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with B hB
  exact expField_logField _ P.isLogRadius fun μ x ↦ by simpa using hB μ x

/-! ### `S-lem:level-lift`(i) in the Landau gauge -/

/-- **`U(B)` is a gauge transform of the configuration of each level at the lift**
(Supplement `S-lem:level-lift`(i), in the Landau gauge; Core `lem:minimal-sums`(ii)): in the
regime, on every torus of the chain and at every level
`j + 1 ≤ n + 1`, for the real fields `B` of `T^{(n+1)}` near `0` there is a gauge transformation
`u` of the fine lattice with values in `G` such that `U(B) = U^L_{j+1}(B_{j+1}(B))^u`, with the
configuration `U^L_{j+1}` in the Landau gauge of the level (`levelLandauConfig`) and the lift
`B_{j+1}(B) = (1/i) log M^{j+1}(U(B))` (`levelLandauLift`).

The proof is the source's.  `U(B)` is a critical configuration of the torus sequence of the order
`n + 1` (`eventually_criticalField_chainLandauConfig`) in `𝔘(a^v_1/2)`, being a transform of the
moved minimiser (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`,
`eventually_mem_regularFields_levelMinimiserField`); so the minimal configuration of its averages
of the order `j + 1` is in its orbit under `𝒢_𝐁` (`prop:comparison`(i), `thm:minimiser`(ii):
`IsCritical.restrict_stepBackgroundField_torus_mem_orbit`), and these averages are
`e^{iB_{j+1}(B)}` (`eventually_expField_levelLandauLift`), whose minimal configuration is the moved
minimiser of the level, a transform of `U^L_{j+1}(B_{j+1}(B))`. -/
theorem eventually_exists_chainLandauConfig_eq_gauge_levelLandauConfig
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, ∃ u : Site (P.chainScales n m).size → G.carrier,
          P.chainLandauConfig n m B =
            (P.levelLandauConfig n m j hj (P.levelLandauLift n m j hj B)).gauge
              fun x ↦ (u x : GLN) := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig,
    eventually_toConfig_expField_landauLift, eventually_criticalField_chainLandauConfig,
    eventually_expField_levelLandauLift, eventually_levelLandauLift_zero,
    eventually_analyticAt_levelLandauLift] with P hgauge hexp hcrit hexpL h0 han n m j hj
  have hB₃ := P.K.one_le_B₃
  have ha₁ := P.K.a₁v_pos
  have ha₀ : 2 * P.K.B₃ * P.K.a₁v ≤ P.K.a₀v := P.K.two_mul_B₃_mul_a₁v_le
  have hc₂ : P.K.a₀v ≤ regAvgSmallConst G P.r L := P.K.a₀v_le_regAvgSmallConst
  have hα : P.K.a₁v / 2 ≤ P.K.a₀v := by nlinarith
  have hK (q : ℕ) (hq : q ≤ (P.chainScales n m).k) :=
    P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R q hq))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have ht : Tendsto (P.levelLandauLift n m j hj) (𝓝 0) (𝓝 0) := by
    simpa only [h0 n m j hj] using (han n m j hj).continuousAt.tendsto
  filter_upwards [hgauge n m n le_rfl, ht.eventually (hgauge n m j hj), hexp n m,
    hcrit n m, hexpL n m j hj,
    P.eventually_mem_regularFields_levelMinimiserField (n := n) m le_rfl (half_pos ha₁)]
    with B ⟨u₁, hu₁, h₁⟩ ⟨u₃, hu₃, h₃⟩ hUexp hUcrit hBexp hreg
  set UG : GField G (P.chainScales n m).size :=
    expField G.lieInput_of_compactSpace 1 (P.landauLift n m B)
  replace hUexp : UG.toConfig = P.chainLandauConfig n m B := hUexp
  -- `U(B)` is the transform of the moved minimiser by `w⁻¹`
  set w : GaugeTransform G.carrier (P.chainScales n m).size :=
    GaugeTransform.ofFun fun x ↦ ⟨u₁ x, hu₁ x⟩
  have hw : P.levelMinimiserField n m n le_rfl B = w • UG := by
    refine GField.toConfig_injective ?_
    rw [GField.toConfig_smul_eq_gauge, hUexp, P.toConfig_levelMinimiserField, h₁]
    rfl
  have hreg' : SupportField.restrict Finset.univ UG ∈
      regularFields (P.chainTorus n m) Finset.univ G.lieInput_of_compactSpace (P.K.a₁v / 2) := by
    have e : UG = w⁻¹ • P.levelMinimiserField n m n le_rfl B := by rw [hw, inv_smul_smul]
    rw [e, GField.smul_eq_gauge]
    exact gauge_mem_regularFields hreg _
  -- `U(B)` is critical for its averages of the order `n + 1`
  have hcrit' : IsCritical P.isLogRadius (P.chainTorus n m) Finset.univ
      G.lieInput_of_compactSpace P.K.a₀v
      (Data.ofLayer (n + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (n + 1)
        (Nat.succ_le_succ le_rfl) UG)) (SupportField.restrict Finset.univ UG) := by
    refine isCritical_restrict_univ_iff_criticalField.2
      ⟨⟨regularFields_mono hα hreg', DomainSeq.restrict_univ_mem_fieldsWithData_torus_ofLayer
        P.isLogRadius _ UG⟩, ?_⟩
    rw [hUexp]
    exact hUcrit
  -- the minimal configuration of its averages of the order `j + 1` is in its orbit
  have horb := IsCritical.restrict_stepBackgroundField_torus_mem_orbit
    (𝔱 := TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
    hRM.two_mul_L_le
    (hK (j + 1) (Nat.succ_le_succ hj)) (Nat.succ_le_succ hj) (half_pos ha₁).le
    (by change P.K.a₁v / 2 ≤ regAvgSmallConst G P.r L; linarith) (by linarith) hreg' hcrit'
  have hdata : Data.ofLayer (j + 1) (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
      (Nat.succ_le_succ hj) UG) =
      Data.expLayer G.lieInput_of_compactSpace (j + 1) (P.levelLandauLift n m j hj B) := by
    rw [← hBexp, Data.expLayer_eq_ofLayer]
    congr 1
    funext μ x
    simp [expField_apply]
  rw [hdata] at horb
  obtain ⟨g, -, hg⟩ := DomainSeq.restrict_univ_mem_orbit_detGauges_iff.1 horb
  -- `U(B)` is the transform of `U_{j+1}(e^{iB'})` by `g⁻¹`, and that of `U^L_{j+1}(B')` by `u₃`
  have e : P.chainLandauConfig n m B =
      (P.levelMinimiser n m j hj (P.levelLandauLift n m j hj B)).gauge
        fun x ↦ ((g⁻¹ x : G.carrier) : GLN) := by
    rw [← hUexp, ← P.toConfig_levelMinimiserField, ← GField.toConfig_smul_eq_gauge]
    exact congrArg GField.toConfig (eq_inv_smul_iff.2 hg.symm)
  refine ⟨fun x ↦ g⁻¹ x * ⟨u₃ x, hu₃ x⟩, ?_⟩
  rw [e, h₃, Config.gauge_gauge]
  rfl

/-! ### The lift of a field invariant under `T_p` -/

/-- **`B_{j+1}(P_q B)` is invariant under the translations `T_p` read on `T^{(j+1)}`**, for `B` near
`0`, in the regime (Supplement `S-lem:top-taylor`(i), "`B_k` commutes with these translations"):
`B_0(P_q B)` is invariant under `T_p` read on the fine lattice
(`eventually_fieldEquiv_translation_landauLift_planeWaveAverage`), the translation of `T^{(j+1)}`
by `τ` read on the level lifts to that by the centre of `τ` (`centre_levelTranslationHom`), and the
chart average commutes with the translations (`Scales.chartAverage_fieldEquiv_translation_centre`,
Core `lem:average`(iv)). -/
theorem eventually_fieldEquiv_translation_levelLandauLift_planeWaveAverage
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, ∀ τ ∈ (planeWave q).ker,
          (LatticeSymm.translation (P.levelTranslationHom n m j τ)).fieldEquiv _
            (P.levelLandauLift n m j hj (planeWaveAverage _ q B)) =
            P.levelLandauLift n m j hj (planeWaveAverage _ q B) := by
  filter_upwards [eventually_fieldEquiv_translation_landauLift_planeWaveAverage]
    with P hP n m q j hj
  filter_upwards [hP n m q] with B hB τ hτ
  have h := Scales.chartAverage_fieldEquiv_translation_centre G.lieInput_of_compactSpace
    P.isLogRadius (P.succ_le_chainScales_k m ⟨j, Nat.lt_succ_of_le hj⟩)
    (P.levelTranslationHom n m j τ) (P.landauLift n m (planeWaveAverage _ q B))
  rw [P.centre_levelTranslationHom m ⟨j, Nat.lt_succ_of_le hj⟩ τ,
    Scales.centre_eq_cellCentreHom_zero] at h
  exact h.symm.trans (congrArg ((P.chainScales n m).chartAverage G.lieInput_of_compactSpace
    P.isLogRadius (j + 1) (Nat.succ_le_succ hj)) (hB τ hτ))

/-- **The average over `T_p` fixes `B_{j+1}(P_q B)`**, for `B` near `0`, in the regime
(`eventually_fieldEquiv_translation_levelLandauLift_planeWaveAverage`, `kerAverage_eq_self`). -/
theorem eventually_kerAverage_levelLandauLift_planeWaveAverage [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, kerAverage _ (P.levelTranslationHom n m j) (planeWave q)
            (P.levelLandauLift n m j hj (planeWaveAverage _ q B)) =
          P.levelLandauLift n m j hj (planeWaveAverage _ q B) := by
  filter_upwards [eventually_fieldEquiv_translation_levelLandauLift_planeWaveAverage]
    with P hP n m q j hj
  filter_upwards [hP n m q j hj] with B hB
  exact kerAverage_eq_self hB

end ZeroCouplingSetting

end CoreLean.WilsonLoop
