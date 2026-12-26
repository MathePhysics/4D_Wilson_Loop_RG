module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.LevelLandauConfig
public import CoreLean.WilsonLoop.Core.TorusMinimiserCellGauge

/-!
# The configuration of a level in the Landau gauge along the gauge transformations of the level

The configuration `U^L_{j+1}(B) = e^{ia₀𝓗(𝔟_B)}` in the Landau gauge of the data `e^{iB}` of the
level `j + 1` (`ZeroCouplingSetting.levelLandauConfig`) at the field `B'' = log((e^{iB'})^g)` of
the data transformed by a gauge transformation `g` of the level is a gauge transform of
`U^L_{j+1}(B')` by a gauge transformation of the fine lattice with values in `G` (Core
`lem:problem-covariance`, `thm:minimiser`(ii)), for `(B', g)` near `(0, 1)`: the lift of `g`
constant on the cells of the level carries the minimiser of `e^{iB'}` to that of `(e^{iB'})^g`
(`torusMovedMinimiser_gauge_cubeOf`).  This file proves that, with the facts on the transformed
data which the covariance of `eventually_levelLandauConfig_logField_gauge` reads: the field
`log((e^{iB'})^g)` tends to `0` as `(B', g)` tends to `(0, 1)`, and it is invariant under the
translations which fix `B'` and `g`.

## Main statements

* `CoreLean.WilsonLoop.tendsto_expField_gauge`: `(e^{iB'})^g → 1` as `(B', g) → (0, 1)`.
* `CoreLean.WilsonLoop.tendsto_logField_expField_gauge`: `log((e^{iB'})^g) → 0` as
  `(B', g) → (0, 1)`.
* `CoreLean.WilsonLoop.eventually_expField_logField_expField_gauge`:
  `e^{i log((e^{iB'})^g)} = (e^{iB'})^g` near `(0, 1)`.
* `CoreLean.WilsonLoop.logField_expField_gauge_add`: `log((e^{iB'})^g)` is invariant under the
  translations which fix `B'` and `g`.
* `CoreLean.WilsonLoop.eventually_exists_levelLandauConfig_logField_gauge_eq_gauge`:
  `U^L_{j+1}(log((e^{iB'})^g)) = U^L_{j+1}(B')^u` for a gauge transformation `u` with values in
  `G`, for `(B', g)` near `(0, 1)`.

## References

* Core `lem:problem-covariance`, `thm:minimiser`(ii), `lem:axial-representative`,
  `thm:background-field`(ii).
* Supplement `S-prop:current-total` ("The lift").
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup RetainedVariational

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The field of the transformed data -/

section TransformedData

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The transformed data tend to `1`**: `(e^{iB'})^g → 1` as `(B', g) → (0, 1)`, the
gauge transformation and the chart being continuous (`GField.continuous_gauge`,
`continuous_expField`). -/
theorem tendsto_expField_gauge :
    Tendsto (fun x : (Fin 4 × Site n → LieSpace hG) × (Site n → G.carrier) ↦
        (expField hG 1 x.1).gauge x.2) (𝓝 (0, 1)) (𝓝 1) := by
  have h₁ : (expField hG (1 : GField G n) 0).gauge 1 = 1 := by
    funext μ x
    simp [GField.gauge]
  exact ((GField.continuous_gauge.comp (((continuous_expField hG 1).comp continuous_fst).prodMk
    continuous_snd)).tendsto ((0 : Fin 4 × Site n → LieSpace hG), (1 : Site n → G.carrier)))
    |>.mono_right (le_of_eq (congrArg 𝓝 h₁))

/-- **The field of the transformed data tends to `0`**: `log((e^{iB'})^g) → 0` as
`(B', g) → (0, 1)` (`tendsto_expField_gauge`, `continuousAt_logField`). -/
theorem tendsto_logField_expField_gauge :
    Tendsto (fun x : (Fin 4 × Site n → LieSpace hG) × (Site n → G.carrier) ↦
        logField hG 1 ((expField hG 1 x.1).gauge x.2)) (𝓝 (0, 1)) (𝓝 0) := by
  simpa [Function.comp_def, logField_self] using
    (continuousAt_logField hG (1 : GField G n)).tendsto.comp (tendsto_expField_gauge hG)

/-- **The field of the transformed data is invariant under the translations which fix the data**:
if `B'` and `g` are invariant under the translation by `s`, so is `log((e^{iB'})^g)`. -/
theorem logField_expField_gauge_add {A : Fin 4 × Site n → LieSpace hG} {g : Site n → G.carrier}
    {s : Site n} (hA : ∀ c : Fin 4 × Site n, A (c.1, c.2 + s) = A c) (hg : ∀ y, g (y + s) = g y)
    (c : Fin 4 × Site n) :
    logField hG 1 ((expField hG 1 A).gauge g) (c.1, c.2 + s) =
      logField hG 1 ((expField hG 1 A).gauge g) c := by
  simp only [logField_apply, GField.gauge, expField_apply, Pi.one_apply, hg, hA, Prod.mk.eta]
  rw [add_right_comm, hg]

/-- **The transformed data are the exponential of their field** near `(B', g) = (0, 1)`:
`e^{i log((e^{iB'})^g)} = (e^{iB'})^g`, the transformed data being near `1`
(`tendsto_expField_gauge`) where the logarithm inverts the exponential
(`eventually_expField_logField`). -/
theorem eventually_expField_logField_expField_gauge [NeZero n] {r : ℝ} (hr : G.IsLogRadius r) :
    ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site n → LieSpace hG), (1 : Site n → G.carrier)),
      expField hG 1 (logField hG 1 ((expField hG 1 x.1).gauge x.2)) =
        (expField hG 1 x.1).gauge x.2 :=
  (tendsto_expField_gauge hG).eventually (eventually_expField_logField hG hr 1)

end TransformedData

/-! ### The configuration of a level near `0` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The configuration of a level at the field of the transformed data is a gauge transform of
the configuration at the field** (Core `lem:problem-covariance`, `thm:minimiser`(ii),
`lem:axial-representative`; Supplement `S-prop:current-total`, "The lift"): in the regime, on every
torus of the chain and at every level `j + 1 ≤ n + 1`, for a field
`B'` of the level near `0` and a gauge transformation `g` of the level near the identity,
`U^L_{j+1}(log((e^{iB'})^g)) = U^L_{j+1}(B')^u` for a gauge transformation `u` of the fine lattice
with values in `G`.

The proof: `U^L_{j+1}(B)` is a transform by a gauge transformation with values in `G` of the
moved minimiser `U_{j+1}(e^{iB})` (`eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig`),
at `B = B'` and at `B = log((e^{iB'})^g)`, which tends to `0` (`tendsto_logField_expField_gauge`);
the data `e^{iB'}` are regular (`Data.eventually_isRegularData_expLayer`).  The lift
`ĝ(x) = g(B^{(j+1)}(x))` of `g` to the fine lattice preserves the axial gauge of the torus sequence
and carries the data `e^{iB'}` of the level to `(e^{iB'})^g = e^{i log((e^{iB'})^g)}`
(`eventually_expField_logField_expField_gauge`), so the minimiser of the transformed data is the
transform by `ĝ` of the minimiser of `e^{iB'}` (`torusMovedMinimiser_gauge_cubeOf`, Core
`lem:problem-covariance` with `thm:minimiser`(ii)). -/
theorem eventually_exists_levelLandauConfig_logField_gauge_eq_gauge [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (j : ℕ) (hj : j ≤ n),
        ∀ᶠ x in 𝓝 ((0 : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
            LieSpace G.lieInput_of_compactSpace),
          (1 : Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier)),
          ∃ u : Site (P.chainScales n m).size → GLN, (∀ z, u z ∈ G.carrier) ∧
            P.levelLandauConfig n m j hj
                (logField G.lieInput_of_compactSpace 1
                  ((expField G.lieInput_of_compactSpace 1 x.1).gauge x.2)) =
              (P.levelLandauConfig n m j hj x.1).gauge u := by
  filter_upwards [eventually_exists_levelMinimiser_eq_gauge_levelLandauConfig (G := G) (L := L)]
    with P hP n m j hj
  set hG := G.lieInput_of_compactSpace
  have hK : P.K.Fits (P.levelTorus n m j hj) := P.fitsBlock_chainScales _
  have hreg := Data.eventually_isRegularData_expLayer (hr := P.isLogRadius)
    (D := P.levelTorus n m j hj) (W := Finset.univ) hG (j + 1) P.K.a₁v_pos
  have hfst : Tendsto (fun x : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      LieSpace hG) × (Site ((P.chainScales n m).cellNum (j + 1)) → G.carrier) ↦ x.1)
      (𝓝 (0, 1)) (𝓝 0) :=
    continuous_fst.tendsto _
  filter_upwards [hfst.eventually (hP n m j hj), hfst.eventually hreg,
    (tendsto_logField_expField_gauge hG).eventually (hP n m j hj),
    eventually_expField_logField_expField_gauge hG P.isLogRadius]
    with x ⟨u₁, hu₁, h₁⟩ hr₁ ⟨u₂, hu₂, h₂⟩ hx
  set ĝ : Site (P.chainScales n m).size → G.carrier :=
    fun z ↦ x.2 (((P.chainScales n m).cells (j + 1) (Nat.succ_le_succ hj)).cubeOf z)
  have key : P.levelMinimiser n m j hj (logField hG 1 ((expField hG 1 x.1).gauge x.2)) =
      (P.levelMinimiser n m j hj x.1).gauge fun z ↦ (ĝ z : GLN) :=
    torusMovedMinimiser_gauge_cubeOf hK.two_mul_L_le (P.isMinimalOrbit.minimalOrbit_univ hK)
      P.K.a₁v_pos.le hr₁ x.2 hx
  refine ⟨u₂⁻¹ * (fun z ↦ (ĝ z : GLN)) * u₁,
    fun z ↦ G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.inv_mem (hu₂ z)) (ĝ z).2) (hu₁ z), ?_⟩
  rw [← Config.gauge_gauge_inv (P.levelLandauConfig n m j hj _) u₂, ← h₂, key, h₁,
    Config.gauge_gauge, Config.gauge_gauge]

end CoreLean.WilsonLoop
