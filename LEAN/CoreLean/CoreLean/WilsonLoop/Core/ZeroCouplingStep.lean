module

public import CoreLean.WilsonLoop.Core.ZeroCoupling

@[expose] public section

/-!
# `Z^{(j)}(U_{j+1}(e^{iB})) > 0` near `B = 0` — the data `e^{iB}` as a point of a step

The function `F_m(B) = log Z^{(n)}(U_{n+1}(e^{iB}))` of `Core/ZeroCoupling.lean`, and the
functionals `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels `j + 1 ≤ n + 1` on the same torus
(`ZeroCouplingSetting.levelFunction`), take the logarithm of the Gaussian normalisation `Z^{(j)}`
at the moved minimiser `U_{j+1}(e^{iB})`.  This file proves that `Z^{(j)} > 0` there for `B` near
`0` ([WL] `lem:zero-coupling-family`, Core `thm:small-field-step`(iii)), and that the hypotheses
of its closed form hold there (a real average and a positive definite form `Γ`), by reducing the
statements about `U_{j+1}(e^{iB})` to the statements about the steps (`StepPoint`): for `B` near
`0` the data `e^{iB}` are regular with every constant `ε > 0` (Core `thm:background-field`,
qualitatively), so the point of the step at the data `e^{iB}` is in the setting of a step.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelStepPoint P n m j hj B ε`: the point of the step
  `j + 1 ≤ n + 1` at the data `e^{iB}` on the torus `𝕋_m` of the chain for the step `n + 1`, whose
  background is `U_{j+1}(e^{iB})` (`levelStepPoint_background`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.continuousAt_dataPlaqField_one`: the data on the plaquettes are
  continuous at the trivial data, on every layer and for every sequence of domains.
* `CoreLean.WilsonLoop.Data.eventually_isRegularData_expMul`,
  `CoreLean.WilsonLoop.Data.eventually_isRegularData_expLayer`: the data `e^{iB} V₀` are regular
  for `B` near `0` with every constant larger than that of `V₀`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_isStepSetting_levelStepPoint`: for `B` near
  `0` the point of the step at the data `e^{iB}` is in the setting of a step; the reduction through
  which the statements about the steps apply at `U_{j+1}(e^{iB})`.
* `CoreLean.WilsonLoop.exists_eventually_isRealUnitAverage_posDef_levelMinimiser`,
  `CoreLean.WilsonLoop.eventually_isRealUnitAverage_posDef_levelMinimiser`: at
  `U_{j+1}(e^{iB})`, for `B` near `0`, the average is real and the form `Γ` positive definite, the
  hypotheses of the closed form of `Z^{(j)}`, at every setting with `L^e ≥ M_c`.
* `CoreLean.WilsonLoop.exists_eventually_mul_sum_norm_sq_le_unitRealForm_levelMinimiser`,
  `CoreLean.WilsonLoop.exists_eventually_mul_sum_norm_sq_le_unitRealForm`: at `U_{j+1}(e^{iB})`,
  for `B` near `0`, `Γ` is coercive with a constant `γ₀ > 0` uniform in the torus, at every setting
  with `L^e ≥ M_c`.
* `CoreLean.WilsonLoop.exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser`,
  `CoreLean.WilsonLoop.eventually_pos_gaussianNormalisation_torusMovedMinimiser`:
  `Z^{(j)}(U_{j+1}(e^{iB})) > 0` for `B` near `0`, at every setting with `L^e ≥ M_c`, `M_c`
  depending on `L` and `G` only.

## Implementation notes

* **Uniformity.**  The regime of the settings (`ZeroCouplingSetting.regime`) lets `r_G`, `a^v_0`,
  `a^v_1` and `B₃` vary, so the block size `M_c` of the statements about the steps must not depend
  on them: the statements used are the explicit forms with `M_c` depending on `L` and `G` only
  (`StepPoint.exists_isRealUnitAverage_posDef_background`), and the constant `ε` of the
  regularity of the data is chosen after the setting.
* **Regularity.**  Core `thm:background-field`(iii) bounds the constant of the data `V_B` by
  `C'_d ε₁` for `‖B‖ ≤ C_d ε₁`; here only the qualitative statement is used, from the continuity
  of the data on the plaquettes in the data (`IsRegularData.eventually_nhds`).  At the level
  `j + 1 < n + 1` the domains of the layers above `j + 1` are empty and the data on their
  plaquettes are block averages of the data of the layer below, continuous at the trivial data
  (`DomainSeq.continuousAt_dataPlaqField_one`).  At the last level every domain is the torus, and
  the data on the plaquettes are the data.

## References

* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core, `def:step-setting`, `thm:small-field-step`(iii), `thm:background-field`,
  `def:polarisation`.
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data on the plaquettes near the trivial data -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {r : ℝ} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ}

/-- **The data on the plaquettes are continuous at the trivial data**, on every layer and for every
sequence of domains (Core `def:regular-data`): on the bonds with an end in `Ω_j` they are the
datum `V_j`, and on the others the average `M(V_{j-1})`, which is continuous where the loops of the
bond lie in the ball of radius `r_G` (`continuousOn_blockAverage_apply`), a neighbourhood of the
trivial field, whose loops are trivial (`Config.avgLoopsLtAt_one`,
`Config.eventually_avgLoopsLtAt`). -/
theorem continuousAt_dataPlaqField_one
    (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (j : ℕ) (hj : j ≤ S.k) :
    ContinuousAt (fun V : Data G S ↦ dataPlaqField hr D V j hj) 1 := by
  cases j with
  | zero => exact (continuous_dataPlaqField_zero hr D hj).continuousAt
  | succ j =>
    refine continuousAt_dataPlaqField_succ hr D hj fun b _ ↦ ?_
    have e := (S.L_mul_cellNum_succ (by omega : j < S.mT + S.k)).symm
    have hf : Continuous fun V : Data G S ↦ (V j).cast e :=
      (GField.continuous_cast _).comp (continuous_apply j)
    have hU : ∀ σ w, ContinuousAt (fun V : Data G S ↦
        ((((V j).cast e).toConfig σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
          Matrix (Fin N) (Fin N) ℂ)) 1 :=
      fun σ w ↦ (Units.continuous_val.comp ((continuous_apply w).comp
        ((continuous_apply σ).comp (GField.continuous_toConfig.comp hf)))).continuousAt
    have h1 : (((1 : Data G S) j).cast e).toConfig.AvgLoopsLtAt r S.L b.1 b.2 := by
      rw [Pi.one_apply, GField.cast_one, GField.toConfig_one]
      exact Config.avgLoopsLtAt_one hr.pos
    exact (continuousOn_blockAverage_apply hr S.odd_L (S.two_le_cellNum (j + 1)) b.1 b.2
      (fun σ w _ _ ↦ ((continuous_apply w).comp ((continuous_apply σ).comp hf)).continuousOn)
      fun _ h ↦ h).continuousAt
      ((Config.eventually_avgLoopsLtAt hU h1).mono fun _ h ↦ h.avgLoopsAt)

end DomainSeq

/-! ### The data `e^{iB} V₀` near `B = 0` -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- The data `e^{iB} V₀` depend continuously on `B`. -/
theorem continuous_expMul (V₀ : Data G S) :
    Continuous fun B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG ↦ expMul hG B V₀ :=
  continuous_pi fun j ↦ continuous_pi fun μ ↦ continuous_pi fun x ↦
    (LieSpace.continuous_expChart.comp ((continuous_apply (μ, x)).comp (continuous_apply j))).mul
      continuous_const

/-- The data `e^{iB}` of the layer `j` depend continuously on `B`. -/
theorem continuous_expLayer (j : ℕ) : Continuous (expLayer (S := S) hG j) :=
  (continuous_expMul hG 1).comp
    (continuous_single (A := fun j ↦ Fin 4 × Site (S.cellNum j) → LieSpace hG) j)

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  {D : DomainSeq S e he R} {W : Finset (Site S.size)}

/-- **The data `V_B = e^{iB} V₀` are regular for `B` near `0`** with every constant `ε > ε₀`, for
data `V₀` regular with the constant `ε₀` at which the data on the plaquettes are continuous
(`IsRegularData.eventually_nhds`, `continuous_expMul`).  This is a qualitative companion of Core
`thm:background-field`(iii), which gives the constant `C'_d ε₁` on `‖B‖ ≤ C_d ε₁`. -/
theorem eventually_isRegularData_expMul {V₀ : Data G S} {ε₀ ε : ℝ}
    (hV₀ : IsRegularData hr D W V₀ ε₀) (hε : ε₀ < ε)
    (hc : ∀ j (hj : j ≤ S.k), ContinuousAt (fun V ↦ dataPlaqField hr D V j hj) V₀) :
    ∀ᶠ B in 𝓝 0, IsRegularData hr D W (expMul hG B V₀) ε :=
  ((continuous_expMul hG V₀).tendsto' 0 V₀ (expMul_zero hG V₀)).eventually
    (hV₀.eventually_nhds hε hc)

/-- **The data `e^{iB}` of the layer `j` are regular for `B` near `0`** with every constant
`ε > 0`, for every sequence of domains: the trivial data are regular with the constant `0`
(`isRegularData_one`), and the data on the plaquettes are continuous at them
(`DomainSeq.continuousAt_dataPlaqField_one`, `eventually_isRegularData_expMul`). -/
theorem eventually_isRegularData_expLayer (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 0, IsRegularData hr D W (expLayer hG j B) ε :=
  ((continuous_single (A := fun j ↦ Fin 4 × Site (S.cellNum j) → LieSpace hG) j).tendsto' 0 0
    (Pi.single_zero j)).eventually
    (eventually_isRegularData_expMul hG (isRegularData_one hr D W) hε
      (DomainSeq.continuousAt_dataPlaqField_one hr D))

end Data

/-! ### The point of the step at the data `e^{iB}` -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The point of the step `j + 1 ≤ n + 1` at the data `e^{iB}` on the torus `𝕋_m` of the chain**
for the step `n + 1` (Core, `def:step-setting` in the torus setting of `thm:small-field-step`,
`def:polarisation`): the point of a step (`StepPoint`) with the scales of `𝕋_m`, the torus sequence
`𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, the mean rule, the data `e^{iB}` of the layer `j + 1`
(`Data.expLayer`), the numbers `a^v_0, a^v_1, B₃` of the setting and the constant `ε` of the
regularity of the data.  Its background is `U_{j+1}(e^{iB})` (`levelStepPoint_background`), so the
statements about the steps (`StepPoint.smallSteps`, `StepPoint.blockSmallSteps` and their explicit
forms) apply to the moved minimiser through it, once the point is in the setting of a step
(`eventually_isStepSetting_levelStepPoint`). -/
@[simps]
def levelStepPoint (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace)
    (ε : ℝ) : StepPoint G where
  S := P.chainScales n m
  e := P.e
  e_le_mT := Scales.le_mT_torusChain
  R := P.R
  D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
    (Nat.succ_le_succ hj)
  𝔱 := TransportRule.mean _ P.isLogRadius G.lieInput_of_compactSpace
  n := j
  succ_le_k := Nat.succ_le_succ hj
  V := Data.expLayer G.lieInput_of_compactSpace (j + 1) B
  a₀v := P.K.a₀v
  a₁v := P.K.a₁v
  B₃ := P.K.B₃
  ε₁ := ε

/-- The background of the point of the step at the data `e^{iB}` is `U_{j+1}(e^{iB})`. -/
@[simp]
theorem levelStepPoint_background (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace)
    (ε : ℝ) :
    (P.levelStepPoint n m j hj B ε).background P.isLogRadius G.lieInput_of_compactSpace =
      P.levelMinimiser n m j hj B :=
  rfl

/-- The data of the form at the background of the point of the step at the data `e^{iB}` are the
data of the level at `U_{j+1}(e^{iB})`. -/
@[simp]
theorem levelStepPoint_backgroundData (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace)
    (ε : ℝ) :
    (P.levelStepPoint n m j hj B ε).backgroundData P.isLogRadius G.lieInput_of_compactSpace =
      P.levelUnitData n m j hj (P.levelMinimiser n m j hj B) :=
  rfl

/-- **For `B` near `0` the point of the step at the data `e^{iB}` is in the setting of a step**
(Core, `def:step-setting`), at every level `j + 1 ≤ n + 1` of a torus of the chain which admits
the step `n + 1`, for every bound `M_c ≤ L^e` and every constant `ε > 0` with `4 B₃ ε ≤ a^v_1`:
`R ≥ 27` and the minimal orbit of the torus come from the setting (`fitsBlock_of_admitsStep`,
`IsMinimalOrbit.minimalOrbit_univ`), `Ω_{j+2} = ∅` from the torus sequence, and the data `e^{iB}`
are regular with the constant `ε` for `B` near `0` (`Data.eventually_isRegularData_expLayer`).
This is the reduction of the statements about `U_{j+1}(e^{iB})` to those about the steps. -/
theorem eventually_isStepSetting_levelStepPoint {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) {Mc : ℕ}
    (hMc : Mc ≤ L ^ P.e) {ε : ℝ} (hε : 0 < ε) (h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v) :
    ∀ᶠ B in 𝓝 0, (P.levelStepPoint n m j hj B ε).IsStepSetting P.isLogRadius
      G.lieInput_of_compactSpace Mc := by
  filter_upwards [Data.eventually_isRegularData_expLayer (W := Finset.univ)
    (D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)) (hr := P.isLogRadius) G.lieInput_of_compactSpace (j + 1) hε]
    with B hB
  exact
    { twentySeven_le_R := P.twentySeven_le_R
      blockSize_le := hMc
      Ω_eq_empty := DomainSeq.torus_Ω_of_lt (hp := Nat.succ_le_succ hj) (Nat.lt_succ_self _)
      minimalOrbit := P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_of_admitsStep hm _)
      four_mul_le := h₄
      isRegularData := hB }

/-- **The points of the steps at the data `e^{iB}` with a small constant**: for every bound
`M_c ≤ L^e` and every `a₉ > 0` there is a constant `ε ≤ a^v_1` such that, for `B` near `0`, the
point of the step at the data `e^{iB}` with the constant `ε` is in the setting of a step for `M_c`
(`eventually_isStepSetting_levelStepPoint`) and `M max(B₃, 0) ε ≤ a₉`, the smallness of the
statements about the steps (`StepPoint.exists_isRealUnitAverage_posDef_background`,
`DomainSeq.exists_unitLattice_positivity`).  The constant `ε` is chosen after the setting. -/
theorem exists_eventually_isStepSetting_levelStepPoint_mul_le {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) {Mc : ℕ}
    (hMc : Mc ≤ L ^ P.e) {a₉ : ℝ} (ha₉ : 0 < a₉) :
    ∃ ε ≤ P.K.a₁v, ∀ᶠ B in 𝓝 0, (P.levelStepPoint n m j hj B ε).IsStepSetting P.isLogRadius
      G.lieInput_of_compactSpace Mc ∧ ((L ^ P.e : ℕ) : ℝ) * (max P.K.B₃ 0 * ε) ≤ a₉ := by
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  have hM : (0 : ℝ) < (L ^ P.e : ℕ) := by have := P.three_le_L; positivity
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (a₉ / ((L ^ P.e : ℕ) * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos ha₉ (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (a₉ / ((L ^ P.e : ℕ) * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₉ : ((L ^ P.e : ℕ) : ℝ) * (max P.K.B₃ 0 * ε) ≤ a₉ := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (a₉ / ((L ^ P.e : ℕ) * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    rw [max_eq_left hB₃.le]
    linarith
  exact ⟨ε, by nlinarith [P.K.one_le_B₃],
    (P.eventually_isStepSetting_levelStepPoint hm hj hMc hε h₄).mono fun _ hB ↦ ⟨hB, h₉⟩⟩

end ZeroCouplingSetting

/-! ### `Z^{(n)}(U_{n+1}(e^{iB})) > 0` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (G L) in
/-- **At `U_{j+1}(e^{iB})`, for `B` near `0`, the average is real and `Γ = C^* Δ^{(j)} C` is
positive definite, for every setting with a large block size** (Core,
`prop:unit-linearising`(iv) and `thm:unit-lattice`(i) at the background `U_{j+1}(e^{iB})` of the
data `e^{iB}`): there is a block size `M_c`, depending on `L` and `G` only, such that for every
setting with `L^e ≥ M_c`, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits
the step `n + 1`, for `B` near `0` the data of the form at `U_{j+1}(e^{iB})`
(`ZeroCouplingSetting.levelUnitData`) have a real invertible average at the bonds of `𝖼(𝕋)` and a
positive definite form `Γ` on the functions on `𝖻^*(𝕋)`, the hypotheses of the closed form of
`Z^{(j)}` (`gaussianNormalisation_eq`).  The data `e^{iB}` are regular with every constant `ε > 0`
for `B` near `0` (`Data.eventually_isRegularData_expLayer`), so the point of the step at the data
`e^{iB}` (`ZeroCouplingSetting.levelStepPoint`), with `ε` so small that `4 B₃ ε ≤ a^v_1` and
`M B₃ ε ≤ a₉`, is in the setting of a step
(`ZeroCouplingSetting.eventually_isStepSetting_levelStepPoint`), where
`StepPoint.exists_isRealUnitAverage_posDef_background` applies. -/
theorem exists_eventually_isRealUnitAverage_posDef_levelMinimiser [ConnectedSpace G.carrier] :
    ∃ Mc : ℕ, ∀ P : ZeroCouplingSetting G L, Mc ≤ L ^ P.e → ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n), ∀ᶠ B in 𝓝 0,
        IsRealUnitAverage G P.r (P.chainScales n m).L
            (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).config
            (P.levelSets n m j hj).coarse ∧
          (unitRealForm G.lieInput_of_compactSpace
            (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B))
            (P.levelSets n m j hj).starBonds).PosDef := by
  obtain ⟨Mc, -, h⟩ :=
    StepPoint.exists_isRealUnitAverage_posDef_background G.lieInput_of_compactSpace L
  refine ⟨Mc, fun P hMc n m hm j hj ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h P.isLogRadius
  obtain ⟨ε, -, hε⟩ := P.exists_eventually_isStepSetting_levelStepPoint_mul_le hm hj hMc ha₉
  exact hε.mono fun B hB ↦ h (P.levelStepPoint n m j hj B ε) rfl hB.1 hB.2

/-- **At `U_{j+1}(e^{iB})`, for `B` near `0`, the average is real and `Γ = C^* Δ^{(j)} C` is
positive definite**, in the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain
which admits the step `n + 1` (`exists_eventually_isRealUnitAverage_posDef_levelMinimiser`; only
the condition `L^e ≥ M_c` of the regime is used). -/
theorem eventually_isRealUnitAverage_posDef_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n), ∀ᶠ B in 𝓝 0,
        IsRealUnitAverage G P.r (P.chainScales n m).L
            (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).config
            (P.levelSets n m j hj).coarse ∧
          (unitRealForm G.lieInput_of_compactSpace
            (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B))
            (P.levelSets n m j hj).starBonds).PosDef := by
  obtain ⟨Mc, h⟩ := exists_eventually_isRealUnitAverage_posDef_levelMinimiser G L
  exact ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ hMc ↦ h P hMc⟩

variable (G L) in
/-- **At `U_{j+1}(e^{iB})`, for `B` near `0`, `Γ = C^* Δ^{(j)} C` is coercive with a constant
uniform in the torus, for every setting with a large block size** (Core, `thm:unit-lattice`(i) at
the background `U_{j+1}(e^{iB})` of the data `e^{iB}`; at `B = 0`, the inequality in the proof
of Supplement `S-lem:coercive-step`, the coercivity of `C^{(j)}(1)⁻¹`): there are numbers
`γ₀ > 0` and `M_c`, depending on `L` and `G` only, such that for every setting with
`L^e ≥ M_c`, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`, for `B` near `0`, `γ₀ Σ_b tr v(b)² ≤ ⟨C v, Δ^{(j)} C v⟩` for every function `v` on
`𝖻^*(𝕋)` (`DomainSeq.exists_unitLattice_positivity` at the point of the step at `e^{iB}`). -/
theorem exists_eventually_mul_sum_norm_sq_le_unitRealForm_levelMinimiser
    [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∃ Mc : ℕ, ∀ P : ZeroCouplingSetting G L, Mc ≤ L ^ P.e → ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n), ∀ᶠ B in 𝓝 0,
        ∀ v, γ₀ * ∑ b, ‖v b‖ ^ 2 ≤ unitRealForm G.lieInput_of_compactSpace
          (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)) (P.levelSets n m j hj).starBonds
          v := by
  obtain ⟨γ₀, hγ₀, Mc, -, h⟩ :=
    DomainSeq.exists_unitLattice_positivity G.lieInput_of_compactSpace L
  refine ⟨γ₀, hγ₀, Mc, fun P hMc n m hm j hj ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h P.isLogRadius
  -- the bound at the point of a step, in the real form, before the point is specialised
  have h' := fun p hS hset hα T hT ↦ mul_sum_norm_sq_le_unitRealForm_of_le (h p hS hset hα T hT)
  obtain ⟨ε, -, hε⟩ := P.exists_eventually_isStepSetting_levelStepPoint_mul_le hm hj hMc ha₉
  filter_upwards [hε] with B hB
  -- read the goal at the point of the step, comparing the forms as quadratic forms: comparing
  -- their values, or rewriting the data inside them, unfolds the forms
  rw [show unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)) (P.levelSets n m j hj).starBonds =
      unitRealForm G.lieInput_of_compactSpace ((P.levelStepPoint n m j hj B ε).backgroundData
        P.isLogRadius G.lieInput_of_compactSpace) (P.levelSets n m j hj).starBonds from
    congrArg (unitRealForm G.lieInput_of_compactSpace · (P.levelSets n m j hj).starBonds)
      (ZeroCouplingSetting.levelStepPoint_backgroundData P n m j hj B ε).symm]
  exact h' (P.levelStepPoint n m j hj B ε) rfl hB.1 hB.2 (P.levelSets n m j hj).starBonds
    ((P.levelStepPoint n m j hj B ε).D.starBonds_stepCoordinateSets j
      (P.levelStepPoint n m j hj B ε).succ_le_k).subset

/-- **At `U_{j+1}(e^{iB})`, for `B` near `0`, `Γ` is coercive with a constant uniform in the
torus** (Core, `thm:unit-lattice`(i); at `B = 0` the inequality in the proof of Supplement
`S-lem:coercive-step`), in the regime: there is
`γ₀ > 0`, depending on `L` and `G` only, such that at every level `j + 1 ≤ n + 1` of every torus
of the chain which admits the step `n + 1`, `γ₀ Σ_b tr v(b)² ≤ ⟨C v, Δ^{(j)} C v⟩` for `B` near
`0`
(`exists_eventually_mul_sum_norm_sq_le_unitRealForm_levelMinimiser`). -/
theorem exists_eventually_mul_sum_norm_sq_le_unitRealForm [ConnectedSpace G.carrier] :
    ∃ γ₀ > (0 : ℝ), ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n), ∀ᶠ B in 𝓝 0,
        ∀ v, γ₀ * ∑ b, ‖v b‖ ^ 2 ≤ unitRealForm G.lieInput_of_compactSpace
          (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)) (P.levelSets n m j hj).starBonds
          v := by
  obtain ⟨γ₀, hγ₀, Mc, h⟩ := exists_eventually_mul_sum_norm_sq_le_unitRealForm_levelMinimiser G L
  exact ⟨γ₀, hγ₀, ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ hMc ↦
    h P hMc⟩⟩

variable (G L) in
/-- **`Z^{(j)}(U_{j+1}(e^{iB})) > 0` for `B` near `0`, for every setting with a large block size**
(Core, `thm:small-field-step`(iii) at the background `U_{j+1}(e^{iB})` of the data `e^{iB}`): there
is a block size `M_c`, depending on `L` and `G` only, such that for every setting with
`L^e ≥ M_c`, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`, `Z^{(j)} > 0` at `U_{j+1}(e^{iB})` for `B` near `0`: there the average is real and the form
`Γ` positive definite (`exists_eventually_isRealUnitAverage_posDef_levelMinimiser`,
`gaussianNormalisation_pos_of_posDef`). -/
theorem exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser [ConnectedSpace G.carrier] :
    ∃ Mc : ℕ, ∀ P : ZeroCouplingSetting G L, Mc ≤ L ^ P.e → ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, 0 < P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B) := by
  obtain ⟨Mc, h⟩ := exists_eventually_isRealUnitAverage_posDef_levelMinimiser G L
  exact ⟨Mc, fun P hMc n m hm j hj ↦ (h P hMc n m hm j hj).mono fun _ hB ↦
    gaussianNormalisation_pos_of_posDef hB.1 hB.2⟩

/-- **`Z^{(j)}(U_{j+1}(e^{iB})) > 0` for `B` near `0`** (Core, `thm:small-field-step`(iii) at the
background `U_{j+1}(e^{iB})` of the data `e^{iB}`, which are regular with a constant `O(‖B‖)`),
in the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`: the logarithm in the functional of the level is the real logarithm of a positive number.
Only the condition `L^e ≥ M_c` of the regime is used
(`exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser`, through the explicit form
`exists_pos_gaussianNormalisation_stepBackground` at the point
`ZeroCouplingSetting.levelStepPoint`). -/
theorem eventually_pos_gaussianNormalisation_torusMovedMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        ∀ᶠ B in 𝓝 0, 0 < P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B) := by
  obtain ⟨Mc, h⟩ := exists_eventually_pos_gaussianNormalisation_torusMovedMinimiser G L
  exact ZeroCouplingSetting.eventually_regime_iff.2 ⟨1, one_pos, Mc, fun P _ hMc ↦ h P hMc⟩

end CoreLean.WilsonLoop
