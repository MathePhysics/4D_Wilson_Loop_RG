module

public import CoreLean.WilsonLoop.Core.LevelMinimiserData
public import CoreLean.WilsonLoop.Core.RegularFieldsMove
public import CoreLean.WilsonLoop.Core.TorusMovedData
public import CoreLean.WilsonLoop.Core.TorusMovedField
public import CoreLean.WilsonLoop.Core.TorusRegularLevel
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The regular configurations of the levels of the tori of the chain

The fluctuation integral of the step `n + 1` on a torus `𝕋_m` of the chain (Core
`thm:small-field-step`(iii), `Continuum Limit Drafts/BALABAN_CORE.tex`) reads the old action at
the moved minimisers `U_n(A)` of the fluctuations.  Its bounds come from a chain of configurations
(`IsOldActionChain`), that of the regular configurations of the levels (`torusRegularLevel`, the
Lean form of `def:pair-space` at the critical configurations).  This file gives these
configurations and the moved minimisers on the tori of the chain, and proves that the moves of
the fluctuations keep the configurations regular and that the minimal configuration of the data
`e^{iB}`, `B` near `0`, is regular.

## Main definitions

* `ZeroCouplingSetting.chainRegularLevel`: the regular configurations of a level of `𝕋_m`.
* `ZeroCouplingSetting.chainAverageMinimiser`: the minimal configuration `U_j(M^j U)` of the
  averages of a configuration.
* `ZeroCouplingSetting.chainMovedMinimiser`: the moved minimiser `U_j(A)` of the step
  `j → j + 1` at a configuration.

## Main statements

* `ZeroCouplingSetting.exists_torusMovedField_eq_move_of_mem_chainRegularLevel` (Core
  `thm:fluctuation-coordinates`(i), `def:regular-data`): the field of a fluctuation is a small
  move `e^{iB}M^j U`, `‖B‖_∞ = O(t)`, of the regular data `M^j U`.
* `ZeroCouplingSetting.eventually_mem_chainRegularLevel_expChart` (`thm:minimiser`(i),
  `def:minimal`): `U_{j+1}(e^{iB})` is a regular configuration of its level, with the data
  `e^{iB}`, for `B` near `0`.
* `ZeroCouplingSetting.eventually_mapsTo_chainRegularLevel` (Core `lem:restriction`,
  `prop:space-stability`(ii)): the moves keep the configurations regular, from the margin `L⁻²`
  of the critical configurations and the move of the minimiser.
* `ZeroCouplingSetting.eventually_chainMovedMinimiser_mem_chainRegularLevel` (Core
  `thm:background-field`(iii), `lem:support-moved-minimiser`): the moved minimiser stays within
  `O(t)` of the minimal configuration of the averages, uniformly in the depth, from the stability
  of the regular fields under the small moves (`restrict_move_mem_regularFields_torus`).
* `ZeroCouplingSetting.eventually_fieldAverage_chainMovedMinimiser` (Core
  `thm:background-field`(iii), `def:minimal`): the averages of the moved minimiser are the field
  of the fluctuation.
* `ZeroCouplingSetting.eventually_chainMovedMinimiser_critical` (Core
  `thm:background-field`(iii), `def:minimal`): the moved minimiser is the minimal configuration of
  its averages.
* `ZeroCouplingSetting.eventually_chainMovedMinimiser_eq_gauge_move` (Core
  `thm:fluctuation-coordinates`(i), `thm:background-field`(ii)–(iii)): the moved minimiser is a
  gauge transform of `e^{ia₀𝓗} U_j(M^j U)`, with `𝓗` of size `O(t)` in the norm of
  `eq:background-bounds`, from the field of the fluctuation (`exists_torusMovedField_eq_move`)
  and the minimal configuration of moved data
  (`MinimiserConstants.exists_torusBackground_move_eq_gauge`, from upstream's background field
  through `MinimiserConstants.exists_backgroundField_isMinimal`).

## References

* Core `def:pair-space`(iv), `def:regular-fields`, `def:minimal`, `thm:minimiser`(i),
  `thm:background-field`(iii), `lem:support-moved-minimiser`, `lem:critical-membership`,
  `lem:restriction`, `prop:comparison`(i), `prop:space-stability`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The regular configurations of the level `j`** of the torus `𝕋_m` of the chain, with the
constant `α` (`torusRegularLevel`). -/
abbrev chainRegularLevel (n m : ℕ) (α : ℝ) (j : ℕ) (hj : j ≤ (P.chainScales n m).k) :
    Set (GField G (P.chainScales n m).size) :=
  torusRegularLevel P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v α j hj

/-- **The minimal configuration `U_j(M^j U)` of the averages** of a configuration `U` of the
torus `𝕋_m` of the chain, at the level `j` (`torusAverageMinimiser`). -/
abbrev chainAverageMinimiser (n m j : ℕ) (hj : j ≤ (P.chainScales n m).k)
    (U : GField G (P.chainScales n m).size) : GField G (P.chainScales n m).size :=
  torusAverageMinimiser P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj U

/-- **The moved minimiser `U_j(A)` of the step `j → j + 1`** on the torus `𝕋_m` of the chain, at a
configuration `U` (its data `M^{j+1} U`), the coupling `g` and the fluctuation `A`: the minimal
configuration of the torus sequence of the order `j` for the field `e^{iB'(gA)} V^{(j)}`
(`torusMovedField`).  At `j = n` and `U = U_{n+1}(e^{iB})` it is `stepMovedMinimiser`. -/
abbrev chainMovedMinimiser (n m j : ℕ) (hj : j + 1 ≤ (P.chainScales n m).k) (g : ℝ)
    (U : GField G (P.chainScales n m).size)
    (A : TorusFluct G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain
      P.R j hj) : GField G (P.chainScales n m).size :=
  torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.le_of_succ_le hj)
    (torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A)

/-- **The field of a fluctuation is a small move of regular data** (Core,
`thm:fluctuation-coordinates`(i), `def:regular-data`): for every setting there is a number
`C_f > 0` such that for every `c₀ > 0` there is a threshold `c > 0` for which, on every torus of
the chain, at every level `j + 1 ≤ n + 1`, for every regular
configuration `U` of the level `j + 1` with the constant `c` and every fluctuation with
`g ‖A(b)‖ ≤ t ≤ c`, the field `e^{iB'}M^j U` of the fluctuation (`torusMovedField`) is `M^j U`
moved by `B` with `‖B‖_∞ ≤ C_f t` and `‖B‖_∞ ≤ c₀`, and the data `M^j U` are regular with `c₀`.

`exists_torusMovedField_eq_move` gives the move; `U` is regular for the order `j`
(`regularFields_torus_succ_subset`), so that its averages are regular data
(`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`). -/
theorem exists_torusMovedField_eq_move_of_mem_chainRegularLevel (P : ZeroCouplingSetting G L) :
    ∃ Cf > (0 : ℝ), ∀ c₀ > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
      ∃ (B : Form1 N ((P.chainScales n m).cellNum j)) (hB : ∀ μ x, B μ x ∈ G.lie),
        ‖B‖ ≤ Cf * t ∧ ‖B‖ ≤ c₀ ∧
        IsRegularData P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R j (Nat.le_of_succ_le hj)) Finset.univ
          (Data.ofLayer j (fieldAverage (P.chainScales n m) P.isLogRadius j
            (Nat.le_of_succ_le hj) U)) c₀ ∧
        torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A =
          (fieldAverage (P.chainScales n m) P.isLogRadius j (Nat.le_of_succ_le hj) U).move B
            hB := by
  obtain ⟨β, hβ, Cf, hCf, cf, hcf, hmf⟩ :=
    exists_torusMovedField_eq_move G.lieInput_of_compactSpace P.isLogRadius L
  refine ⟨Cf, hCf, fun c₀ hc₀ ↦ ?_⟩
  set c₂ := regAvgSmallConst G P.r L
  have hc₂ : 0 < c₂ := regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  set c := min (min β cf) (min (min c₂ (c₀ / 2)) (c₀ / Cf))
  have hcβ : c ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have hccf : c ≤ cf := (min_le_left _ _).trans (min_le_right _ _)
  have hcc₂ : c ≤ c₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcc₀ : c ≤ c₀ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcCf : c ≤ c₀ / Cf := (min_le_right _ _).trans (min_le_right _ _)
  have hc : 0 < c := lt_min (lt_min hβ hcf) (lt_min (lt_min hc₂ (by positivity)) (by positivity))
  refine ⟨c, hc, fun n m j hj g t hg ht htc U hU A hA ↦ ?_⟩
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R j (Nat.le_of_succ_le hj))
  -- the field of the fluctuation is `M^j U` moved by `O(t)`
  obtain ⟨B, hB, hBn, hmove⟩ := hmf hfit.L_eq (MinimiserConstants.Fits.two_mul_L_le (K := P.K) hfit)
    hc.le hcβ hj U hU hg ht (htc.trans hccf) A hA
  -- the data `M^j U` are regular with the constant `2c`
  have hL1 : (1 : ℝ) ≤ (P.chainScales n m).L ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (P.chainScales n m).L_pos)
  have hUj : SupportField.restrict Finset.univ U ∈
      regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
        (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace c :=
    regularFields_mono (div_le_self hc.le hL1) (regularFields_torus_succ_subset hj hc.le hU.2)
  have hdata := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius)
    (Nat.le_of_succ_le hj) hc.le (by rw [hfit.L_eq]; exact hcc₂) hUj
  refine ⟨B, hB, hBn, ?_, hdata.mono (by linarith), hmove⟩
  calc ‖B‖ ≤ Cf * t := hBn
    _ ≤ Cf * (c₀ / Cf) := mul_le_mul_of_nonneg_left (htc.trans hcCf) hCf.le
    _ = c₀ := by field_simp

/-- **The moved minimiser has the field of the fluctuation as its averages** (Core,
`thm:background-field`(iii), `def:minimal`), in `blockRegime`, for a connected group: there is a
number `c > 0` such that on every torus of the chain, at every level `j + 1 ≤ n + 1`, for every
regular configuration `U` of the level `j + 1` with the constant `c`, the moved minimiser `U_j(A)`
of every fluctuation with `g ‖A(b)‖ ≤ t ≤ c` satisfies `M^j U_j(A) = e^{iB'(gA)} V^{(j)}`
(`torusMovedField`).

`U_j(A) = U_j(W')` is the minimal configuration of the data `W' = e^{iB}M^j U`, a small move of
regular data (`exists_torusMovedField_eq_move_of_mem_chainRegularLevel`); these are regular with
`a^v_1` (`MinimiserConstants.exists_torusBackground_move_eq_gauge`, `thm:background-field`(iii)), so
that `M^j U_j(W') = W'` (`fieldAverage_torusBackground`). -/
theorem eventually_fieldAverage_chainMovedMinimiser_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        fieldAverage (P.chainScales n m) P.isLogRadius j (Nat.le_of_succ_le hj)
            (P.chainMovedMinimiser n m j hj g U A) =
          torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A := by
  obtain ⟨Mc, _B₆, -, hreg⟩ :=
    MinimiserConstants.exists_torusBackground_move_eq_gauge G.lieInput_of_compactSpace L
  filter_upwards [eventually_le_pow_e_blockRegime G L Mc] with P hMc
  obtain ⟨c₀, hc₀, hreg⟩ := hreg P.isLogRadius P.isMinimalOrbit
  obtain ⟨_Cf, -, hmv⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨c, hc, hmv⟩ := hmv c₀ hc₀
  refine ⟨c, hc, fun n m j hj g t hg ht htc U hU A hA ↦ ?_⟩
  obtain ⟨B, hB, -, hBc, hdata, hmove⟩ := hmv n m j hj g t hg ht htc U hU A hA
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R j (Nat.le_of_succ_le hj))
  have hW := (hreg (Nat.le_of_succ_le hj) hfit (by rw [hfit.L_eq]; exact hMc) P.twentySeven_le_R
    le_rfl hdata B hB hBc).1
  dsimp only [chainMovedMinimiser]
  rw [hmove]
  exact fieldAverage_torusBackground (MinimiserConstants.Fits.two_mul_L_le (K := P.K) hfit)
    _ (P.isMinimalOrbit.minimalOrbit_univ hfit) P.K.a₁v_pos.le hW

/-- Restrict the block estimate for Core `thm:minimiser` to `regime`. -/
theorem eventually_fieldAverage_chainMovedMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        fieldAverage (P.chainScales n m) P.isLogRadius j (Nat.le_of_succ_le hj)
            (P.chainMovedMinimiser n m j hj g U A) =
          torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A :=
  eventually_fieldAverage_chainMovedMinimiser_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The moved minimiser is the minimal configuration of its averages** (Core,
`thm:background-field`(iii), `def:minimal`), in `blockRegime`, for a connected group: there is a
number `c > 0` such that on every torus of the chain, at every level
`j + 1 ≤ n + 1`, for every regular configuration `U` of the level `j + 1` with the constant `c`,
the moved minimiser `U_j(A)` of every fluctuation with `g ‖A(b)‖ ≤ t ≤ c` satisfies
`U_j(M^j U_j(A)) = U_j(A)`: its averages are the field `W'` of which it is the minimal
configuration (`eventually_fieldAverage_chainMovedMinimiser_blockRegime`). -/
theorem eventually_chainMovedMinimiser_critical_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj)
          (P.chainMovedMinimiser n m j hj g U A) = P.chainMovedMinimiser n m j hj g U A := by
  filter_upwards [eventually_fieldAverage_chainMovedMinimiser_blockRegime] with P ⟨c, hc, h⟩
  refine ⟨c, hc, fun n m j hj g t hg ht htc U hU A hA ↦ ?_⟩
  dsimp only [chainAverageMinimiser, torusAverageMinimiser]
  rw [h n m j hj g t hg ht htc U hU A hA]

/-- Restrict the block estimate for Core `thm:minimiser` to `regime`. -/
theorem eventually_chainMovedMinimiser_critical [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj)
          (P.chainMovedMinimiser n m j hj g U A) = P.chainMovedMinimiser n m j hj g U A :=
  eventually_chainMovedMinimiser_critical_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The moved minimiser is a gauge transform of `e^{ia₀𝓗} U_j(M^j U)`** (Core,
`thm:fluctuation-coordinates`(i), `thm:background-field`(ii)–(iii), `eq:moved-minimiser`,
`eq:background-bounds`), in `blockRegime`, for a connected group: there are numbers `C > 0` and
`c > 0` such that on every torus of the chain, at every level
`j + 1 ≤ n + 1`, for every regular configuration `U` of the level `j + 1` with the constant `c`, the
moved minimiser `U_j(A)` of every fluctuation with `g ‖A(b)‖ ≤ t ≤ c` is `(e^{ia₀𝓗}U₀)^w`,
`U₀ = U_j(M^j U)`, for a gauge transformation `w` and a form `𝓗` with values in `𝔤` of the size
`C t` at `U₀` in the units of the spacing `a_j` (`MoveBound`: `a_j|𝓗| ≤ Ct`,
`a_j²|∇_{U₀}𝓗| ≤ Ct` and `a_j³|D^*D𝓗| ≤ Ct`).

`U_j(A) = U_j(e^{iB'} M^j U)` with `‖B'‖_∞ ≤ C_fc t` (`exists_torusMovedField_eq_move`,
`thm:fluctuation-coordinates`(i)); the data `M^j U` are regular with the constant `2c`, `U` being
regular for the order `j` (`regularFields_torus_succ_subset`,
`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`); and the minimal configuration of the moved
data is `(e^{ia₀𝓗}U_j(M^j U))^w` with `𝓗` of the size `B₆‖B'‖_∞`
(`MinimiserConstants.exists_torusBackground_move_eq_gauge`,
`thm:background-field`(ii)–(iii)). -/
theorem eventually_chainMovedMinimiser_eq_gauge_move_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
      ∃ (H : Form1 N (P.chainScales n m).size) (hH : ∀ μ x, H μ x ∈ G.lie),
        MoveBound ((P.chainScales n m).spacing 0 : ℂ)
          (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U).toConfig H
          ((P.chainScales n m).spacing j) (C * t) ∧
        ∃ w : Site (P.chainScales n m).size → G.carrier,
          P.chainMovedMinimiser n m j hj g U A =
            (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U).spacingMove hH w := by
  obtain ⟨Mc, B₆, hB₆, hbg⟩ :=
    MinimiserConstants.exists_torusBackground_move_eq_gauge G.lieInput_of_compactSpace L
  filter_upwards [eventually_le_pow_e_blockRegime G L Mc] with P hMc
  obtain ⟨c₀, hc₀, hbg⟩ := hbg P.isLogRadius P.isMinimalOrbit
  obtain ⟨Cf, hCf, hmv⟩ := P.exists_torusMovedField_eq_move_of_mem_chainRegularLevel
  obtain ⟨c, hc, hmv⟩ := hmv c₀ hc₀
  refine ⟨B₆ * Cf, by positivity, c, hc, fun n m j hj g t hg ht htc U hU A hA ↦ ?_⟩
  obtain ⟨B, hB, hBn, hBc, hdata, hmove⟩ := hmv n m j hj g t hg ht htc U hU A hA
  have hfit := P.fitsBlock_chainScales (DomainSeq.torus (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R j (Nat.le_of_succ_le hj))
  obtain ⟨-, H, hH, hHb, w, hw⟩ := hbg (Nat.le_of_succ_le hj) hfit (by rw [hfit.L_eq]; exact hMc)
    P.twentySeven_le_R le_rfl hdata B hB hBc
  refine ⟨H, hH, hHb.mono ?_, w, ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hBn hB₆.le
  · dsimp only [chainMovedMinimiser, chainAverageMinimiser, torusAverageMinimiser]
    rw [hmove]
    exact hw

/-- Restrict the block estimate for Core `thm:fluctuation-coordinates` to `regime`. -/
theorem eventually_chainMovedMinimiser_eq_gauge_move [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c →
      ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
      ∃ (H : Form1 N (P.chainScales n m).size) (hH : ∀ μ x, H μ x ∈ G.lie),
        MoveBound ((P.chainScales n m).spacing 0 : ℂ)
          (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U).toConfig H
          ((P.chainScales n m).spacing j) (C * t) ∧
        ∃ w : Site (P.chainScales n m).size → G.carrier,
          P.chainMovedMinimiser n m j hj g U A =
            (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U).spacingMove hH w :=
  eventually_chainMovedMinimiser_eq_gauge_move_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The moved minimiser stays near the minimal configuration of the averages** (Core,
`thm:background-field`(iii), `lem:support-moved-minimiser`, `thm:fluctuation-coordinates`(i);
`prop:space-stability`(ii) with `ρ = O(t)`), in `blockRegime`, for a connected group: there are
numbers `C > 0` and `c > 0` such that on every torus of the chain, at
every level `j + 1 ≤ n + 1`, for every regular configuration `U` of the level `j + 1` with the
constant `c` whose minimal configuration `U_j(M^j U)` of the order `j` lies in `𝔘(α)`,
`0 ≤ α ≤ c`, the moved minimiser `U_j(A)` of every fluctuation with `g ‖A(b)‖ ≤ t`, `0 ≤ t ≤ c`,
is a regular configuration of the level `j` with the constant `α + C t`.

The numbers do not depend on the depth.  The moved minimiser is the minimal configuration of its
averages (`eventually_chainMovedMinimiser_critical_blockRegime`). It is a gauge transform of
`e^{ia₀𝓗} U_j(M^j U)` with `𝓗` of size `C₁ t` in the units of `a_j`
(`eventually_chainMovedMinimiser_eq_gauge_move_blockRegime`). Such moves preserve
regularity with `α + (10 + 512N) C₁ t` (`restrict_move_mem_regularFields_torus`).
The set `𝔘(α)` is gauge invariant (`gauge_mem_regularFields`). Connectedness puts `G` in its
complexification
(`GaugeGroup.carrier_le_complexified`), as upstream's expansion of the current asks. -/
theorem eventually_chainMovedMinimiser_mem_chainRegularLevel_blockRegime
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t α : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c → 0 ≤ α →
      α ≤ c → ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      SupportField.restrict Finset.univ (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U) ∈
        regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace α →
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m (α + C * t) j (Nat.le_of_succ_le hj) := by
  filter_upwards [eventually_chainMovedMinimiser_critical_blockRegime,
    eventually_chainMovedMinimiser_eq_gauge_move_blockRegime]
    with P ⟨c₁, hc₁, hcrit⟩ ⟨C₁, hC₁, c₂, hc₂, hmove⟩
  set κ : ℝ := 1 / (512 * Real.sqrt N)
  have hκ : 0 < κ := by
    have : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    positivity
  refine ⟨(10 + 512 * N) * C₁, by positivity, min (min c₁ c₂) (min κ (κ / C₁)),
    lt_min (lt_min hc₁ hc₂) (lt_min hκ (div_pos hκ hC₁)),
    fun n m j hj g t α hg ht htc hα hαc U hU hbase A hA ↦ ?_⟩
  have hc₁' : min (min c₁ c₂) (min κ (κ / C₁)) ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₂' : min (min c₁ c₂) (min κ (κ / C₁)) ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hcκ : min (min c₁ c₂) (min κ (κ / C₁)) ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hcκ' : min (min c₁ c₂) (min κ (κ / C₁)) ≤ κ / C₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hcrit n m j hj g t hg ht (htc.trans hc₁') U (torusRegularLevel_mono hc₁' _ hU) A hA,
    ?_⟩
  obtain ⟨H, hH, hHb, w, hw⟩ :=
    hmove n m j hj g t hg ht (htc.trans hc₂') U (torusRegularLevel_mono hc₂' _ hU) A hA
  rw [hw, GField.spacingMove, SupportField.restrict_gauge, mul_assoc]
  refine gauge_mem_regularFields ?_ w
  refine restrict_move_mem_regularFields_torus G.carrier_le_complexified _ hbase hH hHb hα
    (hαc.trans hcκ) ?_
  calc C₁ * t ≤ C₁ * (κ / C₁) := mul_le_mul_of_nonneg_left (htc.trans hcκ') hC₁.le
    _ = κ := by field_simp

/-- Restrict the block estimate for Core `lem:restriction` to `regime`. -/
theorem eventually_chainMovedMinimiser_mem_chainRegularLevel [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t α : ℝ), 0 ≤ g → 0 ≤ t → t ≤ c → 0 ≤ α →
      α ≤ c → ∀ U ∈ P.chainRegularLevel n m c (j + 1) hj,
      SupportField.restrict Finset.univ (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U) ∈
        regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
          (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace α →
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m (α + C * t) j (Nat.le_of_succ_le hj) :=
  eventually_chainMovedMinimiser_mem_chainRegularLevel_blockRegime.filter_mono
    (regime_le_blockRegime G L)

/-- **The moves of the fluctuations keep the configurations regular** (Core,
`thm:background-field`, `lem:support-moved-minimiser`, `lem:critical-membership`,
`lem:restriction`, `prop:space-stability`(ii), `def:pair-space`(iv); the Lean form at the critical
configurations of the tori of the chain): in `blockRegime` there is a number `α₀ > 0` such that for
every regular constant `0 < α ≤ α₀` there is a threshold `ε > 0` for which, on every torus of the
chain, at every level `j + 1 ≤ n + 1`, the moved minimiser `U_j(A)`
of a regular configuration `U` of the level `j + 1` is a regular configuration of the level `j`,
for every fluctuation with `g ‖A(b)‖ ≤ t ≤ ε`.

The route is an `L⁻²` margin at the critical configurations and the Lipschitz dependence of the
minimiser on its data:
* *the margin*: the minimal configuration `U_j(M^j U)` of the averages of `U` is a gauge transform
  of `U` (`eventually_torusBackground_fieldAverage_mem_orbit_blockRegime`, `prop:comparison`(i)).
  The averages are regular data (`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`).
  Thus the minimiser lies in `𝔘(α/L²)` at level `j` (`mem_regularFields_torus_of_mem_orbit`,
  `lem:restriction`). At level `0` it is `U` itself.
* *the move*: `U_j(A)` is a regular configuration of the level `j` with the constant
  `α/L² + C t` (`eventually_chainMovedMinimiser_mem_chainRegularLevel_blockRegime`).
  This is at most `α` for `t ≤ α/(2C)`, since `L ≥ 2`.
No restoring step is needed (`lem:critical-regular` would not give one: its bound `B_lc ε₁`
at data regular with `ε₁ ≈ 2 L⁻² α` is below `α` only if `B_lc ≤ L²/2`). -/
theorem eventually_mapsTo_chainRegularLevel_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → t ≤ ε →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m α j (Nat.le_of_succ_le hj) := by
  filter_upwards [eventually_torusBackground_fieldAverage_mem_orbit_blockRegime,
    eventually_chainMovedMinimiser_mem_chainRegularLevel_blockRegime]
    with P ⟨εo, hεo, horbit⟩ ⟨C, hC, c, hc, hmove⟩
  set c₁ := regAvgSmallConst G P.r L
  have hc₁ : 0 < c₁ := regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (3 : ℝ) ≤ L := by exact_mod_cast P.three_le_L
    nlinarith
  refine ⟨min c (min c₁ (εo / 2)), lt_min hc (lt_min hc₁ (half_pos hεo)),
    fun α hα hαα₀ ↦ ⟨min c (α / (2 * C)), lt_min hc (div_pos hα (by positivity)),
      fun n m j hj g t hg ht U hU A hA ↦ ?_⟩⟩
  have hαc : α ≤ c := hαα₀.trans (min_le_left _ _)
  have hαc₁ : α ≤ c₁ := hαα₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαo : 2 * α ≤ εo := by
    have := hαα₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hαL : α / (L : ℝ) ^ 2 ≤ α / 4 := div_le_div_of_nonneg_left hα.le (by norm_num) hL2
  -- the margin: `U_j(M^j U)` lies in `𝔘(α/L²)` of the level `j`
  have hbase : SupportField.restrict Finset.univ
      (P.chainAverageMinimiser n m j (Nat.le_of_succ_le hj) U) ∈
      regularFields (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j
        (Nat.le_of_succ_le hj)) Finset.univ G.lieInput_of_compactSpace (α / (L : ℝ) ^ 2) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp only [torusBackground_zero_fieldAverage]
      exact regularFields_torus_succ_subset hj hα.le hU.2
    · have hdata := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hj
        hα.le hαc₁ hU.2
      have ho := horbit n m (j + 1) hj j (Nat.le_succ j) hj1 _ (hdata.mono hαo)
      simp only [hU.1] at ho
      exact mem_regularFields_torus_of_mem_orbit hj hα.le hU.2 ho
  -- the move
  have h := hmove n m j hj g (max t 0) (α / (L : ℝ) ^ 2) hg (le_max_right _ _)
    (max_le (ht.trans (min_le_left _ _)) hc.le) (by positivity)
    (hαL.trans (by linarith)) U (torusRegularLevel_mono hαc _ hU) hbase A
    (fluctDomain_mono (le_max_left _ _) hA)
  refine torusRegularLevel_mono ?_ _ h
  have htα : C * max t 0 ≤ α / 2 := by
    have : max t 0 ≤ α / (2 * C) :=
      max_le (ht.trans (min_le_right _ _)) (div_pos hα (by positivity)).le
    calc C * max t 0 ≤ C * (α / (2 * C)) := mul_le_mul_of_nonneg_left this hC.le
      _ = α / 2 := by field_simp
  linarith

/-- Restrict the block estimate for Core `lem:restriction` to `regime`. -/
theorem eventually_mapsTo_chainRegularLevel [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k) (g t : ℝ), 0 ≤ g → t ≤ ε →
      ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
      ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g t,
        P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m α j (Nat.le_of_succ_le hj) :=
  eventually_mapsTo_chainRegularLevel_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **`U_{j+1}(e^{iB})` is the minimal configuration of the torus at the field `e^{iB}`**: the
moved minimiser of the level `j + 1` (`levelMinimiserField`) is `U_{j+1}(W)` (`torusBackground`)
at `W = e^{iB}` (`GField.expChart`), the data `e^{iB}` of the layer `j + 1` being those of the
field (`Data.expLayer_eq_ofLayer`). -/
theorem levelMinimiserField_eq_torusBackground (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelMinimiserField n m j hj B =
      torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
        (GField.expChart B) := by
  rw [levelMinimiserField, Data.expLayer_eq_ofLayer]
  exact (torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ j.succ_ne_zero _).symm

/-- **The minimal configuration of the data `e^{iB}` is a regular configuration of its level,
for `B` near `0`** (Core, `thm:minimiser`(i), `def:minimal`, `def:regular-fields`,
`lem:critical-membership`): on a torus of the chain, at every level
`j + 1 ≤ n + 1`, for every regular constant `α > 0` and `B` near `0`, `U_{j+1}(e^{iB})` has the
data `e^{iB}`, `M^{j+1} U_{j+1}(e^{iB}) = e^{iB}` (`eventually_fieldAverage_levelMinimiserField`),
so that it is the minimal configuration of its data, and it lies in `𝔘(α)` of the level `j + 1`
(`eventually_mem_regularFields_levelMinimiserField`). -/
theorem eventually_mem_chainRegularLevel_expChart {n j : ℕ} (m : ℕ)
    (hj : j ≤ n) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
        LieSpace G.lieInput_of_compactSpace in 𝓝 0,
      torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
          (GField.expChart B) ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj) ∧
        fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj)
          (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) (Nat.succ_le_succ hj)
            (GField.expChart B)) = GField.expChart B := by
  filter_upwards [P.eventually_fieldAverage_levelMinimiserField hj,
    P.eventually_mem_regularFields_levelMinimiserField m hj hα] with B hW hreg
  rw [← P.levelMinimiserField_eq_torusBackground n m j hj]
  have hW' : fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj)
      (P.levelMinimiserField n m j hj B) = GField.expChart B :=
    funext fun μ ↦ funext fun x ↦ hW μ x
  refine ⟨⟨?_, hreg⟩, hW'⟩
  dsimp only [torusAverageMinimiser]
  rw [hW', ← P.levelMinimiserField_eq_torusBackground n m j hj]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
