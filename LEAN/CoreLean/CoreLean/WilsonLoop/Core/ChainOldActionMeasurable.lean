module

public import CoreLean.WilsonLoop.Core.ChainRegularLevel
public import CoreLean.WilsonLoop.Core.TorusOldActionMeasurable
public import CoreLean.WilsonLoop.Core.UnitRealFormContinuity

/-!
# The data of the regular configurations of the chain form a chain for the measurability

The fluctuation integrals of the steps on a torus `𝕋_m` of the chain (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii)) read the old action at the
moved minimisers of the regular configurations of the levels (`chainRegularLevel`).  The old
action is Borel along chains of data (`IsOldActionMeasurableChain`,
`Core/TorusOldActionMeasurable.lean`); this file shows that the averages of the regular
configurations form one, in the regime, for small regular constants and thresholds.

## Main definitions

* `ZeroCouplingSetting.chainRegularData`: the averages `M^i U` of the regular configurations `U`
  of the level `i`.

## Main statements

* `ZeroCouplingSetting.exists_chainAverageMinimiser_mem_chainRegularLevel` (Core
  `prop:comparison`(i), `thm:minimiser`(ii), `lem:restriction`): the minimal configurations of the
  averages of a regular configuration at the lower levels are regular, with the same averages.
* `ZeroCouplingSetting.eventually_isOldActionMeasurableChain_chainRegularData`: in the regime, the
  data of the regular configurations form a chain for the measurability of the old action.

## Implementation notes

* **The lower levels.**  The old action of the level `j` reads the step functionals of all the
  levels `i ≤ j` at the averages `M^i U`.  For a regular configuration `U` of the level `p`, the
  minimal configuration `U_i(M^i U)` is a gauge transform of `U` (`prop:comparison`(i), the orbit of
  `thm:minimiser`(ii)), so it is regular at the level `i` (`lem:restriction`) and has the averages
  `M^i U`: these are data of the chain.
* **The form `Γ`.**  It is Borel jointly in the datum and the fluctuation, being continuous at the
  regular configurations (`exists_continuousOn_unitRealForm_torus`, `thm:unit-lattice`(iii),
  `Core/UnitRealFormContinuity.lean`).

## References

* Core `thm:small-field-step`(iii), `thm:unit-lattice`(iii), `prop:comparison`(i),
  `thm:minimiser`(ii), `lem:restriction`, `def:pair-space`, `def:regular-terms`.
-/

@[expose] public section

open Filter Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ZeroCouplingSetting

variable {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The data of the regular configurations of the level `i`** of the torus `𝕋_m` of the chain:
the averages `M^i U` of the regular configurations `U` of the level (`chainRegularLevel`). -/
def chainRegularData (n m : ℕ) (α : ℝ) (i : ℕ) :
    Set (GField G ((P.chainScales n m).cellNum i)) :=
  {W | ∃ (hi : i ≤ (P.chainScales n m).k), ∃ U ∈ P.chainRegularLevel n m α i hi,
    fieldAverage (P.chainScales n m) P.isLogRadius i hi U = W}

/-- The averages of a regular configuration are data of the regular configurations. -/
theorem fieldAverage_mem_chainRegularData {n m : ℕ} {α : ℝ} {i : ℕ}
    {hi : i ≤ (P.chainScales n m).k} {U : GField G (P.chainScales n m).size}
    (hU : U ∈ P.chainRegularLevel n m α i hi) :
    fieldAverage (P.chainScales n m) P.isLogRadius i hi U ∈ P.chainRegularData n m α i :=
  ⟨hi, U, hU, rfl⟩

/-- **The minimal configurations of the averages of a regular configuration at the lower levels
are regular, with the same averages** (Core, `prop:comparison`(i), `thm:minimiser`(ii),
`lem:restriction`): there is `α₀ > 0` such that on every torus of the chain, for every regular
configuration `U` of a level `p` with a constant `0 ≤ α ≤ α₀` and every
level `1 ≤ i ≤ p`, `U_i(M^i U)` is a regular configuration of the level `i` with the constant `α`,
and `M^i U_i(M^i U) = M^i U`.

`U` is regular for the order `i` (`regularFields_torus_subset_of_le`), so its averages are regular
data with `2α` (`DomainSeq.isRegularData_torus_ofLayer_fieldAverage`) and `U_i(M^i U)` has them as
averages (`fieldAverage_torusBackground`); and it is a gauge transform of `U = U_p(M^p U)` by `𝒢_𝐁`
(`restrict_torusBackground_fieldAverage_mem_orbit`), so it lies in `𝔘(α)` of the order `i`
(`mem_regularFields_of_mem_orbit_detGauges`).  The number `α₀` is `min(a^v_1/(4B₃), c₂/(2B₃))`. -/
theorem exists_chainAverageMinimiser_mem_chainRegularLevel :
    ∃ α₀ > (0 : ℝ), ∀ α, 0 ≤ α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ p (hp : p ≤ (P.chainScales n m).k) i (hip : i ≤ p), 1 ≤ i →
      ∀ U ∈ P.chainRegularLevel n m α p hp,
        P.chainAverageMinimiser n m i (hip.trans hp) U ∈
            P.chainRegularLevel n m α i (hip.trans hp) ∧
          fieldAverage (P.chainScales n m) P.isLogRadius i (hip.trans hp)
              (P.chainAverageMinimiser n m i (hip.trans hp) U) =
            fieldAverage (P.chainScales n m) P.isLogRadius i (hip.trans hp) U := by
  have hB₃ := P.K.one_le_B₃
  have ha₁ := P.K.a₁v_pos
  set c₂ := regAvgSmallConst G P.r L
  have hc₂ : 0 < c₂ := regAvgSmallConst_pos G P.isLogRadius.pos (by have := P.three_le_L; omega)
  refine ⟨min (P.K.a₁v / (4 * P.K.B₃)) (c₂ / (2 * P.K.B₃)),
    lt_min (div_pos ha₁ (by positivity)) (div_pos hc₂ (by positivity)),
    fun α hα hαα₀ n m p hp i hip hi1 U hU ↦ ?_⟩
  have h₁ : 4 * P.K.B₃ * α ≤ P.K.a₁v := by
    have := hαα₀.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * α ≤ c₂ := by
    have := hαα₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hα₁ : 2 * α ≤ P.K.a₁v := by nlinarith
  have hαc : α ≤ c₂ := by nlinarith
  have hK (q : ℕ) (hq : q ≤ (P.chainScales n m).k) :=
    P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R q hq))
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have hi : i ≤ (P.chainScales n m).k := hip.trans hp
  have hUi := regularFields_torus_subset_of_le hip hp hα hU.2
  have hdi := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hi hα hαc
    hUi
  have hdp := DomainSeq.isRegularData_torus_ofLayer_fieldAverage (hr := P.isLogRadius) hp hα hαc
    hU.2
  have hfix := fieldAverage_torusBackground hRM.two_mul_L_le hi (hK i hi) ha₁.le
    (hdi.mono hα₁)
  refine ⟨⟨?_, ?_⟩, hfix⟩
  · dsimp only [chainAverageMinimiser, torusAverageMinimiser]
    rw [hfix]
  · have ho := restrict_torusBackground_fieldAverage_mem_orbit hRM.two_mul_L_le hp hip hi1
      (hK p hp) (hK i hi) (zero_le_one.trans hB₃) (by positivity) hα₁ (by nlinarith)
      (by change _ ≤ c₂; nlinarith) hdp
    simp only [hU.1] at ho
    exact mem_regularFields_of_mem_orbit_detGauges hUi ho

/-- **The regular configurations have their averages of the lower levels in the data of the
regular configurations** (`exists_chainAverageMinimiser_mem_chainRegularLevel`): for the regular
constants of that statement, a regular configuration of a level `p` lies in
`torusAveragesIn (chainRegularData α) p`. -/
theorem exists_mem_torusAveragesIn_chainRegularData :
    ∃ α₀ > (0 : ℝ), ∀ α, 0 ≤ α → α ≤ α₀ → ∀ n m : ℕ,
      ∀ p (hp : p ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m α p hp,
        U ∈ torusAveragesIn P.isLogRadius (P.chainScales n m) (P.chainRegularData n m α) p := by
  obtain ⟨α₀, hα₀, h⟩ := P.exists_chainAverageMinimiser_mem_chainRegularLevel
  refine ⟨α₀, hα₀, fun α hα hαα₀ n m p hp U hU i hi hip ↦ ?_⟩
  obtain ⟨hmem, hav⟩ := h α hα hαα₀ n m p hp (i + 1) hip (Nat.le_add_left 1 i) U hU
  exact ⟨hi, _, hmem, hav⟩

/-- **The data of the regular configurations form a chain for the measurability of the old
action** (Core `thm:small-field-step`(iii), `def:regular-terms`, `def:pair-space`). For a connected
group, in `blockRegime` there is `α₀ > 0` such that for every regular constant `0 < α ≤ α₀` there
is a threshold `0 < ε ≤ a₈` (`fluctCoordRadius`) for which, for all couplings `g_j ≥ 0` and
thresholds `t_j ≤ ε`, on every torus of the chain, the sets
`chainRegularData α` form a chain up to the last level (`IsOldActionMeasurableChain`):

* the minimisers are Borel (`measurable_torusBackground`, under `thm:minimiser`);
* the reference field is a setting of the coordinates and the average real
  (`exists_isCoordinateSetting_torusReference`, `exists_isRealUnitAverage_and_centralFactor_le`);
* `Γ` is Borel (`exists_continuousOn_unitRealForm_torus`);
* the background `U_{j+1}(M^{j+1} U) = U` and the moved minimisers, regular configurations of the
  levels `j + 1` and `j` (`eventually_mapsTo_chainRegularLevel_blockRegime`), have their averages
  in the chain (`exists_mem_torusAveragesIn_chainRegularData`). -/
theorem eventually_isOldActionMeasurableChain_chainRegularData_blockRegime
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ε ≤ fluctCoordRadius P.r L ∧ ∀ (g t : ℕ → ℝ), (∀ j, 0 ≤ g j) →
      (∀ j, t j ≤ ε) → ∀ n m : ℕ,
        IsOldActionMeasurableChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
          P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (P.chainScales n m).k le_rfl g t
          (P.chainRegularData n m α) := by
  set hG := G.lieInput_of_compactSpace
  obtain ⟨Mc, hΓ⟩ := exists_continuousOn_unitRealForm_torus hG L
  filter_upwards [eventually_le_pow_e_blockRegime G L Mc,
    eventually_mapsTo_chainRegularLevel_blockRegime]
    with P hMc ⟨α₁, hα₁, hmaps⟩
  obtain ⟨a, ha, hΓ⟩ := hΓ P.isLogRadius
  obtain ⟨β₁, hβ₁, hreal⟩ := exists_isRealUnitAverage_and_centralFactor_le hG P.isLogRadius L
  obtain ⟨β₂, hβ₂, hset⟩ := exists_isCoordinateSetting_torusReference hG P.isLogRadius L
  obtain ⟨α₃, hα₃, hav⟩ := P.exists_mem_torusAveragesIn_chainRegularData
  have hM : (0 : ℝ) < ((L ^ P.e : ℕ) : ℝ) := by exact_mod_cast pow_pos P.odd_L.pos _
  refine ⟨min (min α₁ α₃) (min (min β₁ β₂) (a / ((L ^ P.e : ℕ) : ℝ))),
    lt_min (lt_min hα₁ hα₃) (lt_min (lt_min hβ₁ hβ₂) (div_pos ha hM)),
    fun α hα hαα₀ ↦ ?_⟩
  have hαα₁ : α ≤ α₁ := hαα₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hαα₃ : α ≤ α₃ := hαα₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hαβ₁ : α ≤ β₁ :=
    hαα₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hαβ₂ : α ≤ β₂ :=
    hαα₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hMα : ((L ^ P.e : ℕ) : ℝ) * α ≤ a :=
    (le_div_iff₀' hM).1 (hαα₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ε, hε, hmaps⟩ := hmaps α hα hαα₁
  refine ⟨min ε (fluctCoordRadius P.r L),
    lt_min hε (fluctCoordRadius_pos P.isLogRadius.pos P.odd_L.pos), min_le_right _ _,
    fun g t hg ht n m ↦ ?_⟩
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have hL : (P.chainScales n m).L = L := rfl
  -- a datum of the chain is the average of a regular configuration, its own background
  have hdata {j : ℕ} (hj : j + 1 ≤ (P.chainScales n m).k)
      {W : GField G ((P.chainScales n m).cellNum (j + 1))}
      (hW : W ∈ P.chainRegularData n m α (j + 1)) :
      ∃ U ∈ P.chainRegularLevel n m α (j + 1) hj,
        fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U = W := by
    obtain ⟨_, U, hU, rfl⟩ := hW
    exact ⟨U, hU, rfl⟩
  have hmeasU {j : ℕ} (hj : j ≤ (P.chainScales n m).k) :=
    measurable_torusBackground P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain
      P.R P.K.a₀v P.K.a₁v hj hRM.two_mul_L_le
      (P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales _)) P.K.a₁v_pos.le
      P.K.a₀v_pos.le P.K.a₀v_le_regAvgSmallConst
  refine
    { measurable_torusBackground := fun hj ↦ hmeasU _
      isCoordinateSetting := fun {j} hj W hW ↦ ?_
      isRealUnitAverage := fun {j} hj W hW ↦ ?_
      measurable_torusGaussForm := fun {j} hj ↦ ?_
      mem_torusAveragesIn_background := fun {j} hj W hW ↦ ?_
      mem_torusAveragesIn_moved := fun {j} hj W hW A hA ↦ ?_ }
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    exact hset hL hRM.two_mul_L_le hα.le hαβ₂ hj U hU
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    have e : torusBackground P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
        P.K.a₀v P.K.a₁v (j + 1) hj (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) =
        U := hU.1
    rw [e]
    exact (hreal hL hRM.two_mul_L_le hα.le hαβ₁ hj U hU).1
  · refine measurable_torusGaussForm_of_continuousOn (hn := hj.trans le_rfl)
      (hΓ hL (he := Scales.le_mT_torusChain) P.twentySeven_le_R (hMc.trans_eq rfl) hα.le hMα
        (hj.trans le_rfl)) (hmeasU (hj.trans le_rfl)) fun W hW ↦ ?_
    obtain ⟨U, hU, rfl⟩ := hdata hj hW
    have e : torusBackground P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
        P.K.a₀v P.K.a₁v (j + 1) hj (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) =
        U := hU.1
    rw [e]
    exact hU.2
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    have e : torusBackground P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
        P.K.a₀v P.K.a₁v (j + 1) hj (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) =
        U := hU.1
    rw [e]
    exact torusAveragesIn_anti (Nat.le_succ j) (hav α hα.le hαα₃ n m (j + 1) hj U hU)
  · obtain ⟨U, hU, rfl⟩ := hdata hj hW
    exact hav α hα.le hαα₃ n m j _ _ (hmaps n m j hj (g j) (t j) (hg j)
      ((ht j).trans (min_le_left _ _)) U hU A hA)

/-- Restrict the block estimate for Core `def:old-terms` to `regime`. -/
theorem eventually_isOldActionMeasurableChain_chainRegularData [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ε ≤ fluctCoordRadius P.r L ∧ ∀ (g t : ℕ → ℝ), (∀ j, 0 ≤ g j) →
      (∀ j, t j ≤ ε) → ∀ n m : ℕ,
        IsOldActionMeasurableChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
          P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (P.chainScales n m).k le_rfl g t
          (P.chainRegularData n m α) :=
  eventually_isOldActionMeasurableChain_chainRegularData_blockRegime.filter_mono
    (regime_le_blockRegime G L)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
