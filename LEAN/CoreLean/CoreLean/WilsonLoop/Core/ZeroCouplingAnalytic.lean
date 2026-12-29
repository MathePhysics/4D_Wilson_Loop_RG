module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.CentralFactorAnalytic
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic
public import CoreLean.WilsonLoop.Lattice.ConfigTopology

/-!
# The functionals `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels are analytic at `B = 0`

The functionals `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels `j + 1 ≤ n + 1` on the
torus `𝕋_m` of the chain for the step `n + 1` (`ZeroCouplingSetting.levelFunction`), whose last,
`F_m`, has the polarisation coefficients which define the coefficients `b_{n+1}` at zero coupling
([WL] `eq:beta-split`, `lem:zero-coupling-family`), and whose polarisations enter the proof of
Supplement `S-prop:gaussian-total`, are analytic at `B = 0`, in the regime of the settings and on
every torus of the chain.  This file proves it from three analytic inputs of
the Core, stated here at every level as named theorems about the defined objects, all three
proved:

* the moved minimiser `U_{j+1}(e^{iB})` is analytic in `B` at `0` (Core `thm:background-field`(iii),
  `eq:moved-minimiser`: `U(B) = (e^{ia₀ℋ(𝔟_B)} U_0)^{w_B}`, `ℋ(𝔟_B)` and `w_B` holomorphic in `B`):
  `DomainSeq.exists_analyticAt_stepBackground_expLayer` (`Core/BackgroundFieldAnalytic.lean`);
* the form `Γ = C^* Δ^{(j)} C` of the data of the step at a configuration is analytic in the
  configuration near the trivial one (Core `thm:unit-lattice`(iii) at the trivial background):
  `DomainSeq.exists_analyticAt_unitRealForm_stepData` (`Core/UnitFormAnalytic.lean`), at every
  regular field;
* the maps `L q_c` of the data of the step are analytic in the configuration near the trivial one
  (Core `lem:unit-average-bond`(i)): `DomainSeq.analyticAt_unitQcLie_config_stepData`
  (`Core/UnitConfigAnalytic.lean`), for every sequence of domains.

With them, the closed form of [WL] `lem:zero-coupling-family`,
`Z^{(j)}(U) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` (`gaussianNormalisation_eq`), which holds at
`U = U_{j+1}(e^{iB})` for `B` near `0` (`eventually_isRealUnitAverage_posDef_levelMinimiser`), is
a product of analytic functions of `B`: the determinants are analytic
(`AnalyticAt.linearMap_det`) and do not vanish, and the Gaussian integral of a positive definite
form is analytic in the form (`analyticAt_integral_exp_neg_div_two`); `Z^{(j)} > 0` there, so its
logarithm is analytic.

## Main statements

* `CoreLean.WilsonLoop.exists_analyticAt_unitRealForm_torusUnitData`,
  `CoreLean.WilsonLoop.exists_analyticAt_unitQcLie_torusUnitData`: Core `thm:unit-lattice`(iii)
  and `lem:unit-average-bond`(i) along the analytic families of gauge fields through a regular
  field, at every step of a torus;
  `CoreLean.WilsonLoop.analyticAt_gaussianNormalisation_of_isRealUnitAverage`: the normalisation
  is analytic along the families along which its closed form holds.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_levelMinimiser`: Core
  `thm:background-field`(iii) at the trivial base at the levels of the tori of the chain.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitRealForm_levelUnitData`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.analyticAt_unitQcLie_levelUnitData`: Core
  `thm:unit-lattice`(iii) and `lem:unit-average-bond`(i) along the analytic families of gauge
  fields through `1` at the levels of the tori of the chain.
* `CoreLean.WilsonLoop.analyticAt_levelNormalisation_levelMinimiser`:
  `B ↦ Z^{(j)}(U_{j+1}(e^{iB}))` is analytic at `0`.
* `CoreLean.WilsonLoop.analyticAt_levelFunction`: **the functionals of the levels are analytic at
  `0`**, and `contDiffAt_levelFunction`: they are of class `C²` there, as the polarisation needs;
  `analyticAt_zeroCouplingFunction`, `contDiffAt_zeroCouplingFunction`: the same for `F_m`.

## Implementation notes

* **Real analyticity.**  The Core calls the functions of `B` holomorphic, on complex `B` with
  values in `𝔤^c`.  The function `F_m` is a real function of the unit fields `B` with values in
  `𝔤`, and the statements here are real analyticity at `0`, which the complex statements imply
  (restriction to the real points).  The configurations are read through their values on the
  positive bonds, as matrices with the operator norm (`Matrix.Norms.L2Operator`), as in the
  analyticity statements of the averages (`Config.analyticAt_blockAverage_apply`).
* **The families.**  The analyticity of the form and of the maps `L q_c` in the configuration is
  stated along analytic families of gauge fields (values in `G`), through `1` at the base point,
  as the Core states holomorphy on sets of pairs (`Core/PairFamilies.lean`): this is the notion
  which composes with `analyticAt_levelMinimiser`.  Core `thm:unit-lattice`(iii) states it at
  every background `U_{n+1}` of a step, for the configurations `e^{ia₀A'}U_{n+1}`, `A'` with
  values in `𝔤^c`; only the trivial background `U_{n+1} = 1` and real gauge fields are used here
  and stated.  The statement at every regular background of a step, which later work (the
  fluctuation integral at a non-trivial background) needs, is
  `DomainSeq.exists_analyticAt_unitRealForm_stepData`.

## References

* [WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`.
* Core, `thm:background-field`, `eq:moved-minimiser`, `def:polarisation`, `def:unit-form`,
  `thm:unit-lattice`(iii), `lem:unit-average-bond`(i), `thm:landau-operators`(i),
  `lem:unit-form-trivial`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The data of the step along analytic families through regular configurations -/

section Torus

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The form `Γ = C^* Δ^{(n)} C` of the step is analytic along the analytic families through the
regular configurations** (Core, `thm:unit-lattice`(iii) at a regular background `U_{n+1}`: the form
`Δ^{(n)}` at the pair `(U, J(U))` is holomorphic in the pair, and the projection `C` at
`V^{(n)} = M^n(U)` in `U`, `lem:unit-average-bond`(i)): there is `Mc ≥ L` such that for every log
radius `r` there is `a > 0` for which, on every torus with the scale factor `L`, `27 ≤ R` and
`Mc ≤ L^e`, at every step `n → n + 1`, along every family `U(p)` of gauge fields analytic at `p₀`
through a field `U₀` regular for the domains of the level `n + 1` with a constant `α ≥ 0`,
`L^e α ≤ a`, the values `Γ_{U(p)}(x)` of the form of the data of the step at `U(p)`
(`torusUnitData`) are analytic at `p₀`.

This is `DomainSeq.exists_analyticAt_unitRealForm_stepData` on the torus sequence of the level
`n + 1`, at the currents `J(U(p))`, analytic along the family
(`Config.AnalyticFamilyAt.analyticAt_current`); the star bonds `𝖻^*(𝕋)` are `𝖻^*(𝒪) ∩ Λ^{(n)}_b`
for `Λ` the whole torus. -/
theorem exists_analyticAt_unitRealForm_torusUnitData [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ R →
      Mc ≤ S.L ^ e → ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a →
      ∀ U₀ : GField G S.size, SupportField.restrict Finset.univ U₀ ∈
        regularFields (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG α →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size} {p₀ : E},
        U p₀ = U₀ → GField.AnalyticFamilyAt U p₀ →
        ∀ x : ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).starBonds →
          LieSpace hG,
        AnalyticAt ℝ (fun p ↦ unitRealForm hG (torusUnitData hG S e he R r n hn (U p).toConfig)
          ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).starBonds x) p₀ := by
  obtain ⟨Mc, hLMc, H⟩ := DomainSeq.exists_analyticAt_unitRealForm_stepData hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a, ha, H⟩ := H hr
  refine ⟨a, ha, fun {S} hSL e he R _ n hn hR hMc α hα hMα U₀ hU₀ E _ _ U p₀ hp₀ hU ↦ ?_⟩
  set D := DomainSeq.torus S e he R (n + 1) hn
  have hT : ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).starBonds =
      S.unitStarBondsIn n hn (D.Ω (n + 1)) Finset.univ := by
    rw [Scales.unitStarBondsIn_univ]
    exact DomainSeq.starBonds_stepCoordinateSets _ _ _
  have hΩ : D.Ω (n + 2) = ∅ := DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  -- the current of `U(p₀)` lies in the domain of the currents about itself
  have hJ₀ : ∀ μ x, current (S.spacing 0 : ℂ) hG (U p₀).toConfig μ x ∈ G.lieC ∧
      S.spacing (min (D.toDomSeq.sc x) n) ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (U p₀).toConfig μ x -
          current (S.spacing 0 : ℂ) hG U₀.toConfig μ x‖ < a := fun μ x ↦
    ⟨current_mem_lieC _ _ (fun μ x ↦ AverageHolo.carrier_le_complexified G G.isClosed_mats
      G.isConnected_carrier (U p₀ μ x).2) μ x, by rw [hp₀, sub_self, norm_zero, mul_zero]; exact ha⟩
  have hJ := (show Config.AnalyticFamilyAt (fun p ↦ (U p).toConfig) p₀ from hU).analyticAt_current
    hG (S.spacing 0 : ℂ)
  have h := H hSL D hn hR hMc hΩ hα hMα U₀ hU₀ (U := U)
    (J := fun p ↦ current (S.spacing 0 : ℂ) hG (U p).toConfig) hp₀ hJ₀ hU hJ Finset.univ
  have hd : ∀ p, torusUnitData hG S e he R r n hn (U p).toConfig =
      D.stepData r n hn (U p).toConfig (current (S.spacing 0 : ℂ) hG (U p).toConfig) :=
    fun _ ↦ rfl
  simp only [hd]
  rw [hT]
  exact h

omit [NeZero N] in
/-- **The maps `L q_c` of `𝔤` of the step are analytic along the analytic families through the
regular configurations** (Core, `lem:unit-average-bond`(i) at a regular background: `F(B)(c)`,
hence its linear part `L Q̃`, is holomorphic in the configuration on the domain of the averages;
`thm:unit-lattice`(iii)): for every log radius `r` and scale factor `L` there is `α₀ > 0` such
that on every torus with the scale factor `L`, at every step `n → n + 1`, along every family
`U(p)` of gauge fields analytic at `p₀` through a field `U₀` regular for the domains of the level
`n + 1` with a constant `0 ≤ α ≤ α₀`, the real linear maps `L q_c` of `𝔤` (`unitQcLie`) at the
average `V^{(n)}` of the data of the step at `U(p)` are analytic at `p₀`, at every bond `c`.  At
`U₀ = 1` it is `DomainSeq.analyticAt_unitQcLie_config_stepData`, which holds without the
regularity.

The loops of the averages of `U₀` below the level `n + 1` lie in the open ball of radius `r`
(`exists_avgLoopsLtInBelow_of_mem_regularFields`): those below `n` make `M^n` holomorphic, and
those of the level `n` put `M^n U₀` in the domain where `L q_c` is holomorphic
(`DomainSeq.analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn`). -/
theorem exists_analyticAt_unitQcLie_torusUnitData [ConnectedSpace G.carrier] (hG : G.LieInput)
    {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ α₀ > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {n : ℕ} (hn : n + 1 ≤ S.k) {α : ℝ}, 0 ≤ α → α ≤ α₀ →
      ∀ U₀ : GField G S.size, SupportField.restrict Finset.univ U₀ ∈
        regularFields (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG α →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → GField G S.size} {p₀ : E},
        U p₀ = U₀ → GField.AnalyticFamilyAt U p₀ →
        ∀ (c : Fin 4 × Site (S.cellNum (n + 1))) (X : LieSpace hG),
        AnalyticAt ℝ (fun p ↦ unitQcLie hG r S.L
          (torusUnitData hG S e he R r n hn (U p).toConfig).config c X) p₀ := by
  obtain ⟨α₀, hα₀, hloops⟩ := exists_avgLoopsLtInBelow_of_mem_regularFields hG hr L
  refine ⟨α₀, hα₀, fun {S} hSL e he R _ n hn α hα hαα₀ U₀ hU₀ E _ _ U p₀ hp₀ hU c X ↦ ?_⟩
  have hb := hloops hSL hn hα hαα₀ U₀ hU₀
  set D := DomainSeq.torus S e he R (n + 1) hn
  have h₀ : MultiscaleAverages.MpowAvgLoopsLtIn S.blockRadius S.mT S.k r n
      ((U p₀).toConfig.cast S.size_eq_nn) := by
    rw [hp₀, ← GField.toConfig_cast]
    exact (hb.mono n.le_succ :)
  have hc : (D.stepData r n hn (U p₀).toConfig 0).config.AvgLoopsLtAt r S.L c.1 c.2 := by
    rw [D.config_stepData_toConfig hr n hn, hp₀]
    exact (GField.avgLoopsLtInBelow_iff S hr).1 hb n n.lt_succ_self hn c.1 c.2
  exact D.analyticAt_unitQcLie_config_stepData_of_mpowAvgLoopsLtIn hn hG hr.lt_one.le
    (J := fun p ↦ current (S.spacing 0 : ℂ) hG (U p).toConfig) hU h₀ hc X

omit [CompactSpace G.carrier] in
/-- **The Gaussian normalisation is analytic along the families along which its closed form
holds** ([WL] `lem:zero-coupling-family`, Core `eq:gaussian-normalisation`): along a family `U(p)`
of configurations such that the average of the step is real near `p₀`, the form `Γ` positive
definite at `p₀`, and `Γ` and the maps `L q_c` analytic at `p₀`, the normalisation
`Z^{(n)}(U(p)) = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` (`gaussianNormalisation_eq`) is analytic
at `p₀`: the central factor is analytic (`analyticAt_centralFactor`), the determinants not
vanishing, and the Gaussian integral is analytic in the form
(`analyticAt_integral_exp_neg_div_two`). -/
theorem analyticAt_gaussianNormalisation_of_isRealUnitAverage (hG : G.LieInput) {r : ℝ} {n : ℕ}
    (hn : n + 1 ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : E → Config N S.size} {p₀ : E}
    (hR : ∀ᶠ p in 𝓝 p₀, IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn (U p)).config
      ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).coarse)
    (hpos : (unitRealForm hG (torusUnitData hG S e he R r n hn (U p₀))
      ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).starBonds).PosDef)
    (hΓ : ∀ x, AnalyticAt ℝ (fun p ↦ unitRealForm hG (torusUnitData hG S e he R r n hn (U p))
      ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).starBonds x) p₀)
    (hq : ∀ c ∈ ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).coarse,
      ∀ X : LieSpace hG,
      AnalyticAt ℝ (fun p ↦ unitQcLie hG r S.L
        (torusUnitData hG S e he R r n hn (U p)).config c X) p₀) :
    AnalyticAt ℝ (fun p ↦ gaussianNormalisation hG S e he R r n hn (U p)) p₀ := by
  have hc : AnalyticAt ℝ (fun p ↦ centralFactor hG r S.L
      (torusUnitData hG S e he R r n hn (U p)).config
      ((DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn).coarse) p₀ :=
    analyticAt_centralFactor hq fun _ hc ↦ hR.self_of_nhds.det_unitQcLie_ne_zero hG hc
  refine (hc.mul (analyticAt_integral_exp_neg_div_two hΓ hpos volume)).congr ?_
  filter_upwards [hR] with p hp
  rw [gaussianNormalisation_eq hp]
  rfl

end Torus

namespace ZeroCouplingSetting

/-! ### The analytic inputs of the Core -/

/-- **The moved minimiser `U_{j+1}(e^{iB})` is analytic in `B` at `0`** (Core,
`thm:background-field`(iii) at the trivial base `V_0 = 1`, `U_0 = 1`, `def:polarisation`:
`U(B) = (e^{ia₀ℋ(𝔟_B)} U_0)^{w_B}` with `ℋ(𝔟_B)` and `w_B` holomorphic in `B` on a polydisc, and
`U(B)` the configuration of `thm:minimiser` for `V_B = e^{iB}` which is in the axial gauge for
real `B`), in the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain: the values of
`U_{j+1}(e^{iB})` on the positive bonds are real analytic
functions of the unit field `B` of `T^{(j+1)}` at `0`.  The Core states it for every step on a
torus; the level `j + 1` is the step `j + 1` on the torus of the step `n + 1`.  This is
`DomainSeq.exists_analyticAt_stepBackground_expLayer` (from upstream's
`CoreLean.RetainedVariational.retained_background_field`) on the torus sequence of the level: the
data `e^{iB}` are in the setting of a step for `B` near `0`
(`eventually_isStepSetting_levelStepPoint`). -/
theorem analyticAt_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n) σ w, AnalyticAt ℝ (fun B ↦ ((P.levelMinimiser n m j hj B σ w : Mat))) 0 := by
  obtain ⟨Mc, h⟩ :=
    DomainSeq.exists_analyticAt_stepBackground_expLayer G G.lieInput_of_compactSpace L
  refine eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ hMc n m j hj σ w ↦ ?_⟩
  -- the data `e^{iB}` are in the setting of a step for `B` near `0`, at every small `ε > 0`
  have hset : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ B in 𝓝 0,
      (P.levelTorus n m j hj).IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v
        P.K.a₁v P.K.B₃ L j (Data.expLayer G.lieInput_of_compactSpace (j + 1) B) ε := by
    have hB₃ : 0 < 4 * P.K.B₃ := by have := P.K.B₃_pos; positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos P.K.a₁v_pos hB₃)] with ε hε
    refine P.eventually_isStepSetting_levelStepPoint m hj (le_of_max_le_right hMc) hε.1 ?_
    have := (lt_div_iff₀ hB₃).1 hε.2
    linarith
  exact h P.isLogRadius (P.levelTorus n m j hj) rfl (le_of_max_le_left hMc) (a₀v := P.K.a₀v)
    (a₁v := P.K.a₁v) (n := j) (j + 1) P.K.one_le_B₃ hset σ w

/-- **The form `Γ = C^* Δ^{(j)} C` of the step is analytic in the configuration near `1`** (Core,
`thm:unit-lattice`(iii) at the trivial background `U_{j+1} = 1`: the form `Δ^{(j)}` at the pair
`(e^{ia₀A'}U_{j+1}, 𝐉)` is holomorphic in `(A', 𝐉)`; with `𝐉 = J(U)`, and the projection `C` at
`V^{(j)} = M^j(U)`, holomorphic in `U` by `lem:unit-average-bond`(i)), in the regime, at every
level `j + 1 ≤ n + 1` of every torus of the chain: along a family
`U(p)` of configurations of the torus, with values in `G` near `p₀`, whose values on the positive
bonds are analytic at `p₀`, with `U(p₀) = 1`, the values `Γ_{U(p)}(x)` of the form of the data of
the step at `U(p)` (`levelUnitData`) on the functions `x` on `𝖻^*(𝕋)` with values in `𝔤` are
analytic at `p₀`.

This is the case of `exists_analyticAt_unitRealForm_torusUnitData` on the torus of the level, at
the field `1 ∈ 𝔘(0)` (`one_mem_regularFields`), applied to a lift of the family to gauge fields
(`GField.exists_tendsto_of_eventually_isGField`). The star bonds `𝖻^*(𝕋)` are
`𝖻^*(𝒪) ∩ Λ^{(j)}_b` for `Λ` the whole torus.
It rests on upstream's holomorphy of the entries of its matrix `GamV`
(`CoreLean.RetainedUnit.pair_entry_analytic`). -/
theorem analyticAt_unitRealForm_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E),
        (∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ x : (P.levelSets n m j hj).starBonds → LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitRealForm G.lieInput_of_compactSpace
            (P.levelUnitData n m j hj (U p)) (P.levelSets n m j hj).starBonds x) p₀ := by
  obtain ⟨Mc, -, H⟩ := exists_analyticAt_unitRealForm_torusUnitData (G := G)
    G.lieInput_of_compactSpace L
  refine eventually_regime_iff.2 ⟨1, one_pos, Mc,
    fun P _ hMc n m j hj E _ _ U₁ p₀ hUG₁ h1₁ hU₁ x ↦ ?_⟩
  obtain ⟨V, hUU, -⟩ := GField.exists_tendsto_of_eventually_isGField (G := G) (V₀ := 1)
    (Config.AnalyticFamilyAt.tendsto hU₁ h1₁) hUG₁
  let U := fun p ↦ (V p).toConfig
  change U =ᶠ[𝓝 p₀] U₁ at hUU
  have h1 : U p₀ = 1 := hUU.self_of_nhds.trans h1₁
  have hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀ := fun σ w ↦
    (hU₁ σ w).congr (hUU.mono fun p hp ↦ by simp only [hp])
  suffices AnalyticAt ℝ (fun p ↦ unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)) (P.levelSets n m j hj).starBonds x) p₀ from
    this.congr (hUU.mono fun p hp ↦ by simp only [hp])
  obtain ⟨a, ha, H⟩ := H P.isLogRadius
  -- the family as gauge fields, through `1`, regular with the constant `0`
  have hV₀ : SupportField.restrict Finset.univ (V p₀) ∈
      regularFields (P.levelTorus n m j hj) Finset.univ G.lieInput_of_compactSpace 0 := by
    rw [show V p₀ = 1 from GField.toConfig_injective h1]
    exact one_mem_regularFields le_rfl
  have hMα : (((P.chainScales n m).L ^ P.e : ℕ) : ℝ) * 0 ≤ a := by
    rw [mul_zero]
    exact ha.le
  have h := H (S := P.chainScales n m) rfl (e := P.e) (he := Scales.le_mT_torusChain) (R := P.R)
    (Nat.succ_le_succ hj) P.twentySeven_le_R hMc le_rfl hMα (V p₀) hV₀
    (U := V) rfl hU
  -- the sets and the data of the level are those of the step `j + 1` of the torus of the level
  have e1 : P.levelSets n m j hj = (DomainSeq.torus (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R (j + 1) (Nat.succ_le_succ hj)).stepCoordinateSets j
        (Nat.succ_le_succ hj) := rfl
  have e2 : ∀ p, P.levelUnitData n m j hj (U p) = torusUnitData G.lieInput_of_compactSpace
      (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.r j (Nat.succ_le_succ hj) (U p) :=
    fun _ ↦ rfl
  simp only [e2]
  dsimp only [U]
  revert x
  rw [e1]
  exact h

/-- **The maps `L q_c` of `𝔤` of the step are analytic in the configuration near `1`** (Core,
`lem:unit-average-bond`(i): `F(B)(c)`, hence its linear part `L Q̃`, is holomorphic in the
configuration; `L q_c = L Q̃ ∘ δ_{b_0(c)}` at `V^{(j)} = M^j(U)`), in the regime, at every level
`j + 1 ≤ n + 1` of every torus of the chain: along a family `U(p)`
of configurations of the torus, with values in `G` near `p₀`, whose values on the positive bonds
are analytic at `p₀`, with `U(p₀) = 1`, the real linear maps `L q_c` of `𝔤` (`unitQcLie`) at the
average `V^{(j)}` of the data of the step at `U(p)` are analytic at `p₀`, at every bond `c` of
`𝖼(𝕋)`.

This is the case of the data of the step on the torus of the chain of
`DomainSeq.analyticAt_unitQcLie_config_stepData`, which holds for every sequence of domains: the
regime, the step, the values in `G` and `c ∈ 𝖼(𝕋)` are not needed; they are kept so that the
statement has the form of the other inputs of `analyticAt_levelNormalisation_levelMinimiser`. -/
theorem analyticAt_unitQcLie_levelUnitData :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E),
        (∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ c ∈ (P.levelSets n m j hj).coarse, ∀ X : LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
            (P.levelUnitData n m j hj (U p)).config c X) p₀ :=
  Eventually.of_forall fun P n m j hj _ _ _ _ _ _ h1 hU c _ X ↦
    (P.levelTorus n m j hj).analyticAt_unitQcLie_config_stepData (Nat.succ_le_succ hj) _
        P.isLogRadius.pos P.isLogRadius.lt_one.le hU h1 c X

end ZeroCouplingSetting

/-! ### `Z^{(j)}(U_{j+1}(e^{iB}))` and its logarithm -/

/-- **`B ↦ Z^{(j)}(U_{j+1}(e^{iB}))` is analytic at `0`** ([WL] `lem:zero-coupling-family`), in
the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain
(`analyticAt_gaussianNormalisation_of_isRealUnitAverage`): for `B` near `0`,
`Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` at `U_{j+1}(e^{iB})`
(`ZeroCouplingSetting.levelNormalisation_eq` in the real setting of
`eventually_isRealUnitAverage_posDef_levelMinimiser`).  The determinants are analytic in `B`
(`AnalyticAt.linearMap_det` along the moved minimiser,
`ZeroCouplingSetting.analyticAt_unitQcLie_levelUnitData`,
`ZeroCouplingSetting.analyticAt_levelMinimiser`) and do not vanish at `0`, and the Gaussian
integral is analytic in the form, positive definite at `0`
(`analyticAt_integral_exp_neg_div_two`,
`ZeroCouplingSetting.analyticAt_unitRealForm_levelUnitData`). -/
theorem analyticAt_levelNormalisation_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j (hj : j ≤ n),
        AnalyticAt ℝ (fun B ↦ P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B)) 0 := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser,
    ZeroCouplingSetting.analyticAt_unitRealForm_levelUnitData,
    ZeroCouplingSetting.analyticAt_unitQcLie_levelUnitData,
    eventually_isRealUnitAverage_posDef_levelMinimiser] with P hU hΓ hq hR n m j hj
  have h1 := P.levelMinimiser_zero m hj
  have hG : ∀ B σ w, P.levelMinimiser n m j hj B σ w ∈ G.carrier := fun _ _ _ ↦
    DomainSeq.stepBackground_apply_mem ..
  exact analyticAt_gaussianNormalisation_of_isRealUnitAverage G.lieInput_of_compactSpace
    (Nat.succ_le_succ hj) ((hR n m j hj).mono fun _ h ↦ h.1) (hR n m j hj).self_of_nhds.2
    (hΓ n m j hj _ 0 (.of_forall hG) h1 (hU n m j hj))
    (hq n m j hj _ 0 (.of_forall hG) h1 (hU n m j hj))

/-- **The functionals of the levels are analytic at `0`** ([WL] `lem:zero-coupling-family`, whose
polarisation reads the second derivatives of the functional at `0`), in the regime, at every level
`j + 1 ≤ n + 1` of every torus of the chain: `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` is analytic at `0`
(`analyticAt_levelNormalisation_levelMinimiser`: the closed form
`Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` of `lem:zero-coupling-family` near `0`, with the
moved minimiser analytic in `B` (Core `thm:background-field`(iii)) and `Γ`, `L q_c` analytic along
the analytic families of gauge fields through `1` (Core `thm:unit-lattice`(iii),
`lem:unit-average-bond`(i))) and positive there
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`).  The source calls the functions of
`B` holomorphic; `ContDiffAt ℝ 2`, which the polarisation uses, follows
(`contDiffAt_levelFunction`). -/
theorem analyticAt_levelFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelFunction n m j) 0 := by
  filter_upwards [analyticAt_levelNormalisation_levelMinimiser,
    eventually_pos_gaussianNormalisation_torusMovedMinimiser] with P hZ hpos n m j
  exact (analyticAt_log (hpos n m j j.is_le).self_of_nhds).comp
    (f := fun B ↦ P.levelNormalisation n m j j.is_le (P.levelMinimiser n m j j.is_le B))
    (hZ n m j j.is_le)

/-- The functionals of the levels are of class `C²` at `0`, in the regime, at every level of every
torus of the chain (`analyticAt_levelFunction`): the hypothesis of the API of
the polarisation (`polarisation_eq_deriv_deriv`, `polarisationBeta_add`). -/
theorem contDiffAt_levelFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ j : Fin (n + 1), ContDiffAt ℝ 2 (P.levelFunction n m j) 0 :=
  analyticAt_levelFunction.mono fun _ h n m j ↦ (h n m j).contDiffAt

/-- **`F_m` is analytic at `0`**, in the regime, on every torus of the chain:
the last level of `analyticAt_levelFunction`. -/
theorem analyticAt_zeroCouplingFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      AnalyticAt ℝ (P.chainFunction n m) 0 :=
  analyticAt_levelFunction.mono fun _ h n m ↦ h n m (Fin.last n)

/-- `F_m` is of class `C²` at `0`, in the regime, on every torus of the chain: the last level of
`contDiffAt_levelFunction`. -/
theorem contDiffAt_zeroCouplingFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ContDiffAt ℝ 2 (P.chainFunction n m) 0 :=
  contDiffAt_levelFunction.mono fun _ h n m ↦ h n m (Fin.last n)

end CoreLean.WilsonLoop
