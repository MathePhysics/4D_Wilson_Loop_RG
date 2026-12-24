module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.UnitConfigAnalytic
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Analytic

@[expose] public section

/-!
# The functionals `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels are analytic at `B = 0`

The functionals `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the levels `j + 1 ≤ n + 1` on the
torus `𝕋_m` of the chain for the step `n + 1` (`ZeroCouplingSetting.levelFunction`), whose last,
`F_m`, has the polarisation coefficients which define the coefficients `b_{n+1}` at zero coupling
([WL] `eq:beta-split`, `lem:zero-coupling-family`), and whose polarisations enter the proof of
Supplement `S-prop:gaussian-total`, are analytic at `B = 0`, in the regime of the settings and on
every torus of the chain which admits the step.  This file proves it from three analytic inputs of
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

open Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The analytic inputs of the Core -/

/-- **The moved minimiser `U_{j+1}(e^{iB})` is analytic in `B` at `0`** (Core,
`thm:background-field`(iii) at the trivial base `V_0 = 1`, `U_0 = 1`, `def:polarisation`:
`U(B) = (e^{ia₀ℋ(𝔟_B)} U_0)^{w_B}` with `ℋ(𝔟_B)` and `w_B` holomorphic in `B` on a polydisc, and
`U(B)` the configuration of `thm:minimiser` for `V_B = e^{iB}` which is in the axial gauge for
real `B`), in the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits
the step `n + 1`: the values of `U_{j+1}(e^{iB})` on the positive bonds are real analytic
functions of the unit field `B` of `T^{(j+1)}` at `0`.  The Core states it for every step on a
torus; the level `j + 1` is the step `j + 1` on the torus of the step `n + 1`.  This is
`DomainSeq.exists_analyticAt_stepBackground_expLayer` (from upstream's
`CoreLean.RetainedVariational.retained_background_field`) on the torus sequence of the level: the
data `e^{iB}` are in the setting of a step for `B` near `0`
(`eventually_isStepSetting_levelStepPoint`). -/
theorem analyticAt_levelMinimiser [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) σ w, AnalyticAt ℝ (fun B ↦ ((P.levelMinimiser n m j hj B σ w : Mat))) 0 := by
  obtain ⟨Mc, h⟩ :=
    DomainSeq.exists_analyticAt_stepBackground_expLayer G G.lieInput_of_compactSpace L
  refine eventually_regime_iff.2 ⟨1, one_pos, max Mc L, fun P _ hMc n m hm j hj σ w ↦ ?_⟩
  -- the data `e^{iB}` are in the setting of a step for `B` near `0`, at every small `ε > 0`
  have hset : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ B in 𝓝 0,
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).IsStepSetting P.isLogRadius G.lieInput_of_compactSpace P.K.a₀v
        P.K.a₁v P.K.B₃ L j (Data.expLayer G.lieInput_of_compactSpace (j + 1) B) ε := by
    have hB₃ : 0 < 4 * P.K.B₃ := by have := P.K.B₃_pos; positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos P.K.a₁v_pos hB₃)] with ε hε
    refine P.eventually_isStepSetting_levelStepPoint hm hj (le_of_max_le_right hMc) hε.1 ?_
    have := (lt_div_iff₀ hB₃).1 hε.2
    linarith
  exact h P.isLogRadius (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R
    (j + 1) (Nat.succ_le_succ hj)) rfl (le_of_max_le_left hMc) (a₀v := P.K.a₀v)
    (a₁v := P.K.a₁v) (n := j) (j + 1) P.K.one_le_B₃ hset σ w

/-- **The form `Γ = C^* Δ^{(j)} C` of the step is analytic in the configuration near `1`** (Core,
`thm:unit-lattice`(iii) at the trivial background `U_{j+1} = 1`: the form `Δ^{(j)}` at the pair
`(e^{ia₀A'}U_{j+1}, 𝐉)` is holomorphic in `(A', 𝐉)`; with `𝐉 = J(U)`, and the projection `C` at
`V^{(j)} = M^j(U)`, holomorphic in `U` by `lem:unit-average-bond`(i)), in the regime, at every
level `j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`: along a family
`U(p)` of configurations of the torus, with values in `G` near `p₀`, whose values on the positive
bonds are analytic at `p₀`, with `U(p₀) = 1`, the values `Γ_{U(p)}(x)` of the form of the data of
the step at `U(p)` (`levelUnitData`) on the functions `x` on `𝖻^*(𝕋)` with values in `𝔤` are
analytic at `p₀`.

This is the case of `DomainSeq.exists_analyticAt_unitRealForm_stepData` on the torus sequence of
the level, at the field `1 ∈ 𝔘(0)` (`one_mem_regularFields`) and the currents `𝐉(p) = J(U(p))`,
real analytic along the family (`Config.AnalyticFamilyAt.analyticAt_current`), in the domain of
the currents about `J(1)`, applied to the family changed to `1` off a neighbourhood of `p₀`; the
star bonds `𝖻^*(𝕋)` are
`𝖻^*(𝒪) ∩ Λ^{(j)}_b` for `Λ` the whole torus.  It rests on upstream's holomorphy of the entries of
its matrix `GamV` (`CoreLean.RetainedUnit.pair_entry_analytic`). -/
theorem analyticAt_unitRealForm_levelUnitData [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E),
        (∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ x : (P.levelSets n m j hj).starBonds → LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitRealForm G.lieInput_of_compactSpace
            (P.levelUnitData n m j hj (U p)) (P.levelSets n m j hj).starBonds x) p₀ := by
  obtain ⟨Mc, -, H⟩ := DomainSeq.exists_analyticAt_unitRealForm_stepData
    G.lieInput_of_compactSpace L
  refine eventually_regime_iff.2 ⟨1, one_pos, Mc,
    fun P _ hMc n m _ j hj E _ _ U₁ p₀ hUG₁ h1₁ hU₁ x ↦ ?_⟩
  -- the family, changed to `1` off a neighbourhood of `p₀`, has its values in `G`
  classical
  let U : E → Config N (P.chainScales n m).size := fun p ↦
    if ∀ σ w, U₁ p σ w ∈ G.carrier then U₁ p else 1
  have hUU : U =ᶠ[𝓝 p₀] U₁ := hUG₁.mono fun p hp ↦ by simp only [U, hp, forall_const, ↓reduceIte]
  have hUG : ∀ p σ w, U p σ w ∈ G.carrier := fun p σ w ↦ by
    by_cases hp : ∀ σ w, U₁ p σ w ∈ G.carrier
    · simp only [U, hp, forall_const, ↓reduceIte]
    · simp only [U, hp, ↓reduceIte]
      exact G.carrier.one_mem
  have h1 : U p₀ = 1 := hUU.self_of_nhds.trans h1₁
  have hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀ := fun σ w ↦
    (hU₁ σ w).congr (hUU.mono fun p hp ↦ by simp only [hp])
  suffices AnalyticAt ℝ (fun p ↦ unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj (U p)) (P.levelSets n m j hj).starBonds x) p₀ from
    this.congr (hUU.mono fun p hp ↦ by simp only [hp])
  obtain ⟨a, ha, H⟩ := H P.isLogRadius
  have hk : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  -- the family as gauge fields, through `1`
  let V : E → GField G (P.chainScales n m).size := fun p σ w ↦ ⟨U p σ w, hUG p σ w⟩
  have hV₀ : SupportField.restrict Finset.univ (V p₀) ∈
      regularFields D Finset.univ G.lieInput_of_compactSpace 0 := by
    rw [show V p₀ = 1 from GField.toConfig_injective h1]
    exact one_mem_regularFields le_rfl
  have hT : (P.levelSets n m j hj).starBonds =
      (P.chainScales n m).unitStarBondsIn j hk (D.Ω (j + 1)) Finset.univ := by
    rw [Scales.unitStarBondsIn_univ]
    exact DomainSeq.starBonds_stepCoordinateSets _ _ _
  have hΩ : D.Ω (j + 2) = ∅ := DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  have hMα : (((P.chainScales n m).L ^ P.e : ℕ) : ℝ) * 0 ≤ a := by
    rw [mul_zero]
    exact ha.le
  have hVU : ∀ p, (V p).toConfig = U p := fun _ ↦ rfl
  -- the current of `U(p₀)` lies in the domain of the currents about itself
  have hJ₀ : ∀ μ x, current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace
      (U p₀) μ x ∈ G.lieC ∧ (P.chainScales n m).spacing (min (D.toDomSeq.sc x) j) ^ 3 *
        ‖current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (U p₀) μ x -
          current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace
            (V p₀).toConfig μ x‖ < a := fun μ x ↦
    ⟨current_mem_lieC _ _ (fun μ x ↦ AverageHolo.carrier_le_complexified G G.isClosed_mats
      G.isConnected_carrier (hUG p₀ μ x)) μ x, by rw [hVU, sub_self, norm_zero, mul_zero]; exact ha⟩
  have hJ := (show Config.AnalyticFamilyAt U p₀ from hU).analyticAt_current
    G.lieInput_of_compactSpace ((P.chainScales n m).spacing 0 : ℂ)
  have h := H rfl D hk P.twentySeven_le_R hMc hΩ le_rfl hMα (V p₀) hV₀ (U := V)
    (J := fun p ↦ current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (U p))
    rfl hJ₀ hU hJ Finset.univ
  have hd : ∀ p, P.levelUnitData n m j hj (U p) = D.stepData P.r j hk (U p)
      (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (U p)) :=
    fun _ ↦ rfl
  simp only [hVU] at h
  simp only [hd]
  revert x
  rw [hT]
  exact h

/-- **The maps `L q_c` of `𝔤` of the step are analytic in the configuration near `1`** (Core,
`lem:unit-average-bond`(i): `F(B)(c)`, hence its linear part `L Q̃`, is holomorphic in the
configuration; `L q_c = L Q̃ ∘ δ_{b_0(c)}` at `V^{(j)} = M^j(U)`), in the regime, at every level
`j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`: along a family `U(p)`
of configurations of the torus, with values in `G` near `p₀`, whose values on the positive bonds
are analytic at `p₀`, with `U(p₀) = 1`, the real linear maps `L q_c` of `𝔤` (`unitQcLie`) at the
average `V^{(j)}` of the data of the step at `U(p)` are analytic at `p₀`, at every bond `c` of
`𝖼(𝕋)`.

This is the case of the data of the step on the torus of the chain of
`DomainSeq.analyticAt_unitQcLie_config_stepData`, which holds for every sequence of domains: the
regime, the step, the values in `G` and `c ∈ 𝖼(𝕋)` are not needed; they are kept so that the
statement has the form of the other inputs of `analyticAt_levelNormalisation_levelMinimiser`. -/
theorem analyticAt_unitQcLie_levelUnitData :
    ∀ᶠ P in regime G L, ∀ n m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
      ∀ j (hj : j ≤ n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (U : E → Config N (P.chainScales n m).size) (p₀ : E),
        (∀ᶠ p in 𝓝 p₀, ∀ σ w, U p σ w ∈ G.carrier) →
        U p₀ = 1 → (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : Mat))) p₀) →
        ∀ c ∈ (P.levelSets n m j hj).coarse, ∀ X : LieSpace G.lieInput_of_compactSpace,
          AnalyticAt ℝ (fun p ↦ unitQcLie G.lieInput_of_compactSpace P.r (P.chainScales n m).L
            (P.levelUnitData n m j hj (U p)).config c X) p₀ :=
  Eventually.of_forall fun P n m _ j hj _ _ _ _ _ _ h1 hU c _ X ↦
    (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
      (Nat.succ_le_succ hj)).analyticAt_unitQcLie_config_stepData (Nat.succ_le_succ hj) _
        P.isLogRadius.pos P.isLogRadius.lt_one.le hU h1 c X

end ZeroCouplingSetting

/-! ### `Z^{(j)}(U_{j+1}(e^{iB}))` and its logarithm -/

/-- **`B ↦ Z^{(j)}(U_{j+1}(e^{iB}))` is analytic at `0`** ([WL] `lem:zero-coupling-family`), in
the regime, at every level `j + 1 ≤ n + 1` of every torus of the chain which admits the step
`n + 1`: for `B` near `0`, `Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` at `U_{j+1}(e^{iB})`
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
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j (hj : j ≤ n),
        AnalyticAt ℝ (fun B ↦ P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B)) 0 := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser,
    ZeroCouplingSetting.analyticAt_unitRealForm_levelUnitData,
    ZeroCouplingSetting.analyticAt_unitQcLie_levelUnitData,
    eventually_isRealUnitAverage_posDef_levelMinimiser] with P hU hΓ hq hR n m hm j hj
  have h1 := P.levelMinimiser_zero hm hj
  have hG : ∀ B σ w, P.levelMinimiser n m j hj B σ w ∈ G.carrier := fun _ _ _ ↦
    DomainSeq.stepBackground_apply_mem ..
  have hR₀ := (hR n m hm j hj).self_of_nhds
  -- the factor of the central bonds
  have hc : AnalyticAt ℝ (fun B ↦ centralFactor G.lieInput_of_compactSpace P.r
      (P.chainScales n m).L (P.levelUnitData n m j hj (P.levelMinimiser n m j hj B)).config
      (P.levelSets n m j hj).coarse) 0 := by
    refine Finset.analyticAt_fun_prod _ fun c hc ↦ ?_
    have hne := hR₀.1.det_unitQcLie_ne_zero G.lieInput_of_compactSpace hc
    exact ((AnalyticAt.linearMap_det (hq n m hm j hj _ 0 (.of_forall hG) h1 (hU n m hm j hj) c
      hc)).abs
      hne).inv (abs_ne_zero.2 hne)
  -- the Gaussian integral
  have hI := analyticAt_integral_exp_neg_div_two
    (hΓ n m hm j hj _ 0 (.of_forall hG) h1 (hU n m hm j hj))
    hR₀.2 volume
  refine (hc.mul hI).congr ?_
  filter_upwards [hR n m hm j hj] with B hB
  rw [P.levelNormalisation_eq hB.1]
  rfl

/-- **The functionals of the levels are analytic at `0`** ([WL] `lem:zero-coupling-family`, whose
polarisation reads the second derivatives of the functional at `0`), in the regime, at every level
`j + 1 ≤ n + 1` of every torus of the chain which admits the step `n + 1`:
`B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` is analytic at `0`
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
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j : Fin (n + 1), AnalyticAt ℝ (P.levelFunction n m j) 0 := by
  filter_upwards [analyticAt_levelNormalisation_levelMinimiser,
    eventually_pos_gaussianNormalisation_torusMovedMinimiser] with P hZ hpos n m hm j
  exact (analyticAt_log (hpos n m hm j j.is_le).self_of_nhds).comp
    (f := fun B ↦ P.levelNormalisation n m j j.is_le (P.levelMinimiser n m j j.is_le B))
    (hZ n m hm j j.is_le)

/-- The functionals of the levels are of class `C²` at `0`, in the regime, at every level of every
torus of the chain which admits the step (`analyticAt_levelFunction`): the hypothesis of the API of
the polarisation (`polarisation_eq_deriv_deriv`, `polarisationBeta_add`). -/
theorem contDiffAt_levelFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ j : Fin (n + 1), ContDiffAt ℝ 2 (P.levelFunction n m j) 0 :=
  analyticAt_levelFunction.mono fun _ h n m hm j ↦ (h n m hm j).contDiffAt

/-- **`F_m` is analytic at `0`**, in the regime, on every torus of the chain which admits the step
`n + 1`: the last level of `analyticAt_levelFunction`. -/
theorem analyticAt_zeroCouplingFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → AnalyticAt ℝ (P.chainFunction n m) 0 :=
  analyticAt_levelFunction.mono fun _ h n m hm ↦ h n m hm (Fin.last n)

/-- `F_m` is of class `C²` at `0`, in the regime, on every torus of the chain which admits the
step: the last level of `contDiffAt_levelFunction`. -/
theorem contDiffAt_zeroCouplingFunction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ContDiffAt ℝ 2 (P.chainFunction n m) 0 :=
  contDiffAt_levelFunction.mono fun _ h n m hm ↦ h n m hm (Fin.last n)

end CoreLean.WilsonLoop
