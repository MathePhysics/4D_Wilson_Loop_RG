module

public import CoreLean.WilsonLoop.Core.ChainOldActionAnalytic
public import CoreLean.WilsonLoop.Core.StepBeta
public import CoreLean.WilsonLoop.Core.TorusLevelFunctionalDilation
public import CoreLean.WilsonLoop.Core.TorusStepChangeRadius
public import CoreLean.WilsonLoop.Core.WLRegime
public import CoreLean.WilsonLoop.ForMathlib.Topology.Sequences.LimUnderShift

/-!
# Independence of the coefficients of the first family from the setting

## Main definitions

* `ZeroCouplingSetting.IsStepComparison P P' α θ`: the conditions under which both settings can
  be read on the chain of the first, with regularity constant `α` and cut-off bound `θ`.

## Main statements

* `ZeroCouplingSetting.stepBeta_withBlockExp` allows an arbitrary increase in the block size.
* `ZeroCouplingSetting.torusOldAction_eq_of_mem_chainRegularAbove` compares the old actions
  on regular configurations, and `ZeroCouplingSetting.stepMoment_eq_setting` compares the
  moments on tori of equal size.
* `ZeroCouplingSetting.exists_stepBeta_eq` strengthens [WL] `lem:infinite-volume`(iv).
  For fixed couplings and sufficiently small cut-offs the coefficients of the first family agree for
  any two settings. The threshold is uniform in the depth and the couplings.

## Implementation notes

Shift the first chain until its block size accommodates both sets of minimiser constants.
Read both functionals with the block size and separation of this chain. Its regular
configurations suffice for the induction. In particular the moved minimiser stays on
this chain and has the moved field as its average, so the same regularity bound controls
both background comparisons. Only at the last step do we pass to germs.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`(iv).
* Core `thm:minimiser`, `eq:step-torus-identity`, `def:polarisation`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace ZeroCouplingSetting

variable {L : ℕ} {P P' : ZeroCouplingSetting G L} {ϑ g : ℕ → ℝ}

/-! ### Changing the starting torus -/

/-- Equality of moments for the same earlier coefficients on tori of equal side implies
equality of the recursive coefficients ([WL] `eq:beta-definition`). Shifting either chain
does not change the image filter, even without a convergence assumption. -/
theorem stepBeta_eq_of_stepMoment_eq {n : ℕ}
    (h : ∀ j ≤ n, ∀ (b : ℕ → ℝ) (m m' : ℕ), P.e + m = P'.e + m' →
      P.stepMoment ϑ g b j m = P'.stepMoment ϑ g b j m') :
    ∀ j ≤ n + 1, P.stepBeta ϑ g j = P'.stepBeta ϑ g j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | k
    · rw [stepBeta_zero, stepBeta_zero]
    rw [stepBeta_succ, stepBeta_succ]
    refine limUnder_atTop_eq_of_comp_add (a := P'.e) (b := P.e) fun m ↦ ?_
    exact (h k (by omega) _ (m + P'.e) (m + P.e) (by omega)).trans (stepMoment_congr
      (fun _ _ ↦ rfl) (fun i hi ↦ ih (i + 1) (by omega) (by omega)) (fun _ _ ↦ rfl) _)

/-- Read the moment of the second setting on the first chain at the same side length,
with the first chain's block size and separation ([WL] `eq:polarisation-coefficient`).
This changes no radius and requires no regularity bound. -/
theorem stepMoment_eq_torusLevelFunctional {n m m' : ℕ} (hm : P.e + m = P'.e + m')
    (ϑ g β : ℕ → ℝ) :
    P'.stepMoment ϑ g β n m' = polarisationBeta (d := 2)
      (fun B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace ↦
        torusLevelFunctional P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
          P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v n (P.succ_le_k_chainScales n m)
          g β (stepCutoff ϑ) (GField.expChart B)) := by
  have hS := chainScales_congr (n := n) hm
  have hd : (P.chainScales n m).IsDilation (P'.chainScales n m') := by
    rw [hS]
    exact .refl _
  have he' : P'.e ≤ (P.chainScales n m).mT := by
    rw [hS]
    exact Scales.le_mT_torusChain
  exact (P'.polarisationBeta_torusLevelFunctional_eq_stepMoment hd Scales.le_mT_torusChain
    he' P.R (P.succ_le_k_chainScales n m) ϑ g β).symm

/-- Raising the block exponent preserves every coefficient, for arbitrary couplings and
thresholds ([WL] `eq:beta-definition`). The same torus occurs later in the original chain. -/
theorem stepBeta_withBlockExp (P : ZeroCouplingSetting G L) (e : ℕ) (he : P.e ≤ e) :
    (P.withBlockExp e he).stepBeta = P.stepBeta := by
  funext ϑ g j
  refine stepBeta_eq_of_stepMoment_eq (n := j) ?_ j j.le_succ
  intro k _ b m m' hm
  exact (stepMoment_eq_torusLevelFunctional (n := k) hm ϑ g b).symm

/-! ### Common bounds on the regular chain -/

/-- **Minimiser constants with `R₂ M₁ ≤ L^e` fit every sequence of domains of the chain** (Core
`thm:minimiser`, `MinimiserConstants.Fits`), whatever their radius: `fitsBlock_chainScales` for
constants other than those of the setting. -/
theorem fits_chainScales_of_mul_le (P : ZeroCouplingSetting G L) {r' : ℝ}
    {K : MinimiserConstants G r' L} (hM : K.R₂ * K.M₁ ≤ L ^ P.e) {n m : ℕ}
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) : K.Fits D where
  L_eq := rfl
  eM₁_le := K.eM₁_le_of_mul_le hM
  R₂_mul_le := hM.trans (Nat.le_mul_of_pos_left _ (NeZero.pos P.R))
  ten_mul_lt := K.ten_mul_lt_of_mul_le hM Scales.le_mT_torusChain

/-- Conditions for reading two settings on the first chain (Core `thm:minimiser`,
`def:regular-data`, `thm:fluctuation-coordinates`). The regularity parameter is `α`
and the bound on the cut-off thresholds is `θ`. Both are independent of the level. -/
structure IsStepComparison (P P' : ZeroCouplingSetting G L) (α θ : ℝ) : Prop where
  /-- The second set of minimiser constants fits on every torus of the first chain. -/
  fits : ∀ n m, P'.K.Fits (P.chainTorus n m)
  /-- Positive regularity margin for minimisers of data near the identity. -/
  pos : 0 < α
  /-- Regular configurations have regular averages with constant `2α`. -/
  regular : α ≤ regAvgSmallConst G P.r L
  /-- Both minimisers apply to the same data. -/
  common : P.K.IsCommonBound P'.K (2 * α)
  /-- The moved data lie within both mean radii. -/
  mean : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * α)) ≤
    min (meanRadiusOf P.r) (meanRadiusOf P'.r)
  /-- The reference field is in the domain for the first radius. -/
  domain : IsTorusStepThreshold G.lieInput_of_compactSpace P.r L α
  /-- The same assertion for the second radius. -/
  domain' : IsTorusStepThreshold G.lieInput_of_compactSpace P'.r L α
  /-- Fluctuations on the cut-off support lie in both coordinate domains. -/
  cutoff : θ ≤ min (fluctCoordRadius P.r L) (fluctCoordRadius P'.r L)
  /-- Lower averages of regular configurations are data of the corresponding levels. -/
  averages : ∀ n m p hp, ∀ U ∈ P.chainRegularLevel n m α p hp,
    U ∈ torusAveragesIn P.isLogRadius (P.chainScales n m) (P.chainRegularData n m α) p
  /-- The moved minimiser is regular at the preceding level and recovers the moved field. -/
  move : ∀ n m j (hj : j + 1 ≤ (P.chainScales n m).k) (g : ℝ), 0 ≤ g →
    ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
    ∀ A ∈ fluctDomain G.lieInput_of_compactSpace g θ,
      P.chainMovedMinimiser n m j hj g U A ∈
          P.chainRegularLevel n m α j (Nat.le_of_succ_le hj) ∧
        fieldAverage (P.chainScales n m) P.isLogRadius j (Nat.le_of_succ_le hj)
            (P.chainMovedMinimiser n m j hj g U A) =
          torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) A

/-- For a fixed second setting and large enough first block size both settings can
be compared on the first chain (Core `thm:minimiser`, `lem:average-domain`,
`thm:fluctuation-coordinates`). First choose the regularity constant, then the cut-off. -/
theorem eventually_exists_isStepComparison [ConnectedSpace G.carrier]
    (P' : ZeroCouplingSetting G L) :
    ∀ᶠ P in blockRegime G L, ∃ α, ∃ θ > 0, P.IsStepComparison P' α θ := by
  filter_upwards [eventually_le_pow_e_blockRegime G L (P'.K.R₂ * P'.K.M₁),
    eventually_mapsTo_chainRegularLevel_blockRegime,
    eventually_fieldAverage_chainMovedMinimiser_blockRegime]
    with P hM ⟨a, ha, hmap⟩ ⟨c, hc, hmove⟩
  have hL := P.odd_L.pos
  obtain ⟨b, hb, hd, hd'⟩ := exists_common_torusStepThreshold P.isLogRadius P'.isLogRadius
    G.lieInput_of_compactSpace hL
  obtain ⟨ε, hε, hcommon⟩ := P.K.exists_isCommonBound P'.K
  obtain ⟨d, hd₀, hav⟩ := P.exists_mem_torusAveragesIn_chainRegularData
  have hρ := lt_min (meanRadiusOf_pos P.isLogRadius.pos) (meanRadiusOf_pos P'.isLogRadius.pos)
  have hmean : ∀ᶠ α : ℝ in 𝓝[>] 0,
      Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * α)) ≤
        min (meanRadiusOf P.r) (meanRadiusOf P'.r) := by
    have hcont : Continuous (fun α : ℝ ↦
        Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * α))) := by fun_prop
    exact (hcont.continuousWithinAt).eventually (ge_mem_nhds (by simpa using hρ))
  have hbound := lt_min (lt_min ha hb) (lt_min (lt_min hc hd₀)
    (lt_min (regAvgSmallConst_pos G P.isLogRadius.pos hL) (half_pos hε)))
  obtain ⟨α, hmean, hα, hsmall⟩ :=
    (hmean.and (eventually_mem_set.2 (Ioc_mem_nhdsGT hbound))).exists
  simp only [le_min_iff] at hsmall
  obtain ⟨⟨ha', hb'⟩, ⟨hc', had⟩, hreg, hε'⟩ := hsmall
  obtain ⟨t, ht, hmap⟩ := hmap α hα ha'
  have hcoord := lt_min (fluctCoordRadius_pos P.isLogRadius.pos hL)
    (fluctCoordRadius_pos P'.isLogRadius.pos hL)
  set θ := min (min t c) (min (fluctCoordRadius P.r L) (fluctCoordRadius P'.r L))
  have hθ : 0 < θ := lt_min (lt_min ht hc) hcoord
  refine ⟨α, θ, hθ, {
    fits := fun _ _ ↦ P.fits_chainScales_of_mul_le hM _
    pos := hα
    regular := hreg
    common := hcommon.mono (by linarith)
    mean := hmean
    domain := hd.mono hb'
    domain' := hd'.mono hb'
    cutoff := min_le_right _ _
    averages := hav α hα.le had
    move := fun n m j hj g hg U hU A hA ↦ ?_ }⟩
  have ht' : θ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hc'' : θ ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  exact ⟨hmap n m j hj g θ hg ht' U hU A hA,
    hmove n m j hj g θ hg hθ.le hc'' U (torusRegularLevel_mono hc' _ hU) A hA⟩

/-! ### A step on the regular chain -/

variable {α θ : ℝ} {n m j : ℕ}

section Chain

variable (H : P.IsStepComparison P' α θ)

include H

/-- Regularity at a higher level gives the domains at both log radii at every
lower step (Core `lem:restriction`, `lem:average-domain`). -/
theorem IsStepComparison.domains (hj : j + 1 ≤ (P.chainScales n m).k)
    {U : GField G (P.chainScales n m).size} (hU : U ∈ P.chainRegularAbove n m α (j + 1)) :
    IsTorusStepDomain G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R P.r j hj U ∧
      IsTorusStepDomain G.lieInput_of_compactSpace (P.chainScales n m) P.e
        Scales.le_mT_torusChain P.R P'.r j hj U := by
  obtain ⟨p, hp, hjp, hU⟩ := hU
  have hreg := regularFields_torus_subset_of_le hjp hp H.pos.le hU.2
  have hfit : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  exact ⟨H.domain rfl hfit.two_mul_L_le hj H.pos.le le_rfl U hreg,
    H.domain' rfl hfit.two_mul_L_le hj H.pos.le le_rfl U hreg⟩

/-- The two backgrounds coincide on every datum of the chain, including at level
zero (Core `thm:minimiser`, `def:regular-data`). -/
theorem torusBackground_eq_of_mem_chainRegularData (hj : j ≤ (P.chainScales n m).k)
    {W : GField G ((P.chainScales n m).cellNum j)} (hW : W ∈ P.chainRegularData n m α j) :
    torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj W =
      torusBackground P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v j hj W :=
  torusBackground_eq_of_isRegularData P.isMinimalOrbit P'.isMinimalOrbit
    (P.fitsBlock_chainScales _) ((H.fits n m).congr_domainSeq _) H.common
    (P.isRegularData_of_mem_chainRegularData H.pos.le H.regular hj hW)

/-- The step at regular data agrees for old actions agreeing on the regular chain
(Core `eq:localised-action`, `eq:step-torus-identity`). On the cut-off support the
moved field is itself a datum of the chain, with the same bound `2α`. -/
theorem torusStepFunctional_eq_of_mem_chainRegularData (hj : j + 1 ≤ (P.chainScales n m).k)
    {W : GField G ((P.chainScales n m).cellNum (j + 1))}
    (hW : W ∈ P.chainRegularData n m α (j + 1)) {g t : ℝ} {χ : ℝ → ℝ}
    (hg : 0 ≤ g) (hχ : IsStepCutoff χ t) (ht : t ≤ θ)
    {E E' : GField G (P.chainScales n m).size → ℝ}
    (hE : Set.EqOn E E' (P.chainRegularAbove n m α j)) :
    torusStepFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g χ E W =
      torusStepFunctional P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v j hj g χ E' W := by
  have heq := torusBackground_eq_of_mem_chainRegularData H hj hW
  obtain ⟨_, U, hU, rfl⟩ := hW
  have hbg : torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
      P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (j + 1) hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U) = U := hU.1
  have hmem := P.mem_chainRegularAbove (j := j + 1) le_rfl hU
  rw [← hbg] at hmem
  obtain ⟨hd, hd'⟩ := H.domains hj hmem
  refine torusStepFunctional_congr_radius heq hd hd' fun A hA ↦ ?_
  have hθ : A ∈ fluctDomain G.lieInput_of_compactSpace g θ :=
    fluctDomain_mono ht (support_fluctCutoff_subset hχ hA)
  obtain ⟨hm, hav⟩ := H.move n m j hj g hg U hU A hθ
  have hdata := P.fieldAverage_mem_chainRegularData hm
  rw [hav] at hdata
  have hreg := P.isRegularData_of_mem_chainRegularData H.pos.le H.regular
    (Nat.le_of_succ_le hj) hdata
  have hcoord := fluctDomain_mono H.cutoff hθ
  refine torusExponent_congr_radius hd hd' hg hcoord (mul_nonneg (by norm_num) H.pos.le)
    H.mean hreg heq (hE (P.chainRegularAbove_anti j.le_succ hmem)) ?_
    (hE (P.mem_chainRegularAbove le_rfl hm))
  rw [torusMovedBackground_def, torusMovedBackground_def,
    ← torusMovedField_congr_radius heq hd hd' hg hcoord]
  exact torusBackground_eq_of_mem_chainRegularData H (Nat.le_of_succ_le hj) hdata

variable {χ : ℕ → ℝ → ℝ}

/-- The old actions coincide on all configurations regular at level `j` or above,
for arbitrary common earlier coefficients (Core `def:old-terms`, [WL] `eq:beta-definition`).
Both settings are read on the first chain, with its block size and separation. -/
theorem torusOldAction_eq_of_mem_chainRegularAbove
    (hj : j ≤ (P.chainScales n m).k)
    (hs : ∀ i < j, 0 ≤ g i ∧ IsStepCutoff (χ i) (ϑ i) ∧ ϑ i ≤ θ) (β : ℕ → ℝ) :
    Set.EqOn
      (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j)
      (torusOldAction P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v g β χ j)
      (P.chainRegularAbove n m α j) := by
  induction j with
  | zero =>
    rw [torusOldAction_zero, torusOldAction_zero]
    exact Set.eqOn_refl _ _
  | succ j ih =>
    intro U hU
    have hE := ih (Nat.le_of_succ_le hj) (fun i hi ↦ hs i (hi.trans j.lt_succ_self))
    obtain ⟨hd, hd'⟩ := H.domains hj hU
    have hav := fieldAverage_eq_of_avgLoopsLtInBelow P.isLogRadius P'.isLogRadius hj
      hd.loops hd'.loops
    rw [torusOldAction_succ P.isLogRadius _ _ P.e _ P.R _ _ g β χ hj,
      torusOldAction_succ P'.isLogRadius _ _ P.e _ P.R _ _ g β χ hj, ← hav]
    have hprev := hE (P.chainRegularAbove_anti j.le_succ hU)
    obtain ⟨p, hp, hjp, hpU⟩ := hU
    obtain ⟨hg, hχ, ht⟩ := hs j j.lt_succ_self
    have hstep := torusStepFunctional_eq_of_mem_chainRegularData H hj
      (H.averages n m p hp U hpU j hj hjp) hg hχ ht hE
    exact congrArg (· - β (j + 1) * (CoreLean.action U.toConfig).re)
      (congrArg₂ (· + ·) hprev hstep)

/-- The two level functionals agree on regular data of the first chain, with the
coefficients of the preceding steps fixed ([WL] `eq:beta-definition`). -/
theorem torusLevelFunctional_eq_of_mem_chainRegularData
    (hj : j + 1 ≤ (P.chainScales n m).k)
    (hs : ∀ i ≤ j, 0 ≤ g i ∧ IsStepCutoff (χ i) (ϑ i) ∧ ϑ i ≤ θ) (β : ℕ → ℝ)
    {W : GField G ((P.chainScales n m).cellNum (j + 1))}
    (hW : W ∈ P.chainRegularData n m α (j + 1)) :
    torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj g β χ W =
      torusLevelFunctional P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v j hj g β χ W := by
  obtain ⟨hg, hχ, ht⟩ := hs j le_rfl
  exact torusStepFunctional_eq_of_mem_chainRegularData H hj hW hg hχ ht
    (torusOldAction_eq_of_mem_chainRegularAbove H (Nat.le_of_succ_le hj)
      (fun i hi ↦ hs i hi.le) β)

/-! ### Germs and moments -/

/-- Under `IsStepComparison P P' α θ`, for couplings `g_i ≥ 0` and cut-offs `χ_i` of thresholds
`ϑ_i ≤ θ`, `i ≤ n`, the step functionals of the two settings have the same germ at zero when both
are read on the first torus (Core `def:polarisation`, [WL] `eq:polarisation-coefficient`). -/
theorem stepFunctional_eventuallyEq_setting
    (hs : ∀ i ≤ n, 0 ≤ g i ∧ IsStepCutoff (χ i) (ϑ i) ∧ ϑ i ≤ θ) (β : ℕ → ℝ) (m : ℕ) :
    P.stepFunctional g β χ n m =ᶠ[𝓝 0] fun B ↦
      torusLevelFunctional P'.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
        P.e Scales.le_mT_torusChain P.R P'.K.a₀v P'.K.a₁v n (P.succ_le_k_chainScales n m)
        g β χ (GField.expChart B) := by
  filter_upwards [P.eventually_mem_chainRegularLevel_expChart m (le_refl n) H.pos]
    with B ⟨hU, hav⟩
  exact torusLevelFunctional_eq_of_mem_chainRegularData H (P.succ_le_k_chainScales n m)
    hs β ⟨_, _, hU, hav⟩

/-- Under `IsStepComparison P P' α θ`, for couplings `g_i ≥ 0` and thresholds `0 < ϑ_i ≤ θ`,
`i ≤ n`, the moments of the two settings on tori of equal size agree, for every sequence of
earlier coefficients ([WL] `eq:polarisation-coefficient`). The second functional can be read
with the block parameters of the first. -/
theorem stepMoment_eq_setting {m' : ℕ} (hm : P.e + m = P'.e + m')
    (hs : ∀ i ≤ n, 0 ≤ g i ∧ 0 < ϑ i ∧ ϑ i ≤ θ) (β : ℕ → ℝ) :
    P.stepMoment ϑ g β n m = P'.stepMoment ϑ g β n m' := by
  rw [stepMoment_eq_torusLevelFunctional hm]
  refine polarisationBeta_congr (d := 2) (stepFunctional_eventuallyEq_setting H
    (ϑ := ϑ) (g := g) (χ := stepCutoff ϑ) (n := n) ?_ β m)
  intro i hi
  obtain ⟨hg, hϑ, ht⟩ := hs i hi
  exact ⟨hg, isStepCutoff_stepCutoff hϑ, ht⟩

end Chain

/-! ### Independence of the coefficients -/

/-- For any two settings there is a common positive cut-off threshold below which
the coefficients of the first family agree through any prescribed step. This strengthens
[WL] `lem:infinite-volume`(iv), which allows dependence on the construction constants
(cf. [WL] `eq:beta-split`, Core `def:polarisation`). No limit existence is required. -/
theorem exists_stepBeta_eq [ConnectedSpace G.carrier] (P P' : ZeroCouplingSetting G L) :
    ∃ θ > (0 : ℝ), ∀ (ϑ g : ℕ → ℝ) (n : ℕ),
      (∀ i ≤ n, 0 < g i ∧ 0 < ϑ i ∧ ϑ i ≤ θ) →
      ∀ j ≤ n + 1, P.stepBeta ϑ g j = P'.stepBeta ϑ g j := by
  obtain ⟨Mc, hMc⟩ := eventually_blockRegime_iff.mp (eventually_exists_isStepComparison P')
  have he : P.e ≤ P.e + Mc := Nat.le_add_right _ _
  have hpow : Mc ≤ L ^ (P.e + Mc) :=
    (Nat.lt_pow_self P.K.one_lt_L).le.trans
      (Nat.pow_le_pow_right P.odd_L.pos (Nat.le_add_left _ _))
  obtain ⟨α, θ, hθ, H⟩ := hMc (P.withBlockExp _ he) hpow
  refine ⟨θ, hθ, fun ϑ g n hs ↦ ?_⟩
  rw [← P.stepBeta_withBlockExp _ he]
  refine stepBeta_eq_of_stepMoment_eq fun j hj b m m' hm ↦ stepMoment_eq_setting H hm ?_ b
  intro i hi
  obtain ⟨hg, ht⟩ := hs i (hi.trans hj)
  exact ⟨hg.le, ht⟩

/-- The threshold of `exists_stepBeta_eq` works for every positive history of inverse
squares, up to the last entry read by the step. This strengthens [WL]
`lem:infinite-volume`(iv) for the coefficients of `def:construction`. -/
theorem historyStepBeta_eq_of_le {P P' : ZeroCouplingSetting G L} {θ : ℝ}
    (hθ : ∀ (ϑ g : ℕ → ℝ) (n : ℕ), (∀ i ≤ n, 0 < g i ∧ 0 < ϑ i ∧ ϑ i ≤ θ) →
      ∀ j ≤ n + 1, P.stepBeta ϑ g j = P'.stepBeta ϑ g j)
    {k : ℕ} {x ϑ : ℕ → ℝ} (hx : ∀ i ≤ k, 0 < x i)
    (hϑ : ∀ i ≤ k, 0 < ϑ i ∧ ϑ i ≤ θ) :
    P.historyStepBeta ϑ k x = P'.historyStepBeta ϑ k x :=
  hθ ϑ (fun i ↦ (√(x i))⁻¹) k
    (fun i hi ↦ ⟨inv_pos.mpr (Real.sqrt_pos.mpr (hx i hi)), hϑ i hi⟩) (k + 1) le_rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
