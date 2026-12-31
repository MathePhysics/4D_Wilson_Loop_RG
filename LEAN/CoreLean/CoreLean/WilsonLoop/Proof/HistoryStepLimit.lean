module

public import CoreLean.WilsonLoop.Core.AdmissibleStepNumbers
public import CoreLean.WilsonLoop.Core.ConstructionRun
public import CoreLean.WilsonLoop.Core.StepBetaSetting
public import CoreLean.WilsonLoop.Proof.FirstFamilyCoefficients
public import CoreLean.WilsonLoop.Proof.FrameChainSetting
public import CoreLean.WilsonLoop.Proof.TubeSettingCover

/-!
# Identifying the first family's limit on the covers of a history

In [WL] `lem:infinite-volume` the limit at the current step in (iii) supplies a reference
coefficient for later steps in (i). We identify that limit with `historyStepBeta` for a
history of a tube, using the finite identity on large covers and convergence as inputs.

## Main statements

* `DensityConstants.MatchesStepMoment` records the numbers used to read a step coefficient
  as a chain moment. `ParameterConstants.TubeSetting.matchesStepMoment_ofFrame` gets them on
  every cover from the constants of one step and the frame on the base torus.
* `ParameterConstants.TubeSetting.HasFirstFamilyLimit` records the finite identity with the
  earlier coefficients and the convergence of the first moments in normalised trace units.
  Its `tendsto_stepMoment` gives convergence on the full chain.
* `ZeroCouplingSetting.exists_historyStepBeta_eq` gives a common threshold for two settings
  before the choice of history. Below it, `HasFirstFamilyLimit.eq_historyStepBeta` identifies
  the limit and `HasFirstFamilyLimit.isCoefficient_historyStepBeta` transfers the reference
  coefficient on every cover. For a single setting the comparison is reflexivity.
  `ZeroCouplingSetting.exists_isCoefficient_historyStepBeta` combines these for two settings.

## Implementation notes

The torus of cover `c` has fine side `2 L^(mT + c + k)`. The chain of step `j + 1` with
block exponent `e` has fine side `2 L^(e + m + j + 2)`. Shifting the cover index by `e + 2`
and the chain index by `mT + k - j` matches the tails for any `e`. No uniform error rate
or comparison of the block exponent with that of the base torus is needed.

The input limit is already in [WL] units, including the factor `N` converting from the
trace used by `Cover.polBeta`. The proof uses the whole first family of `eq:beta-split`.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`(i), (iii), (iv).
* Core `thm:minimiser`, `lem:average-domain`, `thm:step-density`,
  `def:reference-coefficient`, `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The numbers read by the step moment -/

/-- The numbers needed by `DensityConstants.stepCoeff_eq_stepMoment` at order `j + 1`
([WL] `lem:infinite-volume`(i), Core `thm:minimiser`). Only two of the minimiser constants
enter the comparison. -/
structure DensityConstants.MatchesStepMoment {C : CubeSystem} (d : DensityConstants C G)
    (P : ZeroCouplingSetting G C.L) (ϑ : ℕ → ℝ) (j : ℕ) : Prop where
  /-- The frame and the chain use the same log radius for Core `thm:minimiser`. -/
  r_eq : d.r = P.r
  /-- The minimal orbit is sought in the same class `𝔘(a^v_0)` (Core `thm:minimiser`). -/
  a₀v_eq : d.a₀v = P.K.a₀v
  /-- The regularity bound `a^v_1` for the data agrees (Core `thm:minimiser`). -/
  a₁v_eq : d.a₁v = P.K.a₁v
  /-- The cut-off thresholds agree through the last order read in [WL] `eq:beta-definition`. -/
  ϑ_eq : ∀ i ≤ j, (d.ϑ i).toReal = ϑ i

/-- With matching constants, the step coefficient on a dilation of a chain torus equals
the moment on that torus ([WL] `lem:infinite-volume`(i)). -/
theorem DensityConstants.MatchesStepMoment.stepCoeff_eq_stepMoment {C : CubeSystem}
    {d : DensityConstants C G} {P : ZeroCouplingSetting G C.L} {ϑ : ℕ → ℝ}
    {n m : ℕ} {hn : n + 1 ≤ C.k} (h : d.MatchesStepMoment P ϑ n)
    (hS : C.toScales.IsDilation (P.chainScales n m)) (hPe : P.e ≤ C.mT) (g β : ℕ → ℝ) :
    d.stepCoeff g β n hn = (P.stepMoment ϑ g β n m : ℂ) :=
  d.stepCoeff_eq_stepMoment P hn hS hPe h.r_eq h.a₀v_eq h.a₁v_eq h.ϑ_eq g β

/-- Step worlds with common constants and blocking factor have the same log radius.
Core `lem:average-domain` uses the radius `r_M = r / (16 L)` in the fluctuation numbers. -/
theorem StepWorld.r_eq_of_consts_eq {C C' : CubeSystem} {Φ : StepFrame C G}
    {Φ' : StepFrame C' G} {𝒲 : StepWorld Φ} {𝒲' : StepWorld Φ'}
    (hL : C.L = C'.L) (h : 𝒲.consts = 𝒲'.consts) : Φ.c.r = Φ'.c.r := by
  have hr : 𝒲.𝔫.rM = 𝒲'.𝔫.rM := congrArg (fun K ↦ K.𝔫.rM) h
  rw [𝒲.rM_eq, 𝒲'.rM_eq, avgHoloRadius, avgHoloRadius, hL] at hr
  have hpos : (0 : ℝ) < C'.L := Nat.cast_pos.mpr C'.L_pos
  exact (div_left_inj₀ (by positivity : (16 : ℝ) * C'.L ≠ 0)).mp hr

/-- A single setting built from the base frame works on the entire chain of covers at this
order ([WL] `lem:infinite-volume`(iv), Core `thm:step-density`). The common step constants
and `IsFor` are supplied by `exists_stepWorld_tori` at a fixed history. Neither agreement
of the full minimiser packages nor a choice uniform in histories is required. -/
theorem ParameterConstants.TubeSetting.matchesStepMoment_ofFrame {PC : ParameterConstants L}
    {S : PC.TubeSetting} {x : ℕ → ℝ} {j : ℕ} (hj : j < S.k)
    {Φ : ∀ c, StepFrame (S.cover c).cubeSystem G}
    {κ κ₀ E₀c cθ ch : ℝ}
    (hΦ : ∀ c, (Φ c).IsFor ((S.parameterSystem x).stepNumbers S.ref) κ κ₀ E₀c cθ ch)
    (𝒲 : ∀ c, StepWorld ((Φ c).atStep hj))
    {K : StepConsts G} (hK : ∀ c, (𝒲 c).consts = K)
    (e : ℕ) (he : (Φ 0).c.minimiser.eM₁ ≤ e) :
    ∀ c, (Φ c).c.MatchesStepMoment
      (ZeroCouplingSetting.ofFrame (C := (S.cover 0).cubeSystem) (Φ 0)
        (𝒲 0).setting.isMinimalOrbit (𝒲 0).fortyNine_le_L e he)
      (S.parameterSystem x).ϑ j := by
  intro c
  have hc := (hK c).trans (hK 0).symm
  have hr := StepWorld.r_eq_of_consts_eq (𝒲 := 𝒲 c) (𝒲' := 𝒲 0) rfl hc
  refine
    { r_eq := hr
      a₀v_eq := congrArg StepConsts.a₀v hc
      a₁v_eq := congrArg StepConsts.a₁v hc
      ϑ_eq := ?_ }
  intro i hi
  have hik := hi.trans hj.le
  rw [(hΦ c).ϑ_eq i hik]
  exact ENNReal.toReal_ofReal ((S.parameterSystem x).ϑ_pos i hik).le

/-! ### The common threshold for histories -/

/-- For [WL] `lem:infinite-volume`(iv), choose a threshold for two settings before choosing
the tube and history. The same threshold compares the earlier coefficients and the new one.
As in `exists_stepBeta_eq`, this strengthens (iv) by allowing the settings to differ. -/
theorem ZeroCouplingSetting.exists_historyStepBeta_eq [ConnectedSpace G.carrier]
    (P P' : ZeroCouplingSetting G L) :
    ∃ θ > (0 : ℝ), ∀ {PC : ParameterConstants L} {S : PC.TubeSetting} {x : ℕ → ℝ} {j : ℕ},
      S.tube.IsHistory S.K S.k x → j < S.k → (∀ i ≤ j, (S.parameterSystem x).ϑ i ≤ θ) →
      ∀ i ≤ j, P.historyStepBeta (S.parameterSystem x).ϑ i x =
        P'.historyStepBeta (S.parameterSystem x).ϑ i x := by
  obtain ⟨θ, hpos, hθ⟩ := P.exists_stepBeta_eq P'
  refine ⟨θ, hpos, ?_⟩
  intro PC S x j hx hj hle i hi
  apply historyStepBeta_eq_of_le hθ
  · exact fun k hk ↦ hx.pos (hk.trans (hi.trans hj.le))
  · intro k hk
    exact ⟨(S.parameterSystem x).ϑ_pos k (hk.trans (hi.trans hj.le)), hle k (hk.trans hi)⟩

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} (S : PC.TubeSetting)
  (Φ : ∀ c, StepFrame (S.cover c).cubeSystem G)
  (E : ∀ c i (hi : i ≤ (S.cover c).cubeSystem.k),
    RegularFamily N ((S.cover c).cubeSystem.pi i hi) ((S.cover c).cubeSystem.cells i hi))
  {j : ℕ} (hj : j < S.k) (P : ZeroCouplingSetting G L) (x : ℕ → ℝ) (b : ℝ)

/-- Inputs to the identification in [WL] `eq:beta-definition`, `lem:infinite-volume`(iii).
On each sufficiently large cover we have the finite identity with that cover's couplings
and earlier coefficients. Nothing is prescribed at `β 0` or beyond `β j`. The moments
converge to the real number `b` in the normalised trace convention. -/
structure HasFirstFamilyLimit : Prop where
  /-- On large covers the first moment equals the step coefficient ([WL] `eq:beta-definition`). -/
  finite : ∀ᶠ c in atTop, ∃ g β : ℕ → ℝ,
    (∀ i ≤ j, g i = (S.parameterSystem x).coupling i) ∧
    (∀ i < j, β (i + 1) = P.historyStepBeta (S.parameterSystem x).ϑ i x) ∧
    (Φ c).c.familyCoeff hj (E c (j + 1) hj) = (Φ c).c.stepCoeff g β j hj
  /-- The first moments on the covers converge to `b` ([WL] `lem:infinite-volume`(iii)). -/
  tendsto : Tendsto (fun c ↦ (Φ c).c.familyCoeff hj (E c (j + 1) hj)) atTop (𝓝 (b : ℂ))

variable {S Φ E hj P x b} {P' : ZeroCouplingSetting G L}

namespace HasFirstFamilyLimit

/-- Only the earlier coefficients of the setting occur in the finite identity
([WL] `lem:infinite-volume`(i)). In particular there is nothing to compare at `j = 0`. -/
theorem congr (h : S.HasFirstFamilyLimit Φ E hj P x b)
    (heq : ∀ i < j, P.historyStepBeta (S.parameterSystem x).ϑ i x =
      P'.historyStepBeta (S.parameterSystem x).ϑ i x) :
    S.HasFirstFamilyLimit Φ E hj P' x b := by
  refine ⟨?_, h.tendsto⟩
  filter_upwards [h.finite] with c hc
  obtain ⟨g, β, hg, hβ, hE⟩ := hc
  exact ⟨g, β, hg, fun i hi ↦ (hβ i hi).trans (heq i hi), hE⟩

/-! ### Identification on the chain of one setting -/

/-- On sufficiently large covers the first moment is the chain moment of the corresponding
torus ([WL] `lem:infinite-volume`(i), (iii)). The cover-dependent data may differ outside
the prefix read by the step. -/
theorem eventually_familyCoeff_eq_stepMoment (h : S.HasFirstFamilyLimit Φ E hj P x b)
    (hΦ : ∀ᶠ c in atTop, (Φ c).c.MatchesStepMoment P (S.parameterSystem x).ϑ j) :
    ∀ᶠ c in atTop, (Φ c).c.familyCoeff hj (E c (j + 1) hj) =
      (P.stepMoment (S.parameterSystem x).ϑ (S.parameterSystem x).coupling
        (P.stepBeta (S.parameterSystem x).ϑ (S.parameterSystem x).coupling) j
        (S.mT + c + S.k - P.e - j - 2) : ℂ) := by
  filter_upwards [h.finite, hΦ, eventually_ge_atTop (P.e + 2)] with c hc hnum hlarge
  obtain ⟨g, β, hg, hβ, hE⟩ := hc
  have hS : (S.cover c).cubeSystem.toScales.IsDilation
      (P.chainScales j (S.mT + c + S.k - P.e - j - 2)) := by
    refine ⟨rfl, ?_⟩
    change P.e + (S.mT + c + S.k - P.e - j - 2) + 1 + (j + 1) = S.mT + c + S.k
    omega
  have he : P.e ≤ (S.cover c).cubeSystem.mT := by
    change P.e ≤ S.mT + c
    omega
  rw [hE, (Φ c).c.stepCoeff_congr hj hg
    (β' := P.stepBeta (S.parameterSystem x).ϑ (S.parameterSystem x).coupling) hβ]
  exact hnum.stepCoeff_eq_stepMoment hS he _ _

/-- Convergence of the first moments on the covers gives convergence on the full chain
of step `j + 1` ([WL] `eq:beta-definition`, `lem:infinite-volume`(iii)). -/
theorem tendsto_stepMoment (h : S.HasFirstFamilyLimit Φ E hj P x b)
    (hΦ : ∀ᶠ c in atTop, (Φ c).c.MatchesStepMoment P (S.parameterSystem x).ϑ j) :
    Tendsto (P.stepMoment (S.parameterSystem x).ϑ (S.parameterSystem x).coupling
      (P.stepBeta (S.parameterSystem x).ϑ (S.parameterSystem x).coupling) j) atTop (𝓝 b) := by
  have hlim := h.tendsto.congr' (h.eventually_familyCoeff_eq_stepMoment hΦ)
  have hre := tendsto_ofReal_iff.mp hlim
  apply (tendsto_add_atTop_iff_nat (S.mT + S.k - j)).mp
  refine ((tendsto_add_atTop_iff_nat (P.e + 2)).mpr hre).congr' ?_
  filter_upwards with t
  have hindex : S.mT + (t + (P.e + 2)) + S.k - P.e - j - 2 =
      t + (S.mT + S.k - j) := by omega
  rw [hindex]

/-- For a setting matching the frames, the limit is the recursively defined coefficient
([WL] `eq:beta-definition`). This uses convergence, with no smallness assumption. -/
theorem eq_historyStepBeta_of_matches (h : S.HasFirstFamilyLimit Φ E hj P x b)
    (hΦ : ∀ᶠ c in atTop, (Φ c).c.MatchesStepMoment P (S.parameterSystem x).ϑ j) :
    b = P.historyStepBeta (S.parameterSystem x).ϑ j x := by
  have ht := h.tendsto_stepMoment hΦ
  exact tendsto_nhds_unique ht (P.tendsto_stepMoment_stepBeta _ _ ⟨b, ht⟩)

/-! ### Transfer to the history setting -/

variable (h : S.HasFirstFamilyLimit Φ E hj P x b)
  (hΦ : ∀ᶠ c in atTop, (Φ c).c.MatchesStepMoment P' (S.parameterSystem x).ϑ j)
  (heq : ∀ i ≤ j, P.historyStepBeta (S.parameterSystem x).ϑ i x =
    P'.historyStepBeta (S.parameterSystem x).ϑ i x)

include h hΦ heq

/-- The first limit is the history coefficient of the construction ([WL]
`eq:beta-definition`, `lem:infinite-volume`(iii), (iv)). Use
`ZeroCouplingSetting.exists_historyStepBeta_eq` for `heq` below the common threshold,
or reflexivity when the settings coincide. -/
theorem eq_historyStepBeta : b = P.historyStepBeta (S.parameterSystem x).ϑ j x := by
  have h' := h.congr (P' := P') fun i hi ↦ heq i hi.le
  exact (h'.eq_historyStepBeta_of_matches hΦ).trans (heq j le_rfl).symm

/-- The real limit supplied by Core `cor:infinite-volume-coefficient`, expressed in [WL]
units, gives the reference coefficient used in the subsequent steps on **every** cover
([WL] `lem:infinite-volume`(i), Core `def:reference-coefficient`). Only the identification
of the limit used a tail. The reference length and constants of each frame are unchanged. -/
theorem isCoefficient_historyStepBeta
    (href : ∀ c, (Φ c).IsCoefficient (E c) (Φ c).c.E₀ b (j + 1) hj) :
    ∀ c, (Φ c).IsCoefficient (E c) (Φ c).c.E₀
      (P.historyStepBeta (S.parameterSystem x).ϑ j x) (j + 1) hj := by
  rw [← h.eq_historyStepBeta hΦ heq]
  exact href

end HasFirstFamilyLimit

end ParameterConstants.TubeSetting

/-- For fixed settings `P` and `P'`, a single positive threshold `θ` works for all histories
with `ϑ i ≤ θ` through `j` and frames matching `P'` on sufficiently large covers. Given the
finite identity, the first limit in [WL] `lem:infinite-volume`(iii), when it is a reference
coefficient on each cover (Core `cor:infinite-volume-coefficient`), supplies the history
coefficient required on every cover in (i).

When `matchesStepMoment_ofFrame` supplies the match, `P' = ofFrame (Φ 0) …` depends on the
base frame. Thus `θ` may depend on the history through that frame. Meeting the bound uniformly
over histories remains open (#96 X5′/X8). -/
theorem ZeroCouplingSetting.exists_isCoefficient_historyStepBeta [ConnectedSpace G.carrier]
    (P P' : ZeroCouplingSetting G L) :
    ∃ θ > (0 : ℝ), ∀ {PC : ParameterConstants L} {S : PC.TubeSetting} {x : ℕ → ℝ} {j : ℕ},
      S.tube.IsHistory S.K S.k x → ∀ hj : j < S.k, (∀ i ≤ j, (S.parameterSystem x).ϑ i ≤ θ) →
      ∀ {Φ : ∀ c, StepFrame (S.cover c).cubeSystem G}
        {E : ∀ c i (hi : i ≤ (S.cover c).cubeSystem.k),
          RegularFamily N ((S.cover c).cubeSystem.pi i hi) ((S.cover c).cubeSystem.cells i hi)}
        {b : ℝ}, (∀ᶠ c in atTop, (Φ c).c.MatchesStepMoment P' (S.parameterSystem x).ϑ j) →
        S.HasFirstFamilyLimit Φ E hj P x b →
        (∀ c, (Φ c).IsCoefficient (E c) (Φ c).c.E₀ b (j + 1) hj) →
        ∀ c, (Φ c).IsCoefficient (E c) (Φ c).c.E₀
          (P.historyStepBeta (S.parameterSystem x).ϑ j x) (j + 1) hj := by
  obtain ⟨θ, hpos, hθ⟩ := P.exists_historyStepBeta_eq P'
  refine ⟨θ, hpos, ?_⟩
  intro PC S x j hx hj hle Φ E b hΦ h
  exact h.isCoefficient_historyStepBeta hΦ (hθ hx hj hle)

end CoreLean.WilsonLoop
