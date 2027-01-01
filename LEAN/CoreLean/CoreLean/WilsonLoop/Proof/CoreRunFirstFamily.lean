module

public import CoreLean.WilsonLoop.Core.LevelFluctuationStep
public import CoreLean.WilsonLoop.Core.StepDataMonoClass
public import CoreLean.WilsonLoop.Core.StepFrameSeq
public import CoreLean.WilsonLoop.Core.StepWorld
public import CoreLean.WilsonLoop.Proof.FrameChainSetting

/-!
# The new terms of a torus step on a level of the chain

The first family of a frame (Core `thm:step-density`(ii)) is built from the new terms
`X₀.newE` of its step of `thm:small-field-step`. Here we prove the level identity
(`ZeroCouplingSetting.IsStepFamilyOn`, Core `eq:step-torus-identity`, [WL]
`lem:zero-coupling-family`) for **these new terms** on regular minimal configurations,
given `IsOldFamiliesOn`. The thresholds precede the step. Applying the result requires the
frame's setting in the regime and `(5/3)ϑ_n ≤ ε`. Passing to the real part in
the frame's family `𝒯.E` is a separate argument.

## Main definitions

* `StepWorld.HasStepData`, `StepWorld.Torus.IsTrivialFull`: the facts on a world and on the torus
  of its step which the level identity uses. Every world and every torus step has them
  (`StepWorld.hasStepData`, `TorusStep.isTrivialFull`).
* `TorusStep.IsLevelStepFamilyAt`: the new family of a torus step gives the step functional of its
  levels in a setting `P`, for the thresholds `ρ` and `ε`.
* `TorusStep.HasLevelStepFamilies` gives this property in `ZeroCouplingSetting.blockRegime`,
  with thresholds chosen before the step, for all torus steps at given numbers.
* `StepFrame.IsFirstStepFamily`: the family `𝐄^{(n+1)}` is the first family of a step of `ϱ_n`
  on the torus (Core `thm:step-density`(ii), first family; the first clause of upstream's
  proposal X2 of `MathePhysics/4D_Wilson_Loop_RG#96`).

## Main statements

* `StepWorld.exists_fluctStep`: a step exists at the thresholds of the world.
* `TorusStep.stepTheorem`: a torus step with trivial data has the conclusions of
  `thm:small-field-step` (from the potentials of its `StepWorld`).
* `TorusStep.exists_fluctStep_withD`: the step at other data with the same cut-off exists.
* `TorusStep.hasLevelStepFamilies`: **the new families of the torus steps give the step
  functionals of their levels** on the regular minimal configurations, uniformly in the step.
* `StepWorld.HasStepData.hasLevelStepFamilies`: the same at the numbers of a world.
* `StepFrame.IsFirstStepFamily.exists_hasLevelStepFamilies`: the same for the step of the family
  of `IsFirstStepFamily`.

## Implementation notes

* **Trivial data on the whole torus.**  Two facts on the torus of a step are used: `ε₁ = 0` for
  `thm:small-field-step` (`TorusStep.stepTheorem`), and `Ω_D = 𝕋` for the Gaussian integral of the
  step at other data (`ZeroCouplingSetting.exists_levelPrefactor`).  A `StepWorld.Torus` need not
  have them; a `TorusStep` does.  The steps at the regular configurations use that the data of
  steps exist (`StepDataExist`) and that `c_loc > 0`, which every world has.
* **The order of the thresholds.**  The regularity threshold `ρ₀` and the cut-off threshold `ε`
  depend on the setting `P`, on `ρ` and on the radius `r_M` only, and are chosen before the step
  (`HasLevelStepFamilies`).  For a fixed step, `IsLevelStepFamilyAt P ρ ε` says something only when
  the threshold `(5/3)ϑ_n` of its cut-off is at most `ε`. Applying this to a fixed frame requires
  this bound and a setting meeting the block bound of `ZeroCouplingSetting.blockRegime`
  (`MathePhysics/4D_Wilson_Loop_RG#96`).

## References

* Core `thm:step-density`(ii), `thm:small-field-step`(iii), `eq:step-torus-identity`.
* [WL] `lem:zero-coupling-family`, `lem:infinite-volume`.
-/

@[expose] public section

open Set Filter MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedUnit RetainedVariational
  RetainedSmallField WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- **Data of a step on an equal sequence** with the whole torus as support: data of a step on `S`
are data of a step on `S' = S`, with the same constant and configuration. -/
theorem StepData.exists_of_eq {hG : G.LieInput} {S S' : SeqDom} (e : S' = S)
    {W : Set (Site (SequenceAverages.N0 S'))} (hW : W = univ) {aV0 aV1 B₃ εBF : ℝ}
    (D : StepData hG S aV0 aV1 B₃ εBF) {k : ℕ} {U : Config N k} (hk : k = SequenceAverages.N0 S)
    (hU : D.U = U.cast hk) :
    ∃ D' : StepData hG S' aV0 aV1 B₃ εBF W, D'.ε₁ = D.ε₁ ∧
      D'.U = U.cast (hk.trans (congrArg SequenceAverages.N0 e.symm)) := by
  subst e hW
  exact ⟨D, rfl, hU⟩

namespace StepWorld

variable {C : CubeSystem} {Φ : StepFrame C G} (𝒲 : StepWorld Φ)

/-- **The facts of a world which the steps at regular configurations use** (Core
`thm:small-field-step`): the data of steps exist at the numbers of the world, with the Lie input
of the compact group and the blocking factor of the cubes (`StepDataExist`), and `c_loc > 0`.
Every world has them (`StepWorld.hasStepData`). -/
structure HasStepData : Prop where
  /-- The data of steps exist at the numbers of the world. -/
  stepDataExist : StepDataExist G.lieInput_of_compactSpace C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF
  /-- The constant of the localisation is positive. -/
  cloc_pos : 0 < 𝒲.cloc

variable {𝒲} {n : ℕ}

/-- **The data of the step of a torus are trivial and its domain of cells is the torus** (Core
`thm:step-density`(ii)): `ε₁ = 0` and `Ω_D = 𝕋`. The torus of a `TorusStep` has both
(`TorusStep.isTrivialFull`). -/
structure Torus.IsTrivialFull (𝒯 : 𝒲.Torus n) : Prop where
  /-- The data of the step are trivial. -/
  ε₁_eq_zero : 𝒯.ε₁ = 0
  /-- The domain of cells of the step is the whole torus. -/
  ΩD_eq_univ : 𝒯.ΩD = univ

variable (𝒲)

/-- **A step exists at the thresholds of the world** (Core `thm:small-field-step`, every setting
with a region has a step): at a geometry of the world with the couplings `g_n` of the frame, for
every cut-off of the threshold `(5/3)ϑ_n`.  The two conditions on the threshold in
`LAFamily.IsStepFamily` are those of the world (`thr_c11`, `thr_exp`). -/
theorem exists_fluctStep (hk : n < C.k)
    (𝒢 : StepGeometry Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n
      C.eM)
    (𝒞 : StepCouplings Φ.ref 𝒢 Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁) (hbg : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U)
    (hΛ : IsInner 𝒢.S n 𝒢.Λ) (hbs : 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ) (hg : 𝒞.g = Φ.s.g n)
    (cut : StepCut (Bd 𝒢.S n) (5 / 3 * Φ.s.ϑ n)) :
    ∃ X : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒢 𝒞, X.cut = cut := by
  have hL : (𝒲.R₀.L : ℝ) = C.L := congrArg Nat.cast 𝒲.L_eq.symm
  have hκ : 0 ≤ Φ.c.κ := 𝒲.κ_nonneg
  have hc : 0 < PolymerGrid.c7 := PolymerGrid.c7_pos
  refine (𝒲.steps n _ (𝒲.thr_pos n hk) (𝒲.thr_le n hk)).1 𝒢 𝒞 hbg hΛ hbs cut ?_ ?_
  · rw [hL]
    have h3 : PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) ≤
        PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * Φ.c.κ)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hκ])) hc.le
    have h4 : 0 < PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ)) := mul_pos hc (Real.exp_pos _)
    linarith only [𝒲.thr_c11 n hk, h3, h4]
  · rw [hL, hg]
    exact 𝒲.thr_exp n hk

end StepWorld

namespace TorusStep

variable {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
  {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc : DensityCouplings N C}
  (𝒯 : TorusStep 𝒲 hk Rf Dc)

/-- **The sequence of a step over a torus sequence is a level sequence** (Core `def:sequence`): if
the frame's sequence is the torus sequence of the scale `n + 1`, and the scales of the frame are
those of the chain `n'`, `m` of a setting `P` with the frame's block exponent and separation, then
the sequence of the step is the level sequence of the order `n`
(`CubeSystem.toSeqDom_torus_eq_levelSeqDom`). -/
theorem geo_S_eq_levelSeqDom (hD : Φ.D₀ = .torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)
    {L : ℕ} (P : ZeroCouplingSetting G L) {n' m : ℕ} (hL : C.L = L) (hkn : C.k = n' + 1)
    (hm : C.mT = P.e + m + 1) (he : C.eM = P.e) (hR : Φ.R₁ = P.R) (hn : n ≤ n') :
    𝒯.geo.S = P.levelSeqDom n' m n hn := by
  rw [StepWorld.Torus.geo_S, hD]
  exact C.toSeqDom_torus_eq_levelSeqDom P hL hkn hm he hR hk hn

/-- **A torus step with trivial data has the conclusions of `thm:small-field-step`** (Core
`thm:small-field-step`, for the potentials of the `StepWorld`): its first step `X₀` is a step on the
torus with full old terms and a cut-off which does not depend on the bond, so (i)–(vi) hold when
its data have `ε₁ = 0` (`StepWorld.steps`). -/
theorem stepTheorem (h : 𝒯.ε₁ = 0) : StepTheorem 𝒯.X₀ (𝒲.pot hk) :=
  ((𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)).2 𝒯.geo 𝒯.𝒞₀ 𝒯.X₀ 𝒯.full₀
    𝒯.isTorus rfl h ⟨_, fun b ↦ funext (𝒯.cut₀ b)⟩).2.1

/-- **The step of the first family at other data** (Core `thm:small-field-step`, every setting is a
step): for data `D` of a step on the sequence of `𝒯` with `B₃ ε₁ ≤ c_loc`, there is a step with
the couplings and the old terms of `X₀` and its cut-off (`StepWorld.exists_fluctStep`). -/
theorem exists_fluctStep_withD
    (D : StepData Φ.c.hG 𝒯.geo.S Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒯.geo.W)
    (h : 𝒲.B₃ * D.ε₁ ≤ 𝒲.cloc) :
    ∃ Y : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) (𝒯.geo.withD D h) (𝒯.𝒞₀.withD D h),
      Y.cut = 𝒯.X₀.cut :=
  𝒲.exists_fluctStep hk (𝒯.geo.withD D h) (𝒯.𝒞₀.withD D h) (bgArgs_of_isFull _ 𝒯.full₀ _)
    (by rw [𝒯.isTorus.Λ]; exact isInner_univ (𝒯.isTorus.Ω _ le_rfl))
    (by rw [𝒯.isTorus.Λ, bStarΛ_univ]; exact 𝒯.isTorus.bs) 𝒯.g₀ 𝒯.X₀.cut

/-- The first step has the data of the level (Core `thm:step-density`(ii),
`thm:small-field-step`(iii)) when the coupling, cut-off and old families are those of the run.
The order-zero coefficient and orders after `n` are unrestricted. -/
theorem isLevelStep {L : ℕ} {P : ZeroCouplingSetting G L} {n' m : ℕ} {hn : n ≤ n'}
    (eS : Φ.D₀.toSeqDom = P.levelSeqDom n' m n hn)
    {T : Fin n → TermFamily (N := N) (P.levelSeqDom n' m n hn)}
    (hΩ : 𝒯.ΩD = univ) {g t : ℝ} {χ : ℝ → ℝ} (hg : g = Φ.s.g n)
    (ht : t = 5 / 3 * Φ.s.ϑ n) (hχ : ∀ s, χ s = if s < Φ.s.ϑ n then 1 else 0)
    (hT : ∀ i : Fin n, regularTermFamily Φ.D₀ Dc.E (i + 1) = eS.symm ▸ T i) :
    P.IsLevelStepData 𝒯.X₀ eS g Dc.β χ t T 𝒲.𝔫.rM where
  region := 𝒯.isTorus.Λ
  domain := hΩ
  torus := 𝒯.isTorus.OD
  coupling := 𝒯.g₀.trans hg.symm
  coeff i := 𝒯.β₀ _ (Nat.succ_pos _) i.isLt
  terms i := (𝒯.T₀ _ (Nat.succ_pos _) i.isLt).trans (hT i)
  radius := rfl
  threshold := ht.symm
  cutoff b := funext fun s ↦ (𝒯.cut₀ b s).trans (hχ s).symm

/-- **The new family of a torus step gives the step functional of a level** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`; [WL] `lem:zero-coupling-family`), for the
setting `P`, the regularity threshold `ρ` and the cut-off threshold `ε`.  Let `g`, `β`, `χ`, `t` be
couplings, coefficients, cut-offs and thresholds `t_i ≤ ε` which are those of the step at the
order `n` (`g_n`, the cut-off `1[s < ϑ_n]` with the threshold `(5/3)ϑ_n`, `β_{i+1}` for `i < n`),
and let the level sequence of the order `n` on the torus `𝕋_m` of the chain of `P` be the step's
sequence (`eS`; `geo_S_eq_levelSeqDom`).  If the old families of the step are old families `T` on
this torus (`IsOldFamiliesOn`), then its new family `X₀.newE`, read on the level, gives the step
functional of the level on the regular minimal configurations (`IsStepFamilyOn`), with the constant
`exp(-levelZeroConstant)`.

The hypotheses on `t` can hold only if `(5/3)ϑ_n ≤ ε`; for a smaller `ε` the statement is empty. -/
def IsLevelStepFamilyAt {L : ℕ} (P : ZeroCouplingSetting G L) (ρ ε : ℝ) : Prop :=
  ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
    (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) →
    ∀ {n' m : ℕ} (hn : n ≤ n') (eS : 𝒯.geo.S = P.levelSeqDom n' m n hn)
      {T : Fin n → TermFamily (N := N) (P.levelSeqDom n' m n hn)},
      P.IsOldFamiliesOn (j := ⟨n, Nat.lt_succ_of_le hn⟩) ρ g β χ T →
      P.IsLevelStepData 𝒯.X₀ eS (g n) β (χ n) (t n) T 𝒲.𝔫.rM 𝒯.ΩD →
      ∀ E : TermFamily (N := N) (P.levelSeqDom n' m n hn),
        eS.symm ▸ E = 𝒯.X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq →
        P.IsStepFamilyOn g β χ (P.regularLevelSets ρ ⟨n, Nat.lt_succ_of_le hn⟩ m) E
          (Complex.exp (-(P.levelZeroConstant n' m n hn 𝒲.𝔫.F.γr : ℂ)))

variable (G) in
/-- **The new families of the torus steps at given numbers give the step functionals of their
levels, uniformly** (Core `thm:small-field-step`(iii), `eq:step-torus-identity`; [WL]
`lem:zero-coupling-family`). In `ZeroCouplingSetting.blockRegime` there is `ρ₀ > 0` such that for
every `0 < ρ ≤ ρ₀` and every radius `r_M > 0` there is a cut-off threshold `ε > 0` such that every
torus step with trivial data and the torus as its domain of cells (`IsTrivialFull`), over a world
with the numbers `a^v_0`, `a^v_1`, `B₃`, `ε_BF`, the radius `r_M` and `2 B₃ ρ ≤ c_loc`, satisfies
`IsLevelStepFamilyAt P ρ ε`. The thresholds are chosen before the step. Its cut-off must meet
`(5/3)ϑ_n ≤ ε` for the identity to apply. -/
def HasLevelStepFamilies (L : ℕ) (aV0 aV1 B₃ εBF : ℝ) : Prop :=
  ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {C : CubeSystem} {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k}
        {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc : DensityCouplings N C}
        (𝒯 : TorusStep 𝒲 hk Rf Dc), Φ.c.a₀v = aV0 → Φ.c.a₁v = aV1 → 𝒲.B₃ = B₃ → 𝒲.εBF = εBF →
        𝒲.𝔫.rM = rM → 2 * B₃ * ρ ≤ 𝒲.cloc → 𝒯.IsTrivialFull → 𝒯.IsLevelStepFamilyAt P ρ ε

/-- **The new families of the torus steps give the step functionals of their levels, uniformly**
(`HasLevelStepFamilies`; Core `thm:small-field-step`(iii), [WL] `lem:zero-coupling-family`), when
the data of steps exist at the numbers. At a regular configuration `U` the lemma
`eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime` supplies step data.
Use `exists_fluctStep_withD` to keep the cut-off of `X₀`. The identity (iii) of the step at
these data is the level identity by `eventually_levelFluctuationStep_of_stepTheorem`
and `stepTheorem` for `X₀`. -/
theorem hasLevelStepFamilies [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] {L : ℕ} {aV0 aV1 B₃ εBF : ℝ}
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    HasLevelStepFamilies G L aV0 aV1 B₃ εBF := by
  filter_upwards [ZeroCouplingSetting.eventually_levelFluctuationStep_of_stepTheorem hData hB₃,
    ZeroCouplingSetting.eventually_exists_stepData_of_mem_chainRegularLevel_blockRegime hData hB₃]
    with P ⟨ρ₁, hρ₁, H⟩ ⟨c, hc, hD⟩
  refine ⟨min ρ₁ (c / 2), lt_min hρ₁ (half_pos hc), fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  obtain ⟨ε, hε, H⟩ := H ρ hρ (hρ₀.trans (min_le_left _ _)) rM hrM
  refine ⟨ε, hε, @fun C Φ 𝒲 n hk Rf Dc 𝒯 ↦ ?_⟩
  rintro rfl rfl rfl rfl rfl hcloc h𝒯 g β χ t hg hχ n' m hn eS T hT hX E he U hU
  -- data of a step with the configuration `U`, on the sequence of the step
  obtain ⟨D₀, -, hDε, hDU⟩ := hD ρ (2 * ρ) hρ.le le_rfl
    (by linarith only [hρ₀.trans (min_le_right _ _)]) n' m n hn U hU
  obtain ⟨D, hDε', hDU'⟩ := StepData.exists_of_eq eS 𝒯.isTorus.W_eq D₀ _ hDU
  have hDc : 𝒲.B₃ * D.ε₁ ≤ 𝒲.cloc := by rwa [hDε', hDε, ← mul_assoc, mul_comm _ (2 : ℝ)]
  obtain ⟨Y, hY⟩ := 𝒯.exists_fluctStep_withD D hDc
  have hfull : P.IsLevelStepData 𝒯.X₀ eS (g n) β (χ n) (t n) T 𝒲.𝔫.rM :=
    h𝒯.ΩD_eq_univ ▸ hX
  exact ((H g β χ t hg hχ hT U hU 𝒯.X₀ (𝒲.pot hk) eS hfull E he D hDc Y hY hDU' _ rfl).2
    (𝒯.stepTheorem h𝒯.ε₁_eq_zero)).step

end TorusStep

/-- **The level identity at the numbers of a world** (`TorusStep.hasLevelStepFamilies`; Core
`thm:small-field-step`(iii), `eq:step-torus-identity`): the group of a world is connected and
simple, so its Lie algebra is not trivial. -/
theorem StepWorld.HasStepData.hasLevelStepFamilies {C : CubeSystem} {Φ : StepFrame C G}
    {𝒲 : StepWorld Φ} (h : 𝒲.HasStepData) :
    TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF :=
  have : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 𝒲.connected
  have := 𝒲.simple.nontrivial_lieSpace G.lieInput_of_compactSpace
  TorusStep.hasLevelStepFamilies h.stepDataExist (Φ.c.minimiser.one_le_B₃.trans 𝒲.minB₃)

namespace StepFrame

variable {C : CubeSystem} (Φ : StepFrame C G) {n : ℕ} (hk : n < C.k)
  (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n)

/-- **The first family of the step of a density on a frame** (Core `thm:step-density`(ii), its first
family; the first clause of upstream's proposal X2 of `MathePhysics/4D_Wilson_Loop_RG#96`): `E` is
the first family `𝒯.E` of a step `𝒯` of `ϱ_n` on the torus, over a world of the frame whose
sequence is the torus sequence of the scale `n + 1`, where the data of steps exist
(`StepWorld.HasStepData`), with trivial data and the torus as its domain of cells
(`StepWorld.Torus.IsTrivialFull`). -/
def IsFirstStepFamily (E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)) : Prop :=
  ∃ (𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)))
    (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings), 𝒲.HasStepData ∧ 𝒯.IsTrivialFull ∧ E = 𝒯.E

variable {Φ hk Rf ϱ}

/-- **The first family of the step of a density is the first family of a step whose new family gives
the step functionals of its levels** (Core `thm:step-density`(ii), `thm:small-field-step`(iii);
[WL] `lem:zero-coupling-family`): the torus steps at the numbers of its world have
`TorusStep.HasLevelStepFamilies` (`StepWorld.HasStepData.hasLevelStepFamilies`), and `c_loc > 0`,
so that `2 B₃ ρ ≤ c_loc` for small `ρ`. -/
theorem IsFirstStepFamily.exists_hasLevelStepFamilies
    {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    (h : Φ.IsFirstStepFamily hk Rf ϱ E) :
    ∃ (𝒲 : StepWorld (Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (n + 1) hk)))
      (𝒯 : TorusStep 𝒲 hk Rf ϱ.couplings), 0 < 𝒲.cloc ∧ 𝒯.IsTrivialFull ∧ E = 𝒯.E ∧
      TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF := by
  obtain ⟨𝒲, 𝒯, h𝒲, h𝒯, rfl⟩ := h
  exact ⟨𝒲, 𝒯, h𝒲.cloc_pos, h𝒯, rfl, h𝒲.hasLevelStepFamilies⟩

end StepFrame

end CoreLean.WilsonLoop
