module

public import CoreLean.WilsonLoop.Core.TorusFamilyRegular
public import CoreLean.WilsonLoop.Core.TorusFunctionalReparam
public import CoreLean.WilsonLoop.Proof.CoreRunFirstFamily
public import CoreLean.WilsonLoop.Proof.FramePolarisation

/-!
# The total and the coefficient of the first family on one torus

Core `thm:step-density`(ii) takes the real part of the new terms of the torus step.
At real minimal configurations, taking norms in `eq:step-torus-identity` determines this
total exactly. The additive constant from [WL] `lem:zero-coupling-family` disappears
under polarisation (Core `def:polarisation`, [WL] `eq:beta-split`, `eq:beta-definition`).

## Main definitions

* `TorusStep.HasLevelStepFamilies.blockThreshold`, `.regularity` and `.cutoff` are the block,
  regularity and cut-off thresholds.
* `StepFrame.torusFrame` equips the frame with the sequence on the full torus.
* `StepWorld.IsLevelSetting` matches the run to the level at the given world's numbers.
* `StepFrame.HasOldLevelFamilies` identifies the earlier families on that level.

## Main statements

* `ZeroCouplingSetting.IsStepFamilyOn.re_levelTotal_eq` takes the real logarithm.
* `TorusStep.familyTotal_eq` reads the real part of the level total on the frame.
* `StepFrame.IsFirstStepFamily.torusTotal_eq` and `familyCoeff_eq_stepCoeff` give the
  first-family clause of `Density.IsStepFamilies` and its coefficient.

## Implementation notes

The thresholds are chosen before the step. The nonnegative fluctuation integral is
positive because the exponential is nonzero, so the real logarithm applies.

## References

Core `thm:small-field-step`(iii), `thm:step-density`(ii) and [WL] `lem:zero-coupling-family`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom RetainedSmallField RetainedVariational WalkFamilies GaugeGroup

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n m j : ℕ}

section Level

variable {P : ZeroCouplingSetting G L}

namespace ZeroCouplingSetting.IsStepFamilyOn

variable {hj : j ≤ n} {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
  {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {ρ d t : ℝ}

/-- Real logarithm of Core `eq:step-torus-identity` at a regular minimal configuration.
Nonnegativity of the integrand and the nonzero exponential give strict positivity. -/
theorem re_levelTotal_eq
    (h : P.IsStepFamilyOn g β χ (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
      E (Complex.exp (-(d : ℂ))))
    (hg : 0 ≤ g j) (hχ : IsStepCutoff (χ j) t)
    {U : GField G (P.chainScales n m).size}
    (hU : U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) :
    (P.levelTotal n m j hj E U.toConfig).re =
      Real.log (P.levelNormalisation n m j hj U.toConfig) +
        Real.log (P.levelFluctIntegral g β χ n m j hj
          (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
            (Nat.succ_le_succ hj) U)) - d := by
  have hI : 0 ≤ P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U) :=
    integral_nonneg (fluctIntegrand_nonneg hχ hg _)
  have he := congrArg (‖·‖) (h U hU)
  rw [Complex.norm_exp, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hI, Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_re] at he
  have hp := pos_of_mul_pos_right ((Real.exp_pos _).trans_eq he) (Real.exp_pos _).le
  have hl := congrArg Real.log he
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hl
  linarith only [hl]

/-- The real total on equal scales has the germ of the torus functional, up to the
normalisation constant ([WL] `lem:zero-coupling-family`). The coordinates of the minimiser
and of the functional may use a different block exponent and separation. -/
theorem eventually_re_eq
    (h : P.IsStepFamilyOn g β χ (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
      E (Complex.exp (-(d : ℂ))))
    (hρ : 0 < ρ) (hg : 0 ≤ g j) (hχ : IsStepCutoff (χ j) t)
    {S : Scales} (hS : S = P.chainScales n m) {r : ℝ} (hr : G.IsLogRadius r) (hr' : r = P.r)
    {e : ℕ} (he : e ≤ S.mT) (R : ℕ) [NeZero R] (hk : j + 1 ≤ S.k) :
    ∀ᶠ B in 𝓝 0, (P.levelTotal n m j hj E
        ((torusMovedMinimiser hr G.lieInput_of_compactSpace S e he R
          P.K.a₀v P.K.a₁v j hk B).cast (congrArg Scales.size hS))).re =
        torusLevelFunctional hr G.lieInput_of_compactSpace S e he R P.K.a₀v P.K.a₁v
          j hk g β χ (GField.expChart B) - d := by
  subst S r
  filter_upwards [P.eventually_mem_chainRegularLevel_expChart m hj hρ] with B hB
  rw [← toConfig_torusBackground_expChart,
    torusBackground_congr_params _ _ _ he Scales.le_mT_torusChain (R' := P.R),
    torusLevelFunctional_congr_params _ _ _ he Scales.le_mT_torusChain (R' := P.R)]
  have ht := h.re_levelTotal_eq hg hχ hB.1
  rw [hB.2] at ht
  exact ht

end ZeroCouplingSetting.IsStepFamilyOn

/-- The sum of the regular family on the frame is the level total under transport along
the sequence equality (Core `eq:regular-sum`). -/
theorem ZeroCouplingSetting.levelTotal_eq_sum_regularFamilyOf {R : ℕ} [NeZero R]
    {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {hj : j ≤ n} (hk : j + 1 ≤ C.k)
    (hS : C.toScales = P.chainScales n m) (eS : D.toSeqDom = P.levelSeqDom n m j hj)
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj))
    (U : Config N C.size) :
    P.levelTotal n m j hj E (U.cast (congrArg Scales.size hS)) =
      ∑ z, (regularFamilyOf D hk (eS.symm ▸ E)).sumIn (C.spacing 0) G.lieInput_of_compactSpace
        Finset.univ U z := by
  rw [← finsum_regularSumAt_eq_sumIn hk]
  exact P.levelTotal_eq_finsum_of_eq eS E _ (Config.cast_cast _ _ _).symm

end Level

namespace TorusStep.HasLevelStepFamilies

variable {a₀ a₁ B₃ εBF : ℝ} (H : HasLevelStepFamilies G L a₀ a₁ B₃ εBF)

/-- Block threshold in the uniform form of Core `eq:step-torus-identity`. -/
def blockThreshold : ℕ :=
  (ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose

/-- Regularity threshold at an admitted setting, before the step is specified. -/
def regularity (P : ZeroCouplingSetting G L) (hM : H.blockThreshold ≤ L ^ P.e) : ℝ :=
  ((ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose_spec P hM).choose

/-- The cut-off bound in Core `thm:small-field-step`(iii), uniform over the steps with
the given numbers. Its arguments do not include a frame or a cut-off. -/
def cutoff (P : ZeroCouplingSetting G L) (hM : H.blockThreshold ≤ L ^ P.e)
    (ρ : ℝ) (hρ : 0 < ρ) (hle : ρ ≤ H.regularity P hM) (rM : ℝ) (hrM : 0 < rM) : ℝ :=
  (((ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose_spec P hM).choose_spec.2
    ρ hρ hle rM hrM).choose

variable (P : ZeroCouplingSetting G L) (hM : H.blockThreshold ≤ L ^ P.e)
  (ρ : ℝ) (hρ : 0 < ρ) (hle : ρ ≤ H.regularity P hM) (rM : ℝ) (hrM : 0 < rM)

/-- The regularity threshold in Core `eq:step-torus-identity` is positive. -/
theorem regularity_pos : 0 < H.regularity P hM :=
  ((ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose_spec P hM).choose_spec.1

/-- The uniform cut-off threshold in Core `thm:small-field-step`(iii) is positive. -/
theorem cutoff_pos : 0 < H.cutoff P hM ρ hρ hle rM hrM :=
  (((ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose_spec P hM).choose_spec.2
    ρ hρ hle rM hrM).choose_spec.1

/-- Every full torus step at these numbers satisfies Core `eq:step-torus-identity`
at the chosen cut-off threshold. -/
theorem isLevelStepFamilyAt_cutoff {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {hk : j < C.k}
    {Rf : ∀ i (hi : i ≤ C.k), RTermFamily N (C.pi i hi)} {Dc : DensityCouplings N C}
    (𝒯 : TorusStep 𝒲 hk Rf Dc) (ha₀ : Φ.c.a₀v = a₀) (ha₁ : Φ.c.a₁v = a₁)
    (hB : 𝒲.B₃ = B₃) (hε : 𝒲.εBF = εBF) (hr : 𝒲.𝔫.rM = rM)
    (hloc : 2 * B₃ * ρ ≤ 𝒲.cloc) (h𝒯 : 𝒯.IsTrivialFull) :
    𝒯.IsLevelStepFamilyAt P ρ (H.cutoff P hM ρ hρ hle rM hrM) :=
  (((ZeroCouplingSetting.eventually_blockRegime_iff.mp H).choose_spec P hM).choose_spec.2
    ρ hρ hle rM hrM).choose_spec.2 𝒯 ha₀ ha₁ hB hε hr hloc h𝒯

end TorusStep.HasLevelStepFamilies

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {hk : j < C.k}
  {Rf : ∀ i (hi : i ≤ C.k), RTermFamily N (C.pi i hi)} {Dc : DensityCouplings N C}
  {ρ : ℝ} {g ϑ : ℕ → ℝ} {hj : j ≤ n}

namespace StepWorld

/-- The coordinate radius in Core `thm:small-field-step` is positive. -/
theorem rM_pos (𝒲 : StepWorld Φ) : 0 < 𝒲.𝔫.rM := by
  rw [𝒲.rM_eq]
  have := C.L_pos
  exact div_pos Φ.c.hr.pos (by positivity)

/-- The setting of a frame for Core `thm:step-density`(ii), [WL] `eq:beta-definition`.
The frame construction (MathePhysics/4D_Wilson_Loop_RG#96 X5′, X8) must supply the minimiser
numbers as in `ZeroCouplingSetting.ofFrame`, with the block exponent and separation of the
actual sequence.
The smallness conditions compare the run with the thresholds of `H`, chosen before the step.
The positive sequences may be extended constantly after `j`. -/
structure IsLevelSetting (𝒲 : StepWorld Φ) (hk : j < C.k) (Dc : DensityCouplings N C)
    (P : ZeroCouplingSetting G C.L) (m : ℕ) (hj : j ≤ n)
    (H : TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF)
    (ρ : ℝ) (g ϑ : ℕ → ℝ) : Prop where
  /-- Depth of the chain. -/
  depth : C.k = n + 1
  /-- Side of this torus. -/
  side : C.mT = P.e + m + 1
  /-- Block exponent in the sequence of domains. -/
  block : C.eM = P.e
  /-- Separation in the sequence of domains. -/
  separation : Φ.R₁ = P.R
  /-- Log radius of the minimiser. -/
  logRadius : Φ.c.r = P.r
  /-- First minimiser radius. -/
  inner : Φ.c.a₀v = P.K.a₀v
  /-- Second minimiser radius. -/
  outer : Φ.c.a₁v = P.K.a₁v
  /-- The setting lies in the regime of the uniform theorem. -/
  large : H.blockThreshold ≤ C.L ^ P.e
  /-- The regular neighbourhood has positive radius. -/
  pos : 0 < ρ
  /-- The regularity threshold of the level comparison. -/
  regular : ρ ≤ H.regularity P large
  /-- The regular data lie in the domain of localisation. -/
  localise : 2 * 𝒲.B₃ * ρ ≤ 𝒲.cloc
  /-- Couplings of the run through this order. -/
  positive : ∀ i, 0 < g i
  /-- Couplings match the density on the prefix. -/
  coupling : ∀ i ≤ j, Dc.coupling i = g i
  /-- The current coupling is the one used by the step. -/
  current : g j = Φ.s.g j
  /-- The thresholds of the density and the frame agree on the step. -/
  sharp : ∀ i ≤ j, (Φ.c.ϑ i).toReal = ϑ i
  /-- The current cut-off is the one used by the step. -/
  threshold : ϑ j = Φ.s.ϑ j
  /-- Only the current step needs the enlarged threshold of the potentials. -/
  small : ∀ i, 0 < ϑ i ∧
    (if i = j then 5 / 3 * ϑ i else ϑ i) ≤ H.cutoff P large ρ pos regular 𝒲.𝔫.rM 𝒲.rM_pos

end StepWorld

variable {P : ZeroCouplingSetting G C.L}
  {H : TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF}

/-- Induction hypothesis on the old families (Core `thm:step-density`(ii), [WL]
`lem:zero-coupling-family`). The run induction supplies the earlier identities and gauge
invariance on this torus, with the coefficients of the density. At order zero both clauses
are empty. -/
structure StepFrame.HasOldLevelFamilies (Φ : StepFrame C G) (Dc : DensityCouplings N C)
    (P : ZeroCouplingSetting G C.L) (m : ℕ) (hj : j ≤ n)
    (eS : Φ.D₀.toSeqDom = P.levelSeqDom n m j hj)
    (ρ : ℝ) (g ϑ : ℕ → ℝ) (T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)) :
    Prop where
  /-- These are precisely the earlier first families. -/
  terms : ∀ i : Fin j, regularTermFamily Φ.D₀ Dc.E (i + 1) = eS.symm ▸ T i
  /-- They give their level functionals and have gauge invariant totals. -/
  old : P.IsOldFamiliesOn (j := ⟨j, Nat.lt_succ_of_le hj⟩) ρ g Dc.β
    (ZeroCouplingSetting.stepCutoff ϑ) T

namespace TorusStep

variable (𝒯 : TorusStep 𝒲 hk Rf Dc)
  {eS : Φ.D₀.toSeqDom = P.levelSeqDom n m j hj}
  {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}

/-- The new terms of this step satisfy Core `eq:step-torus-identity` on the level.
Specialise the uniform thresholds only after checking the frame's inequalities. -/
theorem isStepFamilyOn (h𝒯 : 𝒯.IsTrivialFull)
    (hs : 𝒲.IsLevelSetting hk Dc P m hj H ρ g ϑ)
    (ho : Φ.HasOldLevelFamilies Dc P m hj eS ρ g ϑ T)
    {F : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    (he : (eS.symm ▸ F : TermFamily (N := N) Φ.D₀.toSeqDom) =
      𝒯.X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq) :
    P.IsStepFamilyOn g Dc.β (ZeroCouplingSetting.stepCutoff ϑ)
      (P.regularLevelSets ρ ⟨j, Nat.lt_succ_of_le hj⟩ m) F
      (Complex.exp (-(P.levelZeroConstant n m j hj 𝒲.𝔫.F.γr : ℂ))) := by
  have hu := H.isLevelStepFamilyAt_cutoff P hs.large ρ hs.pos hs.regular _ 𝒲.rM_pos
    𝒯 rfl rfl rfl rfl rfl hs.localise h𝒯
  let t (i : ℕ) := if i = j then 5 / 3 * ϑ i else ϑ i
  have hcut (i : ℕ) : IsStepCutoff (ZeroCouplingSetting.stepCutoff ϑ i) (t i) := by
    unfold t
    split
    · apply ZeroCouplingSetting.isStepCutoff_stepCutoff_of_le <;> linarith only [(hs.small i).1]
    · exact ZeroCouplingSetting.isStepCutoff_stepCutoff (hs.small i).1
  have hX := 𝒯.isLevelStep (P := P) eS h𝒯.ΩD_eq_univ hs.current
    (t := t j) (by simp only [t, ite_true, hs.threshold]) (χ := ZeroCouplingSetting.stepCutoff ϑ j)
    (fun s ↦ by simp only [ZeroCouplingSetting.stepCutoff, Set.indicator_apply, Set.mem_Iio,
      Pi.one_apply, hs.threshold]) ho.terms
  exact hu g Dc.β (ZeroCouplingSetting.stepCutoff ϑ) t hs.positive
    (fun i ↦ ⟨hcut i, (hs.small i).2⟩) hj eS ho.old
    (by rw [h𝒯.ΩD_eq_univ]; exact hX) F he

/-- Transport the real part of any step family to the frame at the numbers of
Core `def:polarisation`. The right side uses just the prefix of the run. -/
theorem familyTotal_realPart_eq (hs : 𝒲.IsLevelSetting hk Dc P m hj H ρ g ϑ)
    (eS : Φ.D₀.toSeqDom = P.levelSeqDom n m j hj)
    {F : TermFamily (N := N) (P.levelSeqDom n m j hj)} {d : ℝ}
    (hstep : P.IsStepFamilyOn g Dc.β (ZeroCouplingSetting.stepCutoff ϑ)
      (P.regularLevelSets ρ ⟨j, Nat.lt_succ_of_le hj⟩ m) F (Complex.exp (-(d : ℂ)))) :
    Φ.c.familyTotal hk (regularFamilyOf Φ.D₀ hk (eS.symm ▸ F)).realPart =ᶠ[𝓝 0]
      fun B ↦ ((Φ.c.stepFunctional Dc.coupling Dc.β j hk B - d : ℝ) : ℂ) := by
  have hS := C.toScales_eq_chainScales P rfl hs.depth hs.side
  have : NeZero Φ.c.minimiser.R₂ := ⟨Φ.c.minimiser.R₂_pos.ne'⟩
  have ht := hstep.eventually_re_eq hs.pos (hs.positive j).le
    (ZeroCouplingSetting.isStepCutoff_stepCutoff (ϑ := ϑ) (j := j) (hs.small j).1)
    hS Φ.c.hr hs.logRadius Φ.c.heMc Φ.c.minimiser.R₂ hk
  have hχ : ∀ i ≤ j, ZeroCouplingSetting.stepCutoff (fun k ↦ (Φ.c.ϑ k).toReal) i =
      ZeroCouplingSetting.stepCutoff ϑ i := fun i hi ↦ by
    simp only [ZeroCouplingSetting.stepCutoff, hs.sharp i hi]
  filter_upwards [ht] with B hB
  rw [P.levelTotal_eq_sum_regularFamilyOf hk hS eS F, ← hs.inner, ← hs.outer] at hB
  rw [DensityConstants.familyTotal_realPart, DensityConstants.stepFunctional,
    torusLevelFunctional_congr _ _ _ _ _ _ _ _ _ hk hs.coupling (fun _ _ ↦ rfl) hχ]
  exact congrArg Complex.ofReal hB

/-- The first family of a torus step gives the real step functional less the constant
of [WL] `lem:zero-coupling-family`, at the minimal configurations of Core `def:polarisation`. -/
theorem familyTotal_eq (h𝒯 : 𝒯.IsTrivialFull)
    (hs : 𝒲.IsLevelSetting hk Dc P m hj H ρ g ϑ)
    (ho : Φ.HasOldLevelFamilies Dc P m hj eS ρ g ϑ T) :
    Φ.c.familyTotal hk 𝒯.E =ᶠ[𝓝 0] fun B ↦
      ((Φ.c.stepFunctional Dc.coupling Dc.β j hk B -
        P.levelZeroConstant n m j hj 𝒲.𝔫.F.γr : ℝ) : ℂ) := by
  let A : TermFamily (N := N) Φ.D₀.toSeqDom := 𝒯.X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq
  obtain ⟨F, he⟩ : ∃ F : TermFamily (N := N) (P.levelSeqDom n m j hj), eS.symm ▸ F = A := by
    refine ⟨eS ▸ A, ?_⟩
    exact eq_of_heq (eqRec_heq_iff.mpr (eqRec_heq_iff.mpr HEq.rfl))
  have ht := familyTotal_realPart_eq hs eS (𝒯.isStepFamilyOn h𝒯 hs ho he)
  rw [he] at ht
  exact ht

end TorusStep

/-- The level sequence at the parameters of a frame (Core `def:sequence`). -/
theorem StepWorld.IsLevelSetting.sequence (hs : 𝒲.IsLevelSetting hk Dc P m hj H ρ g ϑ) :
    (DomainSeq.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (j + 1) hk).toSeqDom =
      P.levelSeqDom n m j hj :=
  C.toSeqDom_torus_eq_levelSeqDom P rfl hs.depth hs.side hs.block hs.separation hk hj

namespace StepFrame

/-- Frame with the reference sequence of the step on the full torus
(Core `thm:step-density`(ii)). -/
abbrev torusFrame (Φ : StepFrame C G) (hk : j < C.k) : StepFrame C G :=
  Φ.withSeq (.torus C.toScales C.eM C.eM_le_mT Φ.R₁ (j + 1) hk)

namespace IsFirstStepFamily

variable {ϱ : Density C G j} {E : RegularFamily N (C.pi (j + 1) hk) (C.cells (j + 1) hk)}
  (W : StepWorld (Φ.torusFrame hk))
  {hF : TorusStep.HasLevelStepFamilies G C.L Φ.c.a₀v Φ.c.a₁v W.B₃ W.εBF}
  {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}

/-- First-family clause of `Density.IsStepFamilies` (Core `eq:step-torus-identity`,
`thm:step-density`(ii)). The caller supplies the step and checks the thresholds in its world. -/
theorem torusTotal_eq (𝒯 : TorusStep W hk Rf ϱ.couplings) (he : E = 𝒯.E) (h𝒯 : 𝒯.IsTrivialFull)
    (hs : W.IsLevelSetting hk ϱ.couplings P m hj hF ρ g ϑ)
    (ho : (Φ.torusFrame hk).HasOldLevelFamilies ϱ.couplings P m hj hs.sequence ρ g ϑ T) :
    ∃ a : ℂ, Φ.c.familyTotal hk E =ᶠ[𝓝 0]
      fun B ↦ (Φ.c.stepFunctional ϱ.couplings.coupling ϱ.couplings.β j hk B : ℂ) + a := by
  refine ⟨-(P.levelZeroConstant n m j hj W.𝔫.F.γr : ℂ), ?_⟩
  filter_upwards [𝒯.familyTotal_eq h𝒯 hs ho] with B hB
  refine (congrArg (fun F ↦ Φ.c.familyTotal hk F B) he).trans (hB.trans ?_)
  rw [Complex.ofReal_sub, sub_eq_add_neg]
  rfl

/-- The first coefficient is the coefficient of the step functional (Core
`def:polarisation`, [WL] `eq:beta-definition`), in the normalised trace convention. -/
theorem familyCoeff_eq_stepCoeff (𝒯 : TorusStep W hk Rf ϱ.couplings) (he : E = 𝒯.E)
    (h𝒯 : 𝒯.IsTrivialFull) (hs : W.IsLevelSetting hk ϱ.couplings P m hj hF ρ g ϑ)
    (ho : (Φ.torusFrame hk).HasOldLevelFamilies ϱ.couplings P m hj hs.sequence ρ g ϑ T) :
    Φ.c.familyCoeff hk E = Φ.c.stepCoeff ϱ.couplings.coupling ϱ.couplings.β j hk :=
  Φ.c.familyCoeff_eq_stepCoeff_of_torusTotal_eq (torusTotal_eq W 𝒯 he h𝒯 hs ho)

end IsFirstStepFamily
end StepFrame

end CoreLean.WilsonLoop
