module

public import CoreLean.WilsonLoop.Core.LevelNormalisationStep
public import CoreLean.WilsonLoop.Core.MovedMinimiserBridge
public import CoreLean.WilsonLoop.Core.OldFamilyTotal
public import CoreLean.WilsonLoop.Core.StepFluctuationDensity

/-!
# The fluctuation integral of a step at a regular configuration

## Main result

`eventually_levelFluctuationStep` compares the integral of a step with that of its level
and gives the clause of `IsStepFamilyOn` at a single configuration. The multiplicative
constant is the exponential of the negative of `levelZeroConstant`.

## Proof

On the support of the cut-off the moved minimiser, gauge fixing and Jacobian ratio
give the exponent of the fluctuation weight. The difference of the old totals
accounts for the old action. Its constants cancel in the exponential.

## References

Core `eq:fluctuation-weight`, `thm:fluctuation-integral`, `eq:step-torus-identity`,
[WL] `eq:gaussian-normalisation`, `eq:zero-coupling-family`.
-/

@[expose] public section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedGauge
  RetainedVariational RetainedUnit RetainedSmallField GaugeGroup WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

omit [CompactSpace G.carrier] in
private lemma action_cast_real {a b : ℕ} [NeZero a] [NeZero b] (e : a = b) (V : GField G a) :
    CoreLean.action (V.toConfig.cast e) = ((CoreLean.action V.toConfig).re : ℂ) := by
  rw [action_cast]
  exact Complex.ext rfl (action_im_zero (G := G) (U := V.toConfig) fun μ x ↦ (V μ x).2)

variable (P : ZeroCouplingSetting G L)

/-- The terms of the exponent other than the old action, in Core `eq:fluctuation-weight`.
The Gaussian density is included. The setting here is the one supplied by `dens_eq`. -/
private def MatchesDensity (aV0 rM g t : ℝ) {n m j : ℕ} (hj : j ≤ n)
    (U : GField G (P.chainScales n m).size) : Prop :=
  let hG := G.lieInput_of_compactSpace
  let S := P.levelSeqDom n m j hj
  let D := P.levelTorus n m j hj
  let hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  let W := fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj' U
  let U₀ := U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)
  ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k j,
    σ.Vref = averaged S U₀ j → (∀ c, c ∈ σ.cset ↔ c ∈ cO S j) →
    (∀ b, b ∈ σ.bset ↔ b ∈ bO S j) →
    (∀ b : Bd S j, b ∈ σ.bStar ↔
      (b.1, b.2.cast (D.nn_toSeqDom_eq_L_mul_cellNum hj')) ∈ (P.levelSets n m j hj).starBonds) ∧
    ∀ A ∈ fluctDomain hG g t, ∀ B,
      Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hj') B =
        lieForm hG (P.levelSets n m j hj).starBonds A →
      let V := (P.chainMovedMinimiser n m j hj' g U A).toConfig.cast (P.size_eq_N0_levelSeqDom hj)
      let B' := Bprime σ ((g : ℂ) • B)
      MinimalField (oldSeq S j) hG aV0 (movedData S j U₀ B') V ∧
      -((g : ℂ) ^ 2)⁻¹ * (CoreLean.action V - CoreLean.action U₀ + gaugeFix S j σ.Vref B') +
        ((∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • B)) c) +
          ∑ b ∈ σ.bset, Complex.log (detC hG (B' b.1 b.2))) =
        ((-torusGaussForm P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain
          P.R P.K.a₀v P.K.a₁v j hj' W A / 2 : ℝ) : ℂ) +
        (torusRemainder P.isLogRadius hG (P.chainScales n m) P.e Scales.le_mT_torusChain
          P.R P.K.a₀v P.K.a₁v j hj' g W A : ℂ)

variable [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)]
  {aV0 aV1 B₃ εBF : ℝ}

private theorem eventually_matchesDensity
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ {n m j : ℕ} (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∀ {g t : ℝ}, 0 ≤ g → 0 ≤ t → t ≤ ε → P.MatchesDensity aV0 rM g t hj U := by
  filter_upwards [eventually_minimalField_movedData_and_gaugeFix_eq hData hB₃]
    with P ⟨ρ₁, hρ₁, hmove⟩
  obtain ⟨ρ₂, hρ₂, hcast⟩ := exists_castsTo_torusReference G.lieInput_of_compactSpace
    P.isLogRadius L
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  obtain ⟨ε, hε, hm⟩ := hmove ρ hρ (hρ₀.trans (min_le_left _ _)) rM hrM
  let C := 1 + 2 * Lr ((L - 1) / 2) ^ 3 * Cul ((L - 1) / 2) rM
  have hC : 0 < C := by
    have := Lr_pos ((L - 1) / 2)
    unfold C Cul
    positivity
  have ha := a7_pos (h := (L - 1) / 2) hrM
  have hb := unitFixedRadius_pos P.isLogRadius.pos P.odd_L.pos
  refine ⟨min ε (min (a7 ((L - 1) / 2) rM / 2) (unitFixedRadius P.r L / 2) / C),
    lt_min hε (div_pos (lt_min (half_pos ha) (half_pos hb)) hC), ?_⟩
  intro n m j hj U hU g t hg ht htε
  have hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  have hRM := MinimiserConstants.Fits.two_mul_L_le (K := P.K)
    (P.fitsBlock_chainScales (P.levelTorus n m j hj))
  obtain ⟨hV, hσ⟩ := hcast (S := P.chainScales n m) rfl hRM hρ.le
    (hρ₀.trans (min_le_right _ _)) hj' U hU
  intro σ href hc hs
  have H := hσ hc hs href
  refine ⟨H.mem_bStar_iff hj', ?_⟩
  intro A hA B hBA
  obtain ⟨hmin, hfix⟩ := hm n m j hj U hU hc hs href hg (htε.trans (min_le_left _ _)) A hA hBA
  have hbound := (norm_Cmap_ofReal_smul_le σ hj' hrM _ hBA hg ht hA).trans
    ((le_div_iff₀' hC).mp (htε.trans (min_le_right _ _)))
  have hJ := sum_Jc_add_sum_log_detC_eq_log_torusJacobianRatio H hV hrM hBA
    ((hbound.trans (min_le_left _ _)).trans_lt (half_lt_self ha))
    (hbound.trans (min_le_right _ _))
  refine ⟨hmin, ?_⟩
  rw [hfix, hJ, action_cast_real, action_cast_real]
  have hbg := hU.1
  unfold torusAverageMinimiser at hbg
  erw [torusRemainder_eq]
  rw [hbg]
  have alg (g a b c d q : ℝ) :
      -((g : ℂ) ^ 2)⁻¹ * (a - (b : ℂ) + c) + d =
        ((-q / 2 : ℝ) : ℂ) + ((-(g ^ 2)⁻¹ * (a - b + c) + d + q / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  exact alg _ _ _ _ _ _

section Level

variable {n m j : ℕ} {hj : j ≤ n} {U : GField G (P.chainScales n m).size}

/-- **The fluctuation integral of a single configuration** (Core `eq:fluctuation-weight`).
The free Gaussian has volume factor one. In passing to the constrained Gaussian,
the central determinants are included in `levelNormalisation`. -/
structure LevelFluctuationIntegral (n m j : ℕ) (hj : j ≤ n)
    (U : GField G (P.chainScales n m).size) (gauss : ℝ) (integral : ℂ) (F : ℝ) : Prop where
  /-- The normalised fluctuation integral. -/
  integral_eq : integral = (F : ℂ)
  /-- The unnormalised integral in free-bond coordinates. -/
  gauss_mul : (gauss : ℂ) * integral =
    ((∫ A, Real.exp (-unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj U.toConfig) (P.levelSets n m j hj).starBonds A / 2) : ℝ) : ℂ) * F

/-- **The family identity of a single configuration** (Core `eq:step-torus-identity`).
Its constant depends on the torus and the reference Gaussian. -/
structure LevelFluctuationStep (n m j : ℕ) (hj : j ≤ n)
    (U : GField G (P.chainScales n m).size) (E : TermFamily (N := N) (P.levelSeqDom n m j hj))
    (γr F : ℝ) : Prop where
  /-- The full exponential with the explicit constant. -/
  exp_total : Complex.exp (P.levelTotal n m j hj E U.toConfig) =
    Complex.exp (-(P.levelZeroConstant n m j hj γr : ℂ)) *
      (P.levelNormalisation n m j hj U.toConfig : ℂ) * F
  /-- The clause of `IsStepFamilyOn` at the given configuration. -/
  step : Complex.exp (P.levelTotal n m j hj E U.toConfig -
      Real.log (P.levelNormalisation n m j hj U.toConfig)) =
    Complex.exp (-(P.levelZeroConstant n m j hj γr : ℂ)) * F
  /-- The same nonzero multiplier works at every background of this torus. -/
  ne_zero : Complex.exp (-(P.levelZeroConstant n m j hj γr : ℂ)) ≠ 0

omit [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)] in
private theorem levelFluctuationStep_of_integral_eq
    {Ezero E : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {γr gauss F : ℝ} {I : ℂ} (hz : P.LevelNormalisationStep n m j hj U Ezero γr gauss)
    (he : Complex.exp (P.levelTotal n m j hj E U.toConfig) =
      Complex.exp (P.levelTotal n m j hj Ezero U.toConfig) * I)
    (hI : I = (F : ℂ)) :
    P.LevelFluctuationStep n m j hj U E γr F := by
  refine ⟨?_, ?_, Complex.exp_ne_zero _⟩
  · rw [he, hz.total, hI, sub_eq_neg_add, Complex.exp_add, ← Complex.ofReal_exp,
      Real.exp_log hz.pos]
  · rw [Complex.exp_sub, he, hz.total, hI, sub_eq_neg_add, Complex.exp_add,
      mul_right_comm, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

end Level

section Comparison

variable {n m j : ℕ} {hj : j ≤ n} {U : GField G (P.chainScales n m).size}

private def levelExponent (β : ℕ → ℝ) (hj : j ≤ n)
    (T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)) (g : ℝ)
    (U : GField G (P.chainScales n m).size)
    (A : (P.levelSets n m j hj).starBonds → LieSpace G.lieInput_of_compactSpace) : ℂ :=
  let hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  (torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj' g
    (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj' U) A : ℂ) +
    (P.levelOldTotal β hj T (P.chainMovedMinimiser n m j hj' g U A).toConfig -
      P.levelOldTotal β hj T U.toConfig)

omit [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)] in
private theorem levelFluctuationStep_of_matchesDensity
    {β : ℕ → ℝ} {χ : ℝ → ℝ} {F : ℝ}
    {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {Ezero E : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
    {ν : SettingNumbers} {κ mm cloc α₀ α₁ E₀ : ℝ} {k mM : ℕ} {ρ : RefNumbers} {𝔫 : FluctNums}
    {𝒢 : StepGeometry G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
    (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM ρ α₀ α₁ E₀)
    (eS : 𝒢.S = P.levelSeqDom n m j hj) (hΛ : 𝒢.Λ = univ) (hΩ : 𝒢.ΩD = univ)
    (hbg : 𝒢.D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom hj).trans
      (congrArg SequenceAverages.N0 eS.symm)))
    (Nt : ℕ) (hOD : 𝒢.OD = eS.symm ▸ P.levelOldTermData n m j hj Nt)
    (hβ : 𝒞.β = β) (hT : ∀ i : Fin j, (𝒞.T (i + 1)).E = eS.symm ▸ T i)
    (hcut : IsStepCutoff χ 𝔫.εf) (hχ : ∀ b, X.cut.χ b = χ)
    (hz : P.LevelNormalisationStep n m j hj U Ezero 𝔫.F.γr X.gauss)
    {α : ℝ} (hU : U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj))
    (hd : P.MatchesDensity aV0 𝔫.rM 𝒞.g 𝔫.εf hj U)
    (hF : (F : ℂ) = ∫ A, (fluctCutoff G.lieInput_of_compactSpace χ 𝒞.g A : ℂ) *
      Complex.exp (P.levelExponent β hj T 𝒞.g U A) ∂gaussianOfForm
        (torusGaussForm P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj)
          (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U))) :
    X.integral 𝒱 = (F : ℂ) ∧
      (X.StepIdentities 𝒱 (eS.symm ▸ Ezero) (eS.symm ▸ E) →
        P.LevelFluctuationStep n m j hj U E 𝔫.F.γr F) := by
  have hW : 𝒢.W = univ := (hΩ ▸ 𝒢.supportW).eq_univ_of_domain_eq_univ
  obtain ⟨S, _, _, _, _, _, _, _, _, _, hwide, _, W, _⟩ := 𝒢
  change S = _ at eS
  change W = univ at hW
  subst S
  have := Fact.mk hwide
  have ho : ∀ z, z ∈ stepO (P.levelSeqDom n m j hj) j :=
    fun z ↦ X.inner.sub (hΛ ▸ Set.mem_univ _)
  have hb : ∀ b, b ∈ X.σ.bset ↔ b ∈ bO (P.levelSeqDom n m j hj) j :=
    fun b ↦ ⟨fun _ ↦ Or.inl (ho _), fun h ↦ (X.bg.st.2.2 b).2 (Or.inl h)⟩
  have href := X.Vref_eq_avg
  unfold FluctStep.avg at href
  rw [hbg] at href
  have hs := (hd X.σ href X.bg.st.2.1 hb).1
  suffices hI : X.integral 𝒱 = (F : ℂ) by
    refine ⟨hI, fun hid ↦ P.levelFluctuationStep_of_integral_eq hz ?_ hI⟩
    rw [levelTotal, levelTotal]
    erw [← hbg]
    exact hid.full
  rw [hF]
  refine X.integral_eq_gaussianOfForm 𝒱 hcut hχ
    (fun b ↦ (X.mem_bs_iff_bStar hΛ b).trans (hs b)) _ _ ?_ ?_
  · rw [torusGaussForm_fieldAverage hU]
    rw [hz.gaussian]
  intro σ href hc hb A hA B hBA
  unfold StepData.Vn at href
  rw [hbg] at href
  obtain ⟨hmin, hexp⟩ := (hd σ href hc hb).2 A hA B hBA
  let V := P.chainMovedMinimiser n m j (Nat.succ_le_succ hj) 𝒞.g U A
  refine ⟨V.toConfig.cast (P.size_eq_N0_levelSeqDom hj), ?_, ?_⟩
  · rw [hbg]
    exact supportedMinimalField_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW hmin
  unfold StepGeometry.dExp
  rw [hbg, hOD, hβ]
  rw [levelExponent]
  conv_rhs => rw [← add_assoc]
  rw [← hexp]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hG (Z : GField G (P.chainScales n m).size) :
        LatticeKappa.IsGField G (Z.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) :=
      (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig Z)
    have hVa := actionOn_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW (hG V)
    have hUa := actionOn_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW (hG U)
    exact congrArg (· + _) (congrArg (_ * ·) (congrArg (· + _) (congrArg₂ (· - ·) hVa hUa)))
  have hold := P.finsum_oldTerm_value_eq_levelOldTotal β hj Nt
    (E := fun i ↦ (𝒞.T i).E) (E' := T) hT
  erw [← hold V.toConfig, ← hold U.toConfig]
  have hk : j ≤ (P.levelSeqDom n m j hj).k := hj.trans n.le_succ
  exact finsum_mem_sub_distrib _ _ (oldTerms_finite hk (P.levelOldTermData n m j hj Nt))

end Comparison

/-- **The fluctuation integral and the step identity on the torus** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`). Choose the regularity threshold
before the levels and the cut-off threshold for a fixed positive coordinate radius
`rM`. The old families are those of `IsOldFamilyChain`. Only their orders `i + 1 ≤ j`
must match the couplings of the step.

The families `Ezero` and `E` are formed at the original step `X`. Each regular
configuration supplies other data and a step `Y` with the same cut-off. The integral comparison
uses only the zero-order identity. With the full step theorem the exponential
identity uses `exp (-levelZeroConstant)` for every such configuration. -/
theorem eventually_levelFluctuationStep (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L)
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)} {E₀ : ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        IsOldFamilyChain ρ g β χ T → ∀ (l : ℕ), ∀ U ∈ P.regularLevelSets ρ j (m + l),
        ∀ {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
          {ν : SettingNumbers} {κ mm cloc : ℝ} {k mM : ℕ} {ρ' : RefNumbers} {𝔫 : FluctNums}
          {𝒢 : StepGeometry G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
          {𝒞 : StepCouplings ρ' 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
          (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM
            ρ' α₀ α₁ E₀) (eS : 𝒢.S = P.levelSeqDom n (m + l) j j.is_le), 𝒢.Λ = univ →
          𝒢.ΩD = univ → ∀ Nt, 𝒢.OD = eS.symm ▸ P.levelOldTermData n (m + l) j j.is_le Nt →
          𝒞.g = g j → 𝒞.β = β → (∀ i : Fin j, (𝒞.T (i + 1)).E = eS.symm ▸ (T i l).E) →
          𝔫.rM = rM → 𝔫.εf = t j → (∀ b, X.cut.χ b = χ j) →
          X.ZeroOrderStep →
          ∀ Ezero E : TermFamily (N := N) (P.levelSeqDom n (m + l) j j.is_le),
          eS.symm ▸ Ezero = X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br →
          eS.symm ▸ E = X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br →
          ∀ (D : StepData G.lieInput_of_compactSpace 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc)
            (Y : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h)), Y.cut = X.cut →
            D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom j.is_le).trans
              (congrArg SequenceAverages.N0 eS.symm)) →
            ∀ F, F = P.levelFluctIntegral g β χ n (m + l) j j.is_le
              (fieldAverage (P.chainScales n (m + l)) P.isLogRadius (j + 1)
                (Nat.succ_le_succ j.is_le) U) →
            P.LevelFluctuationIntegral n (m + l) j j.is_le U Y.gauss (Y.integral 𝒱) F ∧
              (StepTheorem X 𝒱 → P.LevelFluctuationStep n (m + l) j j.is_le U E 𝔫.F.γr F) := by
  filter_upwards [eventually_matchesDensity hData hB₃,
    eventually_ofReal_levelFluctIntegral_eq hL h28 K]
    with P ⟨ρ₁, hρ₁, hd⟩ hI hM α₀ α₁ ha₀ ha₁
  obtain ⟨ρ₂, hρ₂, hI⟩ := hI hM ha₀ ha₁
  obtain ⟨ρ₃, hρ₃, hz⟩ := P.exists_levelNormalisationStep
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ := (show ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ by
    simpa only [le_min_iff] using hρ₀)
  obtain ⟨ε₁, hε₁, hd⟩ := hd ρ hρ hr₁ rM hrM
  obtain ⟨ε₂, hε₂, hI⟩ := hI ρ hρ hr₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro g β χ t hg hχ n m j E₀ T hT l U hU R₀ P₀ ν κ mm cloc k mM ρ' 𝔫 𝒢 𝒞 X 𝒱 eS hΛ hΩ
    Nt hOD hgj hβ hterms er et hcut hzero Ezero E hez he D h Y hy hbg _ rfl
  have hid : Y.ZeroIdentity (eS.symm ▸ Ezero) := by rw [hez]; exact hzero.identity D h Y
  have hnorm := hz j.is_le hρ.le hr₃ U hU Y eS hΛ hΩ hbg Ezero hid
  have hden := hd j.is_le U hU (hg j).le (hχ j).1.pos.le ((hχ j).2.trans (min_le_left _ _))
  rw [← er, ← et, ← hgj] at hden
  have hfl := hI g β χ t hg (fun i ↦ ⟨(hχ i).1, (hχ i).2.trans (min_le_right _ _)⟩) hT l U hU
  have hI := P.levelFluctuationStep_of_matchesDensity (T := fun i ↦ (T i l).E) (E := E)
    (F := P.levelFluctIntegral g β χ n (m + l) j j.is_le
    (fieldAverage (P.chainScales n (m + l)) P.isLogRadius (j + 1)
      (Nat.succ_le_succ j.is_le) U))
    Y 𝒱 eS hΛ hΩ hbg Nt hOD hβ hterms (χ := χ j)
    (by rw [et]; exact (hχ j).1) (by rw [hy]; exact hcut) hnorm hU hden
  change (𝒞.withD D h).g = g j at hgj
  obtain ⟨hi, hfull⟩ := hI (by rw [hgj]; exact hfl)
  refine ⟨⟨hi, by rw [hnorm.gaussian, hi]⟩, fun hs ↦ hfull ?_⟩
  rw [hez, he]
  exact hs.stepIdentities hzero hΛ Y hy

end CoreLean.WilsonLoop.ZeroCouplingSetting
