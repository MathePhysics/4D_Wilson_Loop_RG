module

public import CoreLean.WilsonLoop.Core.LevelNormalisationStep
public import CoreLean.WilsonLoop.Core.MovedMinimiserBridge
public import CoreLean.WilsonLoop.Core.OldFamilyTotal
public import CoreLean.WilsonLoop.Core.StepFluctuationDensity

/-!
# The fluctuation integral of a step at a regular configuration

## Main definitions

* `MatchesDensity`: the density of a step at a configuration of a level is that of the level.
* `IsLevelStepData` records how the geometry, old terms and cut-off match a level.
* `levelExponent`: the exponent of the fluctuation integral of a level.
* `LevelFluctuationIntegral`, `LevelFluctuationStep`: the fluctuation integral and the family
  identity at a single configuration.

## Main results

* `eventually_levelFluctuationStep_of_stepTheorem` compares the integral of a step with that of
  its level and gives the clause of `IsStepFamilyOn` at a single configuration, for old families
  on one torus (`IsOldFamiliesOn`). The multiplicative constant is the exponential of the
  negative of `levelZeroConstant`.
* `eventually_levelFluctuationStep_blockRegime` gives this comparison for `IsOldFamilyChain`
  uniformly for large blocks. `eventually_levelFluctuationStep` gives it in `regime` with
  both the zero-order and the new family of the step.
* `eventually_matchesDensity`, `levelFluctuationIntegral_of_matchesDensity`,
  `LevelPrefactor.levelFluctuationStep`: the steps of the proof.

## Proof

On the support of the cut-off the moved minimiser, gauge fixing and Jacobian ratio
give the exponent of the fluctuation weight. The difference of the old totals
accounts for the old action. Its constants cancel in the exponential. The prefactor of
the step is the normalisation of the level (`exists_levelPrefactor`), so no family of
order zero enters.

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

/-- **The density of a step at a configuration of a level** (Core `eq:fluctuation-weight`): for
every coordinate setting `σ` of the level `j` at the averages of `U`, with the central cells and
bonds of the level, the star bonds of `σ` are those of the level, and at every `A` of the domain
of the cut-off `fluctDomain g t` the moved minimiser `U_j(A)` of the chain is a minimal field of the
step, and the exponent of the step other than its old action, `-g⁻² (A(V) - A(U) + gauge fixing)`
plus the Jacobian terms, is `-Γ(A)/2` plus the remainder `𝐏^{(j)}(g; A)` of the torus
(`chainGaussForm`, `chainRemainder`). The Gaussian density is included. -/
def MatchesDensity (aV0 rM g t : ℝ) {n m j : ℕ} (hj : j ≤ n)
    (U : GField G (P.chainScales n m).size) : Prop :=
  let hG := G.lieInput_of_compactSpace
  let S := P.levelSeqDom n m j hj
  let D := P.levelTorus n m j hj
  let hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  let W := P.chainFieldAverage n m (j + 1) hj' U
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
        ((-P.chainGaussForm n m j hj' W A / 2 : ℝ) : ℂ) + (P.chainRemainder n m j hj' g W A : ℂ)

variable [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)]
  {aV0 aV1 B₃ εBF : ℝ}

/-- **The density of the steps of the chain** (Core `eq:fluctuation-weight`,
`thm:fluctuation-integral`), in `blockRegime` for data of steps (`StepDataExist`) with `1 ≤ B₃`
there is `ρ₀ > 0` such that for every regular constant `0 < ρ ≤ ρ₀` and coordinate radius
`rM > 0` there is a threshold `ε > 0` with `MatchesDensity` at every regular configuration of a
level `j + 1` with the constant `ρ`, for couplings `g ≥ 0` and cut-off thresholds `0 ≤ t ≤ ε`. -/
theorem eventually_matchesDensity
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ {n m j : ℕ} (hj : j ≤ n),
      ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj),
      ∀ {g t : ℝ}, 0 ≤ g → 0 ≤ t → t ≤ ε → P.MatchesDensity aV0 rM g t hj U := by
  filter_upwards [eventually_minimalField_movedData_and_gaugeFix_eq_blockRegime hData hB₃]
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
  unfold chainGaussForm chainRemainder chainFieldAverage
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
variable {P} in
/-- **The family identity from the prefactor** ([WL] `lem:zero-coupling-family`, Core
`eq:step-torus-identity`): if the constant `c` is `log Z^{(j)}(U) - levelZeroConstant`
(`LevelPrefactor`) and `exp Σ_z 𝐄(U, z) = e^c F`, then `E` has the family identity at `U` with the
fluctuation integral `F`. -/
theorem LevelPrefactor.levelFluctuationStep {E : TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {γr gauss F : ℝ} {c : ℂ} (hz : P.LevelPrefactor n m j hj U γr gauss c)
    (he : Complex.exp (P.levelTotal n m j hj E U.toConfig) = Complex.exp c * F) :
    P.LevelFluctuationStep n m j hj U E γr F := by
  refine ⟨by rw [he, hz.exp_eq], ?_, Complex.exp_ne_zero _⟩
  rw [Complex.exp_sub, he, hz.exp_eq, ← Complex.ofReal_exp, Real.exp_log hz.pos, mul_right_comm,
    mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hz.pos.ne')]

end Level

section Comparison

variable {n m j : ℕ} {hj : j ≤ n} {U : GField G (P.chainScales n m).size}

/-- **The exponent of the fluctuation integral of a level** (Core `eq:fluctuation-weight`,
`eq:localised-action`): `𝐏^{(j)}(g; A) + 𝐒(U_j(A)) - 𝐒(U)` at the averages of `U`, with the moved
minimiser `U_j(A)` of the chain and the old total `𝐒` of the families `T` (`levelOldTotal`). -/
def levelExponent (β : ℕ → ℝ) (hj : j ≤ n)
    (T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)) (g : ℝ)
    (U : GField G (P.chainScales n m).size)
    (A : (P.levelSets n m j hj).starBonds → LieSpace G.lieInput_of_compactSpace) : ℂ :=
  let hj' : j + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ hj
  (P.chainRemainder n m j hj' g (P.chainFieldAverage n m (j + 1) hj' U) A : ℂ) +
    (P.levelOldTotal β hj T (P.chainMovedMinimiser n m j hj' g U A).toConfig -
      P.levelOldTotal β hj T U.toConfig)

/-- Data of a fluctuation step on a level of the chain (Core `thm:small-field-step`(iii),
`eq:step-torus-identity`). The default `Ω := univ` requires the full Dirichlet domain for
the integral comparison. Passing `Ω := 𝒢.ΩD` makes `domain` reflexive, so the other data
can be matched before proving fullness. Only the old orders `1,…,j` enter. -/
structure IsLevelStepData
    {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
    {ν : SettingNumbers} {κ mm cloc α₀ α₁ E₀ : ℝ} {k mM : ℕ} {ρ : RefNumbers} {𝔫 : FluctNums}
    {𝒢 : StepGeometry G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
    (eS : 𝒢.S = P.levelSeqDom n m j hj) (g : ℝ) (β : ℕ → ℝ) (χ : ℝ → ℝ) (t : ℝ)
    (T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)) (rM : ℝ)
    (Ω : Set 𝒢.Tr := univ) : Prop where
  /-- The inner region is the torus. -/
  region : 𝒢.Λ = univ
  /-- Dirichlet domain of the walk expansion. -/
  domain : 𝒢.ΩD = Ω
  /-- Old terms have torus data. -/
  torus : 𝒢.OD.IsTorus
  /-- Coupling of this order. -/
  coupling : 𝒞.g = g
  /-- Coefficients at the old orders. -/
  coeff : ∀ i : Fin j, 𝒞.β (i + 1) = β (i + 1)
  /-- Old families read on the level sequence. -/
  terms : ∀ i : Fin j, (𝒞.T (i + 1)).E = eS.symm ▸ T i
  /-- Radius of the coordinates. -/
  radius : 𝔫.rM = rM
  /-- Threshold of the potentials. -/
  threshold : 𝔫.εf = t
  /-- Common cut-off on the bonds. -/
  cutoff : ∀ b, X.cut.χ b = χ

omit [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)] in
/-- **The fluctuation integral of a step at a configuration of a level** (Core
`eq:fluctuation-weight`, `thm:fluctuation-integral`): for a torus step `X` whose sequence is that of
the level, with the whole torus as its domains, the configuration `U` as its background, the data
of the old terms of the torus (`OldTermData.IsTorus`) and the families `T` as its old families
(with the coefficients `β_{i+1}`, `i < j`), if its density matches that of the
level (`MatchesDensity`) and its Gaussian integral is that of the level, then its normalised
integral is `F = ∫ χ(A) exp(levelExponent) dμ_Γ(A)` (`LevelFluctuationIntegral`). -/
theorem levelFluctuationIntegral_of_matchesDensity
    {β : ℕ → ℝ} {χ : ℝ → ℝ} {F : ℝ}
    {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
    {ν : SettingNumbers} {κ mm cloc α₀ α₁ E₀ : ℝ} {k mM : ℕ} {ρ : RefNumbers} {𝔫 : FluctNums}
    {𝒢 : StepGeometry G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
    (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM ρ α₀ α₁ E₀)
    (eS : 𝒢.S = P.levelSeqDom n m j hj)
    (hX : P.IsLevelStepData X eS 𝒞.g β χ 𝔫.εf T 𝔫.rM)
    (hbg : 𝒢.D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom hj).trans
      (congrArg SequenceAverages.N0 eS.symm)))
    (hcut : IsStepCutoff χ 𝔫.εf)
    (hgauss : X.gauss = ∫ A, Real.exp (-unitRealForm G.lieInput_of_compactSpace
      (P.levelUnitData n m j hj U.toConfig) (P.levelSets n m j hj).starBonds A / 2))
    {α : ℝ} (hU : U ∈ P.chainRegularLevel n m α (j + 1) (Nat.succ_le_succ hj))
    (hd : P.MatchesDensity aV0 𝔫.rM 𝒞.g 𝔫.εf hj U)
    (hF : (F : ℂ) = ∫ A, (fluctCutoff G.lieInput_of_compactSpace χ 𝒞.g A : ℂ) *
      Complex.exp (P.levelExponent β hj T 𝒞.g U A) ∂gaussianOfForm
        (P.chainGaussForm n m j (Nat.succ_le_succ hj)
          (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ hj) U))) :
    P.LevelFluctuationIntegral n m j hj U X.gauss (X.integral 𝒱) F := by
  obtain ⟨hΛ, hΩ, hOD, -, hβ, hT, -, -, hχ⟩ := hX
  suffices hI : X.integral 𝒱 = (F : ℂ) from ⟨hI, by rw [hgauss, hI]⟩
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
  rw [hF]
  refine X.integral_eq_gaussianOfForm 𝒱 hcut hχ
    (fun b ↦ (X.mem_bs_iff_bStar hΛ b).trans (hs b)) _ _ ?_ ?_
  · unfold chainGaussForm chainFieldAverage
    rw [torusGaussForm_fieldAverage hU, hgauss]
  intro σ href hc hb A hA B hBA
  unfold StepData.Vn at href
  rw [hbg] at href
  obtain ⟨hmin, hexp⟩ := (hd σ href hc hb).2 A hA B hBA
  let V := P.chainMovedMinimiser n m j (Nat.succ_le_succ hj) 𝒞.g U A
  refine ⟨V.toConfig.cast (P.size_eq_N0_levelSeqDom hj), ?_, ?_⟩
  · rw [hbg]
    exact supportedMinimalField_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW hmin
  unfold StepGeometry.dExp
  rw [hbg, levelExponent]
  conv_rhs => rw [← add_assoc]
  rw [← hexp]
  refine congrArg₂ (· + ·) ?_ ?_
  · have hG (Z : GField G (P.chainScales n m).size) :
        LatticeKappa.IsGField G (Z.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) :=
      (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig Z)
    have hVa := actionOn_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW (hG V)
    have hUa := actionOn_of_univ (T := oldSeq (P.levelSeqDom n m j hj) j) hW (hG U)
    exact congrArg (· + _) (congrArg (_ * ·) (congrArg (· + _) (congrArg₂ (· - ·) hVa hUa)))
  have hold := P.finsum_oldTerm_value_eq_levelOldTotal_of_isTorus hj hOD
    (E := fun i ↦ (𝒞.T i).E) (E' := T) hT hβ
  erw [← hold V.toConfig, ← hold U.toConfig]
  have hk : j ≤ (P.levelSeqDom n m j hj).k := hj.trans n.le_succ
  exact finsum_mem_sub_distrib _ _ (oldTerms_finite hk _)

omit [ConnectedSpace G.carrier] [Nontrivial (LieSpace G.lieInput_of_compactSpace)] in
/-- The data of the old terms of a level, read on an equal sequence, are those of the torus. -/
theorem isTorus_levelOldTermData_cast {S : SeqDom} (eS : S = P.levelSeqDom n m j hj) (Nt : ℕ) :
    (eS.symm ▸ P.levelOldTermData n m j hj Nt).IsTorus := by
  subst eS
  exact P.isTorus_levelOldTermData n m j hj Nt

end Comparison

/-- **The fluctuation integral and the step identity on one torus** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`, [WL] `lem:zero-coupling-family`), for old
families on one torus (`IsOldFamiliesOn`). Choose the regularity threshold before the levels and
the cut-off threshold for a fixed positive coordinate radius `rM`. Only the orders `i + 1 ≤ j` of
the old families must match the couplings of the step.

The family `E` is formed at the original step `X`. Each regular configuration `U` supplies other
data and a step `Y` with the same cut-off. The normalised integral of `Y` is the fluctuation
integral of the level, and with the step theorem for `X` the family has the identity with the
constant `exp (-levelZeroConstant)` at `U`: the prefactor of `Y` is the normalisation of the level
(`exists_levelPrefactor`), so no family of order zero enters. -/
theorem eventually_levelFluctuationStep_of_stepTheorem
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∃ ρ₀ > (0 : ℝ), ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∀ rM > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ i, 0 < g i) →
      (∀ i, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) → ∀ {n m : ℕ} {j : Fin (n + 1)}
        {T : Fin j → TermFamily (N := N) (P.levelSeqDom n m j j.is_le)},
        P.IsOldFamiliesOn ρ g β χ T → ∀ U ∈ P.regularLevelSets ρ j m,
        ∀ {R₀ : SeqDom} {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L}
          {ν : SettingNumbers} {κ mm cloc α₀ α₁ E₀ : ℝ} {k mM : ℕ} {ρ' : RefNumbers}
          {𝔫 : FluctNums}
          {𝒢 : StepGeometry G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM}
          {𝒞 : StepCouplings ρ' 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
          (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k j mM
            ρ' α₀ α₁ E₀) (eS : 𝒢.S = P.levelSeqDom n m j j.is_le),
          P.IsLevelStepData X eS (g j) β (χ j) (t j) T rM →
          ∀ E : TermFamily (N := N) (P.levelSeqDom n m j j.is_le),
          eS.symm ▸ E = X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br →
          ∀ (D : StepData G.lieInput_of_compactSpace 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc)
            (Y : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h)), Y.cut = X.cut →
            D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom j.is_le).trans
              (congrArg SequenceAverages.N0 eS.symm)) →
            ∀ F, F = P.levelFluctIntegral g β χ n m j j.is_le
              (P.chainFieldAverage n m (j + 1) (Nat.succ_le_succ j.is_le) U) →
            P.LevelFluctuationIntegral n m j j.is_le U Y.gauss (Y.integral 𝒱) F ∧
              (StepTheorem X 𝒱 → P.LevelFluctuationStep n m j j.is_le U E 𝔫.F.γr F) := by
  filter_upwards [eventually_matchesDensity hData hB₃,
    eventually_ofReal_levelFluctIntegral_eq_of_isOldFamiliesOn]
    with P ⟨ρ₁, hρ₁, hd⟩ ⟨ρ₂, hρ₂, hI⟩
  obtain ⟨ρ₃, hρ₃, hz⟩ := P.exists_levelPrefactor
  refine ⟨min ρ₁ (min ρ₂ ρ₃), lt_min hρ₁ (lt_min hρ₂ hρ₃), fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ := (show ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ by
    simpa only [le_min_iff] using hρ₀)
  obtain ⟨ε₁, hε₁, hd⟩ := hd ρ hρ hr₁ rM hrM
  obtain ⟨ε₂, hε₂, hI⟩ := hI ρ hρ hr₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro g β χ t hg hχ n m j T hT U hU R₀ P₀ ν κ mm cloc α₀ α₁ E₀ k mM ρ' 𝔫 𝒢 𝒞 X 𝒱 eS hX
    E he D h Y hy hbg _ rfl
  -- the prefactor of `Y` is the normalisation of the level
  have hpre := hz j.is_le hρ.le hr₃ U hU Y eS hX.region hX.domain hbg
  have hden := hd j.is_le U hU (hg j).le (hχ j).1.pos.le ((hχ j).2.trans (min_le_left _ _))
  rw [← hX.radius, ← hX.threshold, ← hX.coupling] at hden
  have hfl := hI g β χ t hg (fun i ↦ ⟨(hχ i).1, (hχ i).2.trans (min_le_right _ _)⟩) hT U hU
  have hgj : (𝒞.withD D h).g = g j := hX.coupling
  have hY : P.IsLevelStepData Y eS 𝒞.g β (χ j) 𝔫.εf T 𝔫.rM :=
    { region := hX.region
      domain := hX.domain
      torus := hX.torus
      coupling := rfl
      coeff := hX.coeff
      terms := hX.terms
      radius := rfl
      threshold := rfl
      cutoff := by rw [hy]; exact hX.cutoff }
  have hint := P.levelFluctuationIntegral_of_matchesDensity Y 𝒱 eS hY hbg
    (by rw [hX.threshold]; exact (hχ j).1) hpre.gaussian hU hden
    (by rw [hgj]; exact hfl)
  refine ⟨hint, fun hs ↦ hpre.levelFluctuationStep ?_⟩
  rw [← hint.integral_eq, P.levelTotal_eq_finsum_of_eq eS E U.toConfig hbg, he]
  exact hs.exp_newE_eq hX.region Y hy

/-- **The fluctuation integral and the step identity on the torus** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`), uniformly in `blockRegime`. Apply
`eventually_levelFluctuationStep_of_stepTheorem` to the old families of `IsOldFamilyChain`
on each torus `𝕋_{m+l}` via `eventually_isOldFamiliesOn_of_isOldFamilyChain`. The prefactor
comparison needs only the new family. -/
theorem eventually_levelFluctuationStep_blockRegime (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L)
    (hData : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF) (hB₃ : 1 ≤ B₃) :
    ∀ᶠ P : ZeroCouplingSetting G L in blockRegime G L, ∀ (hM : K.A.blockThreshold ≤ L ^ P.e)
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
          ∀ E : TermFamily (N := N) (P.levelSeqDom n (m + l) j j.is_le),
          eS.symm ▸ E = X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br →
          ∀ (D : StepData G.lieInput_of_compactSpace 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc)
            (Y : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h)), Y.cut = X.cut →
            D.U = U.toConfig.cast ((P.size_eq_N0_levelSeqDom j.is_le).trans
              (congrArg SequenceAverages.N0 eS.symm)) →
            ∀ F, F = P.levelFluctIntegral g β χ n (m + l) j j.is_le
              (P.chainFieldAverage n (m + l) (j + 1) (Nat.succ_le_succ j.is_le) U) →
            P.LevelFluctuationIntegral n (m + l) j j.is_le U Y.gauss (Y.integral 𝒱) F ∧
              (StepTheorem X 𝒱 → P.LevelFluctuationStep n (m + l) j j.is_le U E 𝔫.F.γr F) := by
  filter_upwards [eventually_levelFluctuationStep_of_stepTheorem hData hB₃,
    eventually_isOldFamiliesOn_of_isOldFamilyChain hL h28 K]
    with P ⟨ρ₁, hρ₁, h⟩ hon hM α₀ α₁ hα₀ hα₁
  obtain ⟨ρ₂, hρ₂, hon⟩ := hon hM hα₀ hα₁
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ rM hrM ↦ ?_⟩
  obtain ⟨ε, hε, h⟩ := h ρ hρ (hρ₀.trans (min_le_left _ _)) rM hrM
  refine ⟨ε, hε, fun g β χ t hg hχ n m j E₀ T hT l U hU R₀ P₀ ν κ mm cloc k mM ρ' 𝔫 𝒢 𝒞 X 𝒱 eS
    hΛ hΩ Nt hOD hgj hβ hterms er et hcut E he ↦ ?_⟩
  exact h g β χ t hg hχ (hon ρ (hρ₀.trans (min_le_right _ _)) g β χ hT l) U hU X 𝒱 eS
    { region := hΛ
      domain := hΩ
      torus := hOD ▸ P.isTorus_levelOldTermData_cast eS Nt
      coupling := hgj
      coeff := fun i ↦ congrFun hβ (i + 1)
      terms := hterms
      radius := er
      threshold := et
      cutoff := hcut } E he

/-- **The fluctuation integral and the step identity on the torus** (Core
`thm:small-field-step`(iii), `eq:step-torus-identity`) in `regime`, with the families `Ezero`
and `E` of the original step `X`. The comparison in `blockRegime` gives the same regularity
and cut-off thresholds independently of the zero-order family. -/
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
  filter_upwards [(eventually_levelFluctuationStep_blockRegime hL h28 K hData hB₃).filter_mono
    (regime_le_blockRegime G L)] with P hstep hM α₀ α₁ ha₀ ha₁
  obtain ⟨ρ₀, hρ₀, hstep⟩ := hstep hM ha₀ ha₁
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρ' rM hrM ↦ ?_⟩
  obtain ⟨ε, hε, hstep⟩ := hstep ρ hρ hρ' rM hrM
  refine ⟨ε, hε, ?_⟩
  intro g β χ t hg hχ n m j E₀ T hT l U hU R₀ P₀ ν κ mm cloc k mM ρ' 𝔫 𝒢 𝒞 X 𝒱 eS hΛ hΩ
    Nt hOD hgj hβ hterms er et hcut _ _ E _ he
  exact hstep g β χ t hg hχ hT l U hU X 𝒱 eS hΛ hΩ Nt hOD hgj hβ hterms er et hcut E he

end CoreLean.WilsonLoop.ZeroCouplingSetting
