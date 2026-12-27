module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.LevelStepData
public import CoreLean.WilsonLoop.Core.SmallFieldStepValues

/-!
# The small-field step at the levels of the chain — `thm:small-field-step`

Upstream proves Core `thm:small-field-step` for a step with any sequence of domains
(`WalkFamilies.small_field_step`).  Its numbers are chosen in the order of the core: the numbers of
the reference coefficients, the numbers `ν` of the walks, `κ` and `γ`, then `M = L^{m_M}` large, the
radii `ᾱ₀`, `ᾱ₁` and the bound `E₀`, `c_loc`, and at last `ε^f`.  This file makes these choices
once for the step `j → j + 1` at all the levels of the tori of the chain, in our order: the numbers
before the regime, and the constants in it.

## Main definitions

* `LevelStepNumbers`: the numbers before the regime: `K` of the families of regular terms, `ν` of
  the walks, `ρ` of the reference coefficients, and those of the data of a step.
* `ZeroCouplingSetting.IsLevelStep`: `thm:small-field-step` holds in a setting at every level with
  the constants `α = (ᾱ₀, ᾱ₁, E₀)`, `c_loc`, `γ` and `C`.

## Main statements

* `ZeroCouplingSetting.exists_levelStepNumbers`: there are such numbers for every rate `κ ≥ 2¹⁵`,
  and constants in the regime with `M (ᾱ₀ + ᾱ₁)` as small as one likes, which are the values of the
  theorem (`SmallFieldStepNumbers.IsValues`).
* `ZeroCouplingSetting.IsLevelStep.exists_fluctStep`: for couplings and thresholds of a small step
  (`IsStepRegime`) the fluctuation integral with the cut-off of the construction is one of the
  theorem.

## Implementation notes

* **The potentials do not depend on the torus.**  `𝔫` and `𝒱` are given for `ε^f`, `n` and `j`,
  before the torus `𝕋_m`, the data and the couplings: so the families of two tori are formed with
  the same potentials, as `thm:small-field-step`(ii) asks.
* The bounds `c_J` of `c_Γ` and `γ_J` of `γ` are for the families of order zero of the same step
  ([WL] `lem:zero-coupling-family`), which hold below thresholds that depend on `P₀`; hence `P₀` is
  an argument.
* `M (ᾱ₀ + ᾱ₁) ≤ γ / 8`, as `ᾱ₁ ≤ γ^f/2` and `γ^f ≤ γ/(8M)` (`eq:fluctuation-radius`;
  `SmallFieldStepNumbers.mul_ᾱ₀_add_ᾱ₁_le`).
* **The rate comes before the setting.**  The numbers `𝔰` contain the rate `κ`, and the settings
  of the regime in which the theorem holds depend on it, through the power `M''(κ, B_r)` of `L`
  and the number `M_*(2¹⁰ κ)` of `def:block-size` (upstream's `WalkFamilies.small_field_step`
  gives the least exponent of the block size as an existential number, with no bound in terms of
  `κ`).  The conditions of [WL] make the rate grow with the block size (the recursion of two runs,
  `e^{-2κ} S' ≤ 1/2` with `N_t ≥ 6 m`), so a construction with the rate chosen after the setting
  needs a bound of this exponent in terms of `κ`, which is not stated.

## References

* Core `thm:small-field-step`, `def:step-setting`, `eq:fluctuation-radius`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge RetainedUnit WalkFamilies Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

variable (G L) in
/-- **The numbers of the small-field step which are chosen before the regime** (Core
`thm:small-field-step`): the numbers `K` of the families of regular terms and `ν` of the walks,
`κ ≥ 2^{15}`; numbers `ρ` with which the coefficients of the counterterms are reference coefficients
of the old families; and numbers at which the data of a step exist. -/
structure LevelStepNumbers where
  /-- The numbers of the families of regular terms. -/
  K : RegularFamilyNumbers G L
  /-- The numbers of the setting: those of the walks among them. -/
  ν : SettingNumbers
  /-- The numbers of the reference coefficients. -/
  ρ : RefNumbers
  /-- The radius `r_M` of the coordinates of the step, below which `ε^f` is to be small. -/
  rM : ℝ
  /-- The radius `a^v_0` of the class of the data. -/
  aV0 : ℝ
  /-- The radius `a^v_1` of the class of the data. -/
  aV1 : ℝ
  /-- The number `B₃` of the regularity of the minimal configuration. -/
  B₃ : ℝ
  /-- The bound of the background fields. -/
  εBF : ℝ
  hasNumbers : K.A.HasNumbers ν K.κ
  le_κ : kappaL ≤ K.κ
  rM_pos : 0 < rM
  Ct_pos : 0 < ρ.Ct
  one_le_Cs : 1 ≤ ρ.Cs
  aV1_pos : 0 < aV1
  one_le_B₃ : 1 ≤ B₃
  εBF_pos : 0 < εBF
  stepDataExist : StepDataExist G.lieInput_of_compactSpace L aV0 aV1 B₃ εBF
  /-- The coefficients of the counterterms are reference coefficients of the old families
  (`ZeroCouplingSetting.exists_hasRefCoefficients`). -/
  isRefCoefficient : ∀ {P : ZeroCouplingSetting G L} {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ}
    {j : Fin (n + 1)} {α₀ α₁ E₀ r : ℝ} {ϑ g β : ℕ → ℝ}
    {T : ∀ (i : Fin j) (l : ℕ),
      RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
    0 < α₀ → 0 < α₁ → ∀ hE₀ : 0 < E₀,
      ZeroCouplingSetting.IsOldFamilyChain r g β (ZeroCouplingSetting.stepCutoff ϑ) T →
      P.HasLimitCoefficients ϑ g β j → ∀ l, P.HasRefCoefficients ρ hE₀.le (fun i ↦ T i l) β

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **Core `thm:small-field-step` at the levels of a setting**, with the numbers `𝔰`, the constants
`α = (ᾱ₀, ᾱ₁, E₀)` and `c_loc`, for thresholds `ε^f ≤ γ` with `e^{-(ε^f/g)²/C} ≤ ε^f`.  For each
such `ε^f` and each level `j + 1` there are numbers `𝔫` and potentials `𝒱`, the same for all the
tori `𝕋_m`, all data and all couplings, such that every cut-off gives a step (`FluctStep`), and the
conclusions of the theorem hold for the step (`StepTheorem`) if the data have `ε₁ = 0` and the
cut-off is the same function at every bond. -/
structure IsLevelStep (𝔰 : LevelStepNumbers G L) (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
    (α : RegularFamilyConstants) (cJ γJ cloc γ C : ℝ) : Prop where
  cloc_pos : 0 < cloc
  γ_pos : 0 < γ
  C_pos : 0 < C
  exists_potentials : ∀ εf : ℝ, 0 < εf → εf ≤ γ → ∀ (n j : ℕ) (hj : j ≤ n),
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc
      (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
      𝔫.εf = εf ∧ 𝔫.rM = 𝔰.rM ∧ 𝔫.F.cGam ≤ cJ ∧ 𝔫.γ ≤ γJ ∧
      ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
          𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
        (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
          α.α₀ α.α₁ α.E₀),
        (∀ cut : StepCut (Bd (P.levelSeqDom n m j hj) j) 𝔫.εf,
          Real.exp (-(εf / 𝒞.g) ^ 2 / C) ≤ εf → ∃ X : FluctStep 𝔫 _ 𝒞, X.cut = cut) ∧
        ∀ X : FluctStep 𝔫 _ 𝒞,
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          (D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) → StepTheorem X 𝒱)

/-- **Core `thm:small-field-step` at the levels of the chain**, for a compact connected group with
simple Lie algebra and odd `L ≥ 49`: let `P₀` be constants with the conditions of the grid maps, and
let `κ ≥ 2¹⁵`, `B_r ≥ 1`, `c_J > 0` and `γ_J > 0`.  There are numbers `𝔰` with the constants `P₀`,
the rate `κ` and the number `B_r` such that for every `c > 0`, in every setting of the regime, the
theorem holds at every level (`IsLevelStep`) with constants `α` for which `M (ᾱ₀ + ᾱ₁) ≤ c`, and
with `c_Γ ≤ c_J` and `γ ≤ γ_J` in the numbers of the step; and the constants `α` and `c_loc` are the
values of the theorem (`ᾱ₁ = ½ min {γ^f(M), a₆, b / C₁₈}`, `ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`,
`E₀ = max {1, 3 C_det, 66 d (M + 1)⁴ e^{15κ}}`, `c_loc = c'_loc min {ᾱ₀, γ_κ, c'_Γ} / M²`) for
numbers of the Core with the number `B_r` (`SmallFieldStepNumbers.IsValues`), at the block size
`M = L^e` of the setting and the rate `κ`.  The numbers are upstream's
(`WalkFamilies.small_field_step`), with its two numbers `c'_Γ`. -/
theorem exists_levelStepNumbers [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    (hβb : 0 < P₀.βb) (hgrid : GridGood G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hS (refSeqDom L hL (by omega)))
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) P₀)
    {κ Br cJ γJ : ℝ} (hκ : kappaL ≤ κ) (hBr : 1 ≤ Br) (hcJ : 0 < cJ) (hγJ : 0 < γJ) :
    ∃ 𝔰 : LevelStepNumbers G L, 𝔰.K.P₀ = P₀ ∧ 𝔰.K.κ = κ ∧ 𝔰.K.A.Br = Br ∧ ∀ c > (0 : ℝ),
      ∀ᶠ P : ZeroCouplingSetting G L in regime G L, ∃ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e)
        (α : RegularFamilyConstants) (cloc γ C : ℝ),
        (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C ∧
        ∃ 𝔑 : SmallFieldStepNumbers, 𝔑.Br = Br ∧
          𝔑.IsValues L ((L : ℝ) ^ P.e) κ α.E₀ α.α₀ α.α₁ ∧ cloc = 𝔑.cloc L ((L : ℝ) ^ P.e) := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨ρ, ha₆', hC₂₀, hδ₆, hCt, hCs, hpol, href⟩ := exists_hasRefCoefficients hL h3 hsimple hP₀
  obtain ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, hrM, hcΓ', hFJ, hcA, hCA, ha₆, hb,
    hC₁₈, haV1, hB₃, hεBF, hData, H⟩ :=
    small_field_step G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hsimple.simpleLie _) (refSeqDom L hL h3) h49 P₀ hP₀
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
      ρ ha₆' hC₂₀ hδ₆ hCt hCs hpol P₀.βb hβb le_rfl cJ hcJ
  obtain ⟨mw, H⟩ := H RW₀ le_rfl
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, H⟩ := H mw le_rfl
  obtain ⟨ν, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hK⟩ :=
    exists_regularFamilyNumbers h3 hP₀ hβb le_rfl RW₀ mw hδ₁
  obtain ⟨q, H⟩ := H ν h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨K, rfl, rfl, hKBr, hKν⟩ := hK hκ hBr
  refine ⟨⟨K, ν, ρ, rM, aV0, aV1, B₃, εBF, hKν, hκ, hrM, hCt, hCs, haV1, hB₃, hεBF,
    hData, href rfl⟩, rfl, rfl, hKBr, fun c hc ↦ ?_⟩
  subst hKBr
  let γ := min (min γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * K.κ)))) (min (min c 1) γJ)
  have hγ : 0 < γ :=
    lt_min (lt_min hγ₀ (mul_pos hcrl (Real.exp_pos _))) (lt_min (lt_min hc one_pos) hγJ)
  have hγc : γ ≤ min c 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨m₀, H⟩ := H K.κ hκ γ hγ ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _)) K.A.Br hBr
  filter_upwards [eventually_blockThreshold_le K.A, eventually_le_pow_e G L (L ^ m₀)] with P hM hm₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hM1 : (1 : ℝ) ≤ (L : ℝ) ^ P.e := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hM0 : (0 : ℝ) < (L : ℝ) ^ P.e := by linarith
  have hd : 0 < Module.finrank ℝ (JacReal.VR G.lieInput_of_compactSpace) := by
    have := (hsimple.lieAlgebra_isSimple G.lieInput_of_compactSpace).nontrivial
    rw [← (GaugeGroup.LieSpace.equivLieSubmodule G.lieInput_of_compactSpace).finrank_eq]
    exact Module.finrank_pos
  -- The numbers of upstream's theorem; its number `b` is the quotient `b / C₁₈` of the Core.
  let 𝔑 : SmallFieldStepNumbers :=
    { CA := CA
      cΓ' := F.cGam'
      γ := γ
      cΓloc := cΓ
      cloc' := cs
      a₆ := a₆
      b := b * C₁₈
      C₁₈ := C₁₈
      Br := K.A.Br
      d := Module.finrank ℝ (JacReal.VR G.lieInput_of_compactSpace)
      CD := countND F.RW * F.CL
      CA_nonneg := hCA
      cΓ'_pos := hcΓ'
      γ_pos := hγ
      γ_le_one := hγc.trans (min_le_right _ _)
      cΓloc_pos := hcΓ
      cloc'_pos := hcs
      a₆_pos := ha₆
      b_pos := mul_pos hb hC₁₈
      C₁₈_pos := hC₁₈
      one_le_Br := hBr
      d_pos := hd
      CD_nonneg := mul_nonneg (by unfold countND; positivity) F.CL_nonneg }
  have hα₁ : 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e) = stepα₁ (gamF CA L ((L : ℝ) ^ P.e) F.cGam' γ
      (cs * min γ cΓ / ((L : ℝ) ^ P.e) ^ (2 : ℕ))) a₆ b := by
    change stepα₁ _ a₆ (b * C₁₈ / C₁₈) = _
    rw [mul_div_cancel_right₀ _ hC₁₈.ne']
    rfl
  let α : RegularFamilyConstants :=
    ⟨𝔑.ᾱ₀ L ((L : ℝ) ^ P.e), 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e), 𝔑.E₀ L ((L : ℝ) ^ P.e) K.κ,
      𝔑.ᾱ₀_pos hL0 hM0, 𝔑.ᾱ₁_pos hL0 hM0, one_pos.trans_le 𝔑.one_le_E₀⟩
  obtain ⟨C₁₀, εf₀, hC₁₀, hεf₀, H⟩ := H P.e ((Nat.pow_le_pow_iff_right (by omega)).1 hm₀) α.α₀ α.α₁
    α.E₀ (𝔑.cloc L ((L : ℝ) ^ P.e)) hα₁ rfl (𝔑.E₀_eq_stepE₀ F rfl L P.e K.κ) rfl
  let C := c11n cA α.E₀ K.κ L ((L : ℝ) ^ P.e) C₁₀ q
  have hC : 0 < C := lt_max_of_lt_right (lt_max_of_lt_right (by positivity))
  refine ⟨hM, α, _, min εf₀ (PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * K.κ)) / C), C, ?_,
    ⟨𝔑.cloc_pos hL0 hM0, lt_min hεf₀ (div_pos (mul_pos PolymerGrid.c7_pos (Real.exp_pos _)) hC),
      hC, ?_⟩, 𝔑, rfl, 𝔑.isValues _ _ _, rfl⟩
  · have h := 𝔑.mul_ᾱ₀_add_ᾱ₁_le hL0 hM1
    have hγ' : γ ≤ c := hγc.trans (min_le_left _ _)
    change (L : ℝ) ^ P.e * (𝔑.ᾱ₀ L ((L : ℝ) ^ P.e) + 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e)) ≤ c
    change _ ≤ γ / 8 at h
    linarith
  intro εf hεf hεfγ n j hj
  obtain ⟨𝔫, 𝒱, h𝔫γ, h𝔫ε, h𝔫F, h𝔫r, -, -, -, hrad, hstep, hthm⟩ :=
    H εf hεf (hεfγ.trans (min_le_left _ _)) (n + 1) j
  refine ⟨𝔫, 𝒱, h𝔫ε, h𝔫r, h𝔫F ▸ hFJ, h𝔫γ ▸ (min_le_right _ _).trans (min_le_right _ _),
    fun m D hD 𝒞 ↦ ⟨fun cut hexp ↦ ?_, fun X ↦ ⟨(hrad X).1, (hrad X).2, fun h0 hcut ↦ ?_⟩⟩⟩
  · have hT := P.isTorus_levelStepGeometry hKν hM α.α₀_pos n m j hj D hD
    refine hstep _ 𝒞 (isInner_univ (hT.Ω _ le_rfl)) (bStarΛ_univ _ _).symm cut ?_ hexp
    have h := hεfγ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at h
  · exact hthm _ 𝒞 X (P.isTorus_levelStepGeometry _ _ _ _ _ _ _ _ _) rfl h0 hcut

/-- **The step with the cut-off of the construction**: if the theorem holds at the levels of a
setting with `γ` and `C`, then for thresholds `ϑ` and couplings `g` of a small step
(`IsStepRegime`) and each level `j + 1` the numbers `𝔫` and potentials `𝒱` for `ε^f = ϑ_j`, which
depend on neither the torus nor the couplings, give a step with the cut-off `stepCutoff ϑ j` at
every bond, for all data; and for data with `ε₁ = 0` the conclusions of `thm:small-field-step`
hold. -/
theorem IsLevelStep.exists_fluctStep {P : ZeroCouplingSetting G L} {𝔰 : LevelStepNumbers G L}
    {hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e} {α : RegularFamilyConstants} {cJ γJ cloc γ C : ℝ}
    (h : P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C) {ϑ : ℕ → ℝ} {n j : ℕ} (hj : j ≤ n)
    (hϑ : 0 < ϑ j) (hϑγ : ϑ j ≤ γ) :
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ 𝔰.ν 𝔰.K.κ α.α₀ 𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF cloc
      (n + 1) j P.e 𝔰.ρ α.α₀ α.α₁ α.E₀),
      𝔫.εf = ϑ j ∧ 𝔫.rM = 𝔰.rM ∧ 𝔫.F.cGam ≤ cJ ∧ 𝔫.γ ≤ γJ ∧
      ∀ (m : ℕ) (D : StepData G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)
          𝔰.aV0 𝔰.aV1 𝔰.B₃ 𝔰.εBF) (hD : 𝔰.B₃ * D.ε₁ ≤ cloc)
        (𝒞 : StepCouplings 𝔰.ρ (P.levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD)
          α.α₀ α.α₁ α.E₀) {g : ℕ → ℝ}, IsStepRegime γ C ϑ g → 𝒞.g = g j →
        ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          (D.ε₁ = 0 → StepTheorem X 𝒱) := by
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, H⟩ := h.exists_potentials (ϑ j) hϑ hϑγ n j hj
  refine ⟨𝔫, 𝒱, hε, hr, hF, hγ, fun m D hD 𝒞 g hg hgj ↦ ?_⟩
  obtain ⟨hex, hX⟩ := H m D hD 𝒞
  have hcutoff : IsStepCutoff (stepCutoff ϑ j) 𝔫.εf := by
    rw [hε]
    exact isStepCutoff_stepCutoff hϑ
  obtain ⟨X, hcut⟩ := hex (hcutoff.toStepCut (stepCutoff_mem_Icc ϑ j) _)
    (by rw [hgj]; exact hg.exp_le j)
  have hχ (b) : X.cut.χ b = stepCutoff ϑ j := by rw [hcut]; rfl
  exact ⟨X, hχ, (hX X).1, (hX X).2.1, fun h0 ↦ (hX X).2.2 h0 ⟨_, hχ⟩⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
