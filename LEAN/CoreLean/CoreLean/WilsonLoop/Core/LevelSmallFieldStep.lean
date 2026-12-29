module

public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.LevelStepData
public import CoreLean.WilsonLoop.Core.SmallFieldFromPinned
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
* `levelStepGamma`: the number `γ = min {γ₀, c_rl e^{-2¹⁷ κ}, c, 1, γ_J}` of the local domains at
  the levels.

## Main statements

* `posLog_inv_levelStepGamma_le`: `log⁺ γ⁻¹ ≤ K₀ + 2¹⁷ κ + log⁺ c⁻¹` for that number.
* `ZeroCouplingSetting.exists_isLevelStep_of_smallFieldFrom`: the theorem at the levels of a
  setting follows from the conclusions of upstream's theorem at its block size.
* `ZeroCouplingSetting.exists_levelStepNumbers`: there are such numbers for every rate `κ ≥ 2¹⁵`,
  and constants in the regime with `M (ᾱ₀ + ᾱ₁)` as small as one likes, which are the values of the
  theorem (`SmallFieldStepNumbers.IsValues`).
* `ZeroCouplingSetting.exists_levelStepNumbers_threshold`: the same at every setting with
  `L^e ≥ C (1 + κ + log B_r + log⁺ c⁻¹)`, for a number `C` chosen before `κ` and `B_r`.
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
* **The threshold of the block size.**  The numbers `𝔰` contain the rate `κ`, and the settings in
  which the theorem holds depend on it, through the power `M''(κ, B_r)` of `L` and the number
  `M_*(2¹⁰ κ)` of `def:block-size`.  The Core defines both as least powers of `L` with explicit
  conditions, at most linear in `κ`, `log B_r` and `log γ_κ⁻¹` (Core `thm:small-field-step`, "The
  numbers"; `thm:fluctuation-integral`, the number `M'(κ)`; `eq:block-size`), and [WL]
  (`app:conditions`, stage 3) uses this growth to choose the rate after the block size
  (`e^{-2κ} S' ≤ 1/2` with `N_t ≥ 6 m`).  The Core's statement of the theorem gives `M''(κ, B_r)`
  existentially, and so does upstream's `WalkFamilies.small_field_step` for the exponent of the
  block size, a number after `κ`; the bound is in the Core's proof, which defines `M''(κ, B_r)`
  (upstream issue MathePhysics#69).  `exists_levelStepNumbers` follows upstream's statement;
  `exists_levelStepNumbers_threshold` has the bound, from `small_field_step_linear` and
  `BlockSizeData.Mstar_le_affine`.

## References

* Core `thm:small-field-step`, `def:step-setting`, `eq:fluctuation-radius`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator
open scoped Real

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

/-- **The number `γ` of the local domains at the levels of the chain** (Core
`thm:small-field-step`, the number `γ_κ`): `γ = min {γ₀, c_rl e^{-128 · 2¹⁰ κ}, c, 1, γ_J}`, below
the bounds `γ₀` and `c_rl e^{-128 · 2¹⁰ κ}` of upstream's `WalkFamilies.small_field_step`, a
smallness `c` of `M (ᾱ₀ + ᾱ₁)`, `1`, and the bound `γ_J` of the families of order zero.  The Core
takes `γ_κ`, with `log γ_κ⁻¹ = 2¹⁷ κ + O(1)`; here `log⁺ γ⁻¹ ≤ 2¹⁷ κ + O(1) + log⁺ c⁻¹`
(`posLog_inv_levelStepGamma_le`). -/
def levelStepGamma (γ₀ crl c γJ κ : ℝ) : ℝ :=
  min (min γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)))) (min (min c 1) γJ)

section levelStepGamma

variable {γ₀ crl c γJ : ℝ} (κ : ℝ)

theorem levelStepGamma_pos (hγ₀ : 0 < γ₀) (hcrl : 0 < crl) (hc : 0 < c) (hγJ : 0 < γJ) :
    0 < levelStepGamma γ₀ crl c γJ κ :=
  lt_min (lt_min hγ₀ (mul_pos hcrl (Real.exp_pos _))) (lt_min (lt_min hc one_pos) hγJ)

theorem levelStepGamma_le_γ₀ : levelStepGamma γ₀ crl c γJ κ ≤ γ₀ :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem levelStepGamma_le_mul_exp :
    levelStepGamma γ₀ crl c γJ κ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem levelStepGamma_le_min_one : levelStepGamma γ₀ crl c γJ κ ≤ min c 1 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem levelStepGamma_le_γJ : levelStepGamma γ₀ crl c γJ κ ≤ γJ :=
  (min_le_right _ _).trans (min_le_right _ _)

/-- **`log⁺ γ⁻¹ ≤ log⁺ γ₀⁻¹ + log⁺ c_rl⁻¹ + log⁺ γ_J⁻¹ + 2¹⁷ κ + log⁺ c⁻¹`** for the number `γ` of
the local domains at the levels (`levelStepGamma`), `κ ≥ 0`: it grows at most linearly in `κ` and
`log⁺ c⁻¹`, as the Core's `log γ_κ⁻¹ = 2¹⁷ κ + O(1)` (`thm:small-field-step`). -/
theorem posLog_inv_levelStepGamma_le {κ : ℝ} (hκ : 0 ≤ κ) :
    log⁺ (levelStepGamma γ₀ crl c γJ κ)⁻¹ ≤
      log⁺ γ₀⁻¹ + log⁺ crl⁻¹ + log⁺ γJ⁻¹ + 2 ^ 17 * κ + log⁺ c⁻¹ := by
  have e : -128 * (2 ^ (10 : ℕ) * κ) = -(2 ^ 17 * κ) := by ring
  have h₁ := Real.posLog_inv_min_le (min γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ))))
    (min (min c 1) γJ)
  have h₂ := Real.posLog_inv_min_le γ₀ (crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)))
  have h₃ := Real.posLog_inv_min_le (min c 1) γJ
  have h₄ := Real.posLog_inv_min_le c 1
  have h₅ := Real.posLog_inv_mul_exp_neg_le crl (x := 2 ^ 17 * κ) (by positivity)
  rw [← e] at h₅
  rw [inv_one, Real.posLog_one] at h₄
  unfold levelStepGamma
  linarith only [h₁, h₂, h₃, h₄, h₅]

end levelStepGamma

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **Core `thm:small-field-step` at the levels of a setting**, with the numbers `𝔰`, the constants
`α = (ᾱ₀, ᾱ₁, E₀)` and `c_loc`, for thresholds `ε^f ≤ γ` with `e^{-(ε^f/g)²/C} ≤ ε^f`.  For each
such `ε^f` and each level `j + 1` there are numbers `𝔫` and potentials `𝒱`, the same for all the
tori `𝕋_m`, all data and all couplings, such that for couplings with full old families
(`OldFamily.IsFull`: families of regular terms, as Core `def:old-terms`(i) asks) every cut-off
gives a step (`FluctStep`), and the conclusions of the theorem hold for the step (`StepTheorem`) if
the data have `ε₁ = 0` and the cut-off is the same function at every bond. Every step has the radii
`(ᾱ₀, ᾱ₁)` and the constant `E₀`. -/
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
        ((∀ i, (𝒞.T i).IsFull) → ∀ cut : StepCut (Bd (P.levelSeqDom n m j hj) j) 𝔫.εf,
          Real.exp (-(εf / 𝒞.g) ^ 2 / C) ≤ εf → ∃ X : FluctStep 𝔫 _ 𝒞, X.cut = cut) ∧
        ∀ X : FluctStep 𝔫 _ 𝒞,
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          ((∀ i, (𝒞.T i).IsFull) → D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) →
            StepTheorem X 𝒱)

/-- **The theorem at the levels of a setting from its conclusions at the block size** (Core
`thm:small-field-step`): if the conclusions of upstream's theorem hold from the block size `L^{m₀}`
on (`SmallFieldFrom`), with `m₀ ≤ e`, for numbers `𝔰` and upstream's numbers with `c_Γ ≤ c_J`, at a
number `γ ≤ min {c, 1, γ_J}` of the local domains, then the theorem holds at every level of the
setting (`IsLevelStep`) with constants `α` for which `M (ᾱ₀ + ᾱ₁) ≤ c`, and `α` and `c_loc` are the
values of the theorem for numbers of the Core with the number `B_r` of `𝔰`. The block side is at
least `7`, which upstream's radii of the fluctuation space (`spaceRadii`) need. -/
theorem exists_isLevelStep_of_smallFieldFrom (hsimple : G.IsSimple) (hL7 : 7 ≤ L)
    {𝔰 : LevelStepNumbers G L}
    (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e) {F : ActNums} {mF : ℕ} {cA CA a₆ b C₁₈ cΓ cs : ℝ}
    {q : ℕ} {m₀ : ℕ} {cJ γJ γ c : ℝ} (hcΓ' : 0 < F.cGam') (hFJ : F.cGam ≤ cJ) (ha₆ : 0 < a₆)
    (hb : 0 < b) (hC₁₈ : 0 < C₁₈) (hcΓ : 0 < cΓ) (hcs : 0 < cs) (hγ : 0 < γ)
    (hγc : γ ≤ min c 1) (hγJ : γ ≤ γJ)
    (H : WalkFamilies.SmallFieldFrom G.lieInput_of_compactSpace
      (refSeqDom L P.odd_L 𝔰.K.A.three_le_L) 𝔰.K.P₀ F mF cA CA 𝔰.rM 𝔰.ρ a₆ b C₁₈ 𝔰.aV0 𝔰.aV1
      𝔰.B₃ 𝔰.εBF cΓ cs 𝔰.ν q 𝔰.K.κ γ 𝔰.K.A.Br m₀) (hm₀ : m₀ ≤ P.e) :
    ∃ (α : RegularFamilyConstants) (cloc γ' C : ℝ),
      (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ P.IsLevelStep 𝔰 hM α cJ γJ cloc γ' C ∧
      ∃ 𝔑 : SmallFieldStepNumbers, 𝔑.Br = 𝔰.K.A.Br ∧
        𝔑.IsValues L ((L : ℝ) ^ P.e) 𝔰.K.κ α.E₀ α.α₀ α.α₁ ∧ cloc = 𝔑.cloc L ((L : ℝ) ^ P.e) := by
  have h3 : 3 ≤ L := 𝔰.K.A.three_le_L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hM1 : (1 : ℝ) ≤ (L : ℝ) ^ P.e := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hM0 : (0 : ℝ) < (L : ℝ) ^ P.e := by linarith
  have hd : 0 < Module.finrank ℝ (JacReal.VR G.lieInput_of_compactSpace) := by
    have := (hsimple.lieAlgebra_isSimple G.lieInput_of_compactSpace).nontrivial
    rw [← (GaugeGroup.LieSpace.equivLieSubmodule G.lieInput_of_compactSpace).finrank_eq]
    exact Module.finrank_pos
  have hCA : 0 ≤ CA := zero_le_two.trans H.cA_pos_two_le_CA.2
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
      Br := 𝔰.K.A.Br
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
      one_le_Br := 𝔰.K.A.one_le_Br
      d_pos := hd
      CD_nonneg := mul_nonneg (by unfold countND; positivity) F.CL_nonneg }
  have hα₁ : 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e) = stepα₁ (gamF CA L ((L : ℝ) ^ P.e) F.cGam' γ
      (cs * min γ cΓ / ((L : ℝ) ^ P.e) ^ (2 : ℕ))) a₆ b := by
    change stepα₁ _ a₆ (b * C₁₈ / C₁₈) = _
    rw [mul_div_cancel_right₀ _ hC₁₈.ne']
    rfl
  let α : RegularFamilyConstants :=
    ⟨𝔑.ᾱ₀ L ((L : ℝ) ^ P.e), 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e), 𝔑.E₀ L ((L : ℝ) ^ P.e) 𝔰.K.κ,
      𝔑.ᾱ₀_pos hL0 hM0, 𝔑.ᾱ₁_pos hL0 hM0, one_pos.trans_le 𝔑.one_le_E₀⟩
  obtain ⟨𝔫, εf₀, hεf₀, hC₁₀, h𝔫F, h𝔫r, -, -, h𝔫γ, -, H⟩ :=
    H.exists_pinned hL7 𝔰.K.A.one_le_Br hm₀ α.α₁_pos hα₁ rfl
      (𝔑.E₀_eq_stepE₀ F rfl L P.e 𝔰.K.κ) rfl
  let C := c11n cA α.E₀ 𝔰.K.κ L ((L : ℝ) ^ P.e) 𝔫.C₁₀ q
  have hC : 0 < C := lt_max_of_lt_right (lt_max_of_lt_right (by positivity))
  refine ⟨α, _, min εf₀ (PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * 𝔰.K.κ)) / C), C, ?_,
    ⟨𝔑.cloc_pos hL0 hM0, lt_min hεf₀ (div_pos (mul_pos PolymerGrid.c7_pos (Real.exp_pos _)) hC),
      hC, ?_⟩, 𝔑, rfl, 𝔑.isValues _ _ _, rfl⟩
  · have h := 𝔑.mul_ᾱ₀_add_ᾱ₁_le hL0 hM1
    have hγ' : γ ≤ c := hγc.trans (min_le_left _ _)
    change (L : ℝ) ^ P.e * (𝔑.ᾱ₀ L ((L : ℝ) ^ P.e) + 𝔑.ᾱ₁ L ((L : ℝ) ^ P.e)) ≤ c
    change _ ≤ γ / 8 at h
    linarith
  intro εf hεf hεfγ n j hj
  obtain ⟨𝒱, H⟩ := H (n + 1) j
  have h1 : εf ≤ εf₀ := hεfγ.trans (min_le_left _ _)
  obtain ⟨hrad, hstep, hthm⟩ := H εf hεf h1
  refine ⟨𝔫.withThreshold εf, 𝒱.pots hεf h1, rfl, h𝔫r, h𝔫F ▸ hFJ, h𝔫γ ▸ hγJ,
    fun m D hD 𝒞 ↦ ⟨fun hful cut hexp ↦ ?_, fun X ↦ ⟨(hrad X).1, (hrad X).2,
      fun hful h0 hcut ↦ ?_⟩⟩⟩
  · have hT := P.isTorus_levelStepGeometry 𝔰.hasNumbers hM α.α₀_pos n m j hj D hD
    refine hstep _ 𝒞 hful (isInner_univ (hT.Ω _ le_rfl)) (bStarΛ_univ _ _).symm cut ?_ hexp
    have h := hεfγ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at h
  · exact hthm _ 𝒞 X hful (P.isTorus_levelStepGeometry _ _ _ _ _ _ _ _ _) rfl h0 hcut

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
(`WalkFamilies.small_field_step`), with its two numbers `c'_Γ`.  The threshold of the block size
in the regime depends on `κ`, `B_r` and `c`; `exists_levelStepNumbers_threshold` bounds it. -/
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
  obtain ⟨rM, hrM, -, H⟩ :=
    small_field_step G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hsimple.simpleLie _) (refSeqDom L hL h3) h49 P₀ hP₀
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
      ρ ha₆' hC₂₀ hδ₆ hCt hCs hpol P₀.βb hβb le_rfl
  obtain ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, hF, ha₆, hb, hC₁₈, haV1, hB₃, hεBF, -,
    hData, -, H⟩ := H cJ hcJ 1 one_pos 0
  obtain ⟨mF, -, H⟩ := H 0
  obtain ⟨mw, H⟩ := H RW₀ le_rfl
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, H⟩ := H mw le_rfl
  obtain ⟨ν, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hK⟩ :=
    exists_regularFamilyNumbers h3 hP₀ hβb le_rfl RW₀ mw hδ₁
  obtain ⟨q, H⟩ := H ν h₁ h₂ h₃ h₄ h₅ h₆
  obtain ⟨K, rfl, rfl, hKBr, hKν⟩ := hK hκ hBr
  let 𝔰 : LevelStepNumbers G L := ⟨K, ν, ρ, rM, aV0, aV1, B₃, εBF, hKν, hκ, hrM, hCt, hCs, haV1,
    hB₃, hεBF, hData, href rfl⟩
  refine ⟨𝔰, rfl, rfl, hKBr, fun c hc ↦ ?_⟩
  subst hKBr
  have hγ := levelStepGamma_pos K.κ hγ₀ hcrl hc hγJ
  obtain ⟨m₀, H⟩ := H K.κ hκ _ hγ (levelStepGamma_le_γ₀ _) (levelStepGamma_le_mul_exp _) K.A.Br hBr
  filter_upwards [eventually_blockThreshold_le K.A, eventually_le_pow_e G L (L ^ m₀)] with P hM hm₀
  exact ⟨hM, P.exists_isLevelStep_of_smallFieldFrom (𝔰 := 𝔰) hsimple (by omega) hM hF.cGam'_pos
    hF.cGam_le_bound ha₆ hb hC₁₈ hcΓ hcs hγ (levelStepGamma_le_min_one _)
    (levelStepGamma_le_γJ _) H ((Nat.pow_le_pow_iff_right (by omega)).1 hm₀)⟩

/-- **Core `thm:small-field-step` at the levels of the chain, with the threshold of the block
size**: `exists_levelStepNumbers`, in which the settings are those whose block size satisfies
`L^e ≥ C (1 + κ + log B_r + log⁺ c⁻¹)`, for a number `C` chosen before the rate `κ` and the number
`B_r`.  It is the growth of the block size `M''(κ, B_r)` of the theorem and of `M_*(2¹⁰ κ)` of
`def:block-size` (`small_field_step_linear`, `BlockSizeData.Mstar_le_affine`), with which
[WL] (`app:conditions`, stage 3) chooses the rate after the block size. -/
theorem exists_levelStepNumbers_threshold [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (hsimple : G.IsSimple) {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    (hβb : 0 < P₀.βb) (hgrid : GridGood G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hS (refSeqDom L hL (by omega)))
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) P₀)
    {cJ γJ : ℝ} (hcJ : 0 < cJ) (hγJ : 0 < γJ) :
    ∃ Cth : ℝ, ∀ {κ Br : ℝ}, kappaL ≤ κ → 1 ≤ Br →
      ∃ 𝔰 : LevelStepNumbers G L, 𝔰.K.P₀ = P₀ ∧ 𝔰.K.κ = κ ∧ 𝔰.K.A.Br = Br ∧ ∀ c > (0 : ℝ),
        ∀ P : ZeroCouplingSetting G L, Cth * (1 + κ + Real.log Br + log⁺ c⁻¹) ≤ (L : ℝ) ^ P.e →
        ∃ (hM : 𝔰.K.A.blockThreshold ≤ L ^ P.e) (α : RegularFamilyConstants) (cloc γ C : ℝ),
          (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c ∧ P.IsLevelStep 𝔰 hM α cJ γJ cloc γ C ∧
          ∃ 𝔑 : SmallFieldStepNumbers, 𝔑.Br = Br ∧
            𝔑.IsValues L ((L : ℝ) ^ P.e) κ α.E₀ α.α₀ α.α₁ ∧
            cloc = 𝔑.cloc L ((L : ℝ) ^ P.e) := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨ρ, ha₆', hC₂₀, hδ₆, hCt, hCs, hpol, href⟩ := exists_hasRefCoefficients hL h3 hsimple hP₀
  obtain ⟨rM, hrM, -, H⟩ :=
    small_field_step_linear G G.lieInput_of_compactSpace G.isClosed_mats
      G.isConnected_carrier (hsimple.simpleLie _) (refSeqDom L hL h3) h49 P₀ hP₀
      (SFBounds.one_le_hS _ (SeqDom.three_le_L _)) hgrid
      ρ ha₆' hC₂₀ hδ₆ hCt hCs hpol P₀.βb hβb le_rfl
  obtain ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, hF, ha₆, hb, hC₁₈, haV1, hB₃, hεBF, -,
    hData, -, H⟩ := H cJ hcJ 1 one_pos 0
  obtain ⟨mF, -, H⟩ := H 0
  obtain ⟨mw, H⟩ := H RW₀ le_rfl
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, H⟩ := H mw le_rfl
  obtain ⟨ν, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hK⟩ :=
    exists_regularFamilyNumbers h3 hP₀ hβb le_rfl RW₀ mw hδ₁
  obtain ⟨q, CM, hCM0, H⟩ := H ν h₁ h₂ h₃ h₄ h₅ h₆
  -- The bound `L^e ≥ Cth X`, `X = 1 + κ + log B_r + log⁺ c⁻¹`, gives the threshold `a₀ + a₁ κ` of
  -- the pair setting (`blockThreshold_le_affine`) and upstream's threshold
  -- `CM (1 + κ + log B_r + log⁺ γ⁻¹)` at `γ = levelStepGamma γ₀ c_rl c γ_J κ`, for which
  -- `log⁺ γ⁻¹ ≤ K₀ + 2¹⁷ κ + log⁺ c⁻¹` (`posLog_inv_levelStepGamma_le`).
  set K₀ := log⁺ γ₀⁻¹ + log⁺ crl⁻¹ + log⁺ γJ⁻¹ with hK₀e
  set a₀ : ℝ := L * max 1 (ν.block.threshold 0) + 2 * (27 + L) * L ^ ν.mc with ha₀e
  set a₁ : ℝ := L * 2 ^ 24 / ν.block.rates.δM with ha₁e
  have hK₀ : 0 ≤ K₀ := by
    rw [hK₀e]
    exact add_nonneg (add_nonneg Real.posLog_nonneg Real.posLog_nonneg) Real.posLog_nonneg
  have ha₀ : 0 ≤ a₀ := by
    rw [ha₀e]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (le_max_left _ _)))
      (by positivity)
  have ha₁ : 0 ≤ a₁ := by
    have := ν.block.rates.δM_pos
    rw [ha₁e]
    positivity
  refine ⟨max CM 0 * (1 + K₀ + 2 ^ 17) + (a₀ + a₁), fun {κ Br} hκ hBr ↦ ?_⟩
  obtain ⟨K, rfl, rfl, hKBr, hKν⟩ := hK hκ hBr
  let 𝔰 : LevelStepNumbers G L := ⟨K, ν, ρ, rM, aV0, aV1, B₃, εBF, hKν, hκ, hrM, hCt, hCs, haV1,
    hB₃, hεBF, hData, href rfl⟩
  refine ⟨𝔰, rfl, rfl, hKBr, fun c hc P hP ↦ ?_⟩
  subst hKBr
  have hκ0 : 0 ≤ K.κ := le_trans (by unfold kappaL; positivity) hκ
  have hlBr : 0 ≤ Real.log K.A.Br := Real.log_nonneg hBr
  have hc' := Real.posLog_nonneg (x := c⁻¹)
  set X := 1 + K.κ + Real.log K.A.Br + log⁺ c⁻¹ with hXe
  rw [add_mul] at hP
  have hX1 : 1 ≤ X := by linarith only [hXe, hκ0, hlBr, hc']
  have hXκ : K.κ ≤ X := by linarith only [hXe, hlBr, hc']
  have hCX : 0 ≤ max CM 0 * (1 + K₀ + 2 ^ 17) * X :=
    mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith only [hK₀])) (by linarith only [hX1])
  have hAX : 0 ≤ (a₀ + a₁) * X := mul_nonneg (add_nonneg ha₀ ha₁) (by linarith only [hX1])
  -- the threshold of the numbers of the pair setting
  have hM : K.A.blockThreshold ≤ L ^ P.e := by
    have hT := hKν.blockThreshold_le_affine
    rw [← ha₁e] at hT
    have h₀ := mul_le_mul_of_nonneg_left hX1 ha₀
    have h₁ := mul_le_mul_of_nonneg_left hXκ ha₁
    have hT' : (K.A.blockThreshold : ℝ) ≤ (a₀ + a₁) * X := by linarith only [hT, ha₀e, h₀, h₁]
    exact_mod_cast hT'.trans ((le_add_of_nonneg_left hCX).trans hP)
  -- upstream's threshold at `γ`
  have hγ := levelStepGamma_pos K.κ hγ₀ hcrl hc hγJ
  have hCM : CM * (1 + K.κ + Real.log K.A.Br + log⁺ (levelStepGamma γ₀ crl c γJ K.κ)⁻¹) ≤
      (L : ℝ) ^ P.e := by
    have hlogγ := posLog_inv_levelStepGamma_le (γ₀ := γ₀) (crl := crl) (c := c) (γJ := γJ) hκ0
    have hY : 0 ≤ 1 + K.κ + Real.log K.A.Br + log⁺ (levelStepGamma γ₀ crl c γJ K.κ)⁻¹ := by
      linarith only [Real.posLog_nonneg (x := (levelStepGamma γ₀ crl c γJ K.κ)⁻¹), hκ0, hlBr]
    have hYX : 1 + K.κ + Real.log K.A.Br + log⁺ (levelStepGamma γ₀ crl c γJ K.κ)⁻¹ ≤
        (1 + K₀ + 2 ^ 17) * X := by
      linarith only [mul_le_mul_of_nonneg_left hX1 hK₀,
        mul_le_mul_of_nonneg_left hXκ (by norm_num : (0 : ℝ) ≤ 2 ^ 17), hXe, hK₀e, hlogγ]
    calc CM * (1 + K.κ + Real.log K.A.Br + log⁺ (levelStepGamma γ₀ crl c γJ K.κ)⁻¹)
        ≤ max CM 0 * (1 + K.κ + Real.log K.A.Br + log⁺ (levelStepGamma γ₀ crl c γJ K.κ)⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hY
      _ ≤ max CM 0 * ((1 + K₀ + 2 ^ 17) * X) :=
          mul_le_mul_of_nonneg_left hYX (le_max_right _ _)
      _ ≤ _ := by rw [← mul_assoc]; exact (le_add_of_nonneg_right hAX).trans hP
  obtain ⟨m₀, hm₀, H⟩ :=
    H K.κ hκ _ hγ (levelStepGamma_le_γ₀ _) (levelStepGamma_le_mul_exp _) K.A.Br hBr
  -- `L^{m₀} ≤ C_M (1 + κ + log B_r + log γ⁻¹) ≤ L^e`
  have hle : (L : ℝ) ^ m₀ ≤ (L : ℝ) ^ P.e := by
    refine hm₀.trans (le_trans ?_ hCM)
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCM0.le
    exact le_max_right _ _
  exact ⟨hM, P.exists_isLevelStep_of_smallFieldFrom (𝔰 := 𝔰) hsimple (by omega) hM hF.cGam'_pos
    hF.cGam_le_bound ha₆ hb hC₁₈ hcΓ hcs hγ (levelStepGamma_le_min_one _)
    (levelStepGamma_le_γJ _) H
    ((pow_le_pow_iff_right₀ (by exact_mod_cast (by omega : 1 < L))).1 hle)⟩

/-- **The step with the cut-off of the construction**: if the theorem holds at the levels of a
setting with `γ` and `C`, then for thresholds `ϑ` and couplings `g` of a small step
(`IsStepRegime`) and each level `j + 1` the numbers `𝔫` and potentials `𝒱` for `ε^f = ϑ_j`, which
depend on neither the torus nor the couplings, give a step with the cut-off `stepCutoff ϑ j` at
every bond, for all data and couplings with full old families; and for data with `ε₁ = 0` the
conclusions of `thm:small-field-step` hold. -/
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
        (∀ i, (𝒞.T i).IsFull) →
        ∃ X : FluctStep 𝔫 _ 𝒞, (∀ b, X.cut.χ b = stepCutoff ϑ j) ∧
          X.SpaceRadii 𝔰.K.A.Br α.α₀ α.α₁ ∧ (∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = α.E₀) ∧
          (D.ε₁ = 0 → StepTheorem X 𝒱) := by
  obtain ⟨𝔫, 𝒱, hε, hr, hF, hγ, H⟩ := h.exists_potentials (ϑ j) hϑ hϑγ n j hj
  refine ⟨𝔫, 𝒱, hε, hr, hF, hγ, fun m D hD 𝒞 g hg hgj hful ↦ ?_⟩
  obtain ⟨hex, hX⟩ := H m D hD 𝒞
  have hcutoff : IsStepCutoff (stepCutoff ϑ j) 𝔫.εf := by
    rw [hε]
    exact isStepCutoff_stepCutoff hϑ
  obtain ⟨X, hcut⟩ := hex hful (hcutoff.toStepCut (stepCutoff_mem_Icc ϑ j) _)
    (by rw [hgj]; exact hg.exp_le j)
  have hχ (b) : X.cut.χ b = stepCutoff ϑ j := by rw [hcut]; rfl
  exact ⟨X, hχ, (hX X).1, (hX X).2.1, fun h0 ↦ (hX X).2.2 hful h0 ⟨_, hχ⟩⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop

end
