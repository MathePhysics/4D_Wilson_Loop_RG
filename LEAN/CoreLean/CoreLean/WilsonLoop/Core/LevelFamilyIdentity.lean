module

public import CoreLean.WilsonLoop.Core.ChainRegularPairs
public import CoreLean.WilsonLoop.Core.LocalFamilyChain
public import CoreLean.WilsonLoop.Core.StepFunctional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.LogOfExp

/-!
# Families of terms which give the parts of a step on a set of configurations

The potentials of a step contain the families of all the earlier levels (Core `def:old-terms`), and
the step reads them at the moved minimisers of all the fluctuations below the threshold.  So the
induction on the levels has to carry the identities of the families, [WL]
`eq:zero-coupling-family` for the order zero and Core `eq:step-torus-identity` for the fluctuation
integral, on a set of configurations which does not shrink with the torus or the level.  This file
states them on a set given as a parameter, along the chain of tori, and proves the passage from the
set of the regular minimal configurations of the level (`ZeroCouplingSetting.chainRegularLevel`) to
the identities near `B = 0` which the moments read (`HasNormalisationFamilyChain`,
`HasFamilyChain`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelFluctIntegral`: the fluctuation integral of a level.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsNormalisationFamilyOn`, `IsFluctFamilyOn`: a family of
  terms gives the normalisation, or the fluctuation integral, on a set of configurations.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasNormalisationFamilyChainOn`, `HasFluctFamilyChainOn`:
  such families along the chain, which agree on the small domains.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.regularLevelSets`: the sets of the induction.

## Main statements

* `ZeroCouplingSetting.HasNormalisationFamilyChainOn.hasNormalisationFamilyChain`: for the order
  zero, from the regular minimal configurations to all the small minimal ones.
* `ZeroCouplingSetting.HasFluctFamilyChainOn.hasFamilyChain`: for the fluctuation integral, from the
  exponential on the regular minimal configurations to the logarithm near `B = 0`.

## Implementation notes

* `chainRegularLevel` contains one representative of each orbit, the minimal configuration that
  `torusBackground` chooses, and `IsNormalisationFamily` speaks of the whole orbits.  The identities
  are stated at the representatives; the gauge invariance is used once, in
  `IsNormalisationFamilyOn.isNormalisationFamily`.
* The fluctuation part is an identity of exponentials, with one constant for each torus, as in the
  Core.  The order zero is one of logarithms, `Z^{(j)}` being an explicit positive number.

## References

* [WL] `eq:zero-coupling-family`, `eq:beta-split`, `lem:infinite-volume`(ii).
* Core `eq:step-torus-identity`, `thm:small-field-step`, `def:regular-terms`, `def:old-terms`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The identities on a set -/

section OnSet

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}

/-- **The fluctuation integral of the step `j → j + 1` at the field `W` of `T^{(j+1)}`** on the
torus `𝕋_m` of the chain for the step `n + 1` (`torusFluctIntegral`, [WL] `eq:beta-split`, Core
`eq:step-torus-identity`), with the old action of the levels `1, …, j`.  Its logarithm at
`W = e^{iB}` is `levelFluctFunctional`. -/
def levelFluctIntegral (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (n m j : ℕ)
    (hj : j ≤ n) (W : GField G ((P.chainScales n m).cellNum (j + 1))) : ℝ :=
  torusFluctIntegral P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) (g j) (χ j)
    (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
      Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j) W

/-- The fluctuation part of the step functional is the logarithm of the fluctuation integral. -/
theorem levelFluctFunctional_apply (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelFluctFunctional g β χ n m j B =
      Real.log (P.levelFluctIntegral g β χ n m j j.is_le (GField.expChart B)) :=
  rfl

/-- **A family of terms gives the normalisation `Z^{(j)}` on a set `𝒰` of configurations** ([WL]
`eq:zero-coupling-family`): `Σ_z 𝐄(U, z) = log Z^{(j)}(U) - const` for `U ∈ 𝒰`, with one constant.
`IsNormalisationFamily` is this identity at the small minimal configurations. -/
def IsNormalisationFamilyOn (P : ZeroCouplingSetting G L) {n m j : ℕ} {hj : j ≤ n}
    (𝒰 : Set (GField G (P.chainScales n m).size))
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (const : ℂ) : Prop :=
  ∀ U ∈ 𝒰, P.levelTotal n m j hj E U.toConfig =
    (Real.log (P.levelNormalisation n m j hj U.toConfig) : ℂ) - const

/-- **A family of terms gives the fluctuation integral on a set `𝒰` of configurations** (Core
`eq:step-torus-identity`): `exp Σ_z 𝐄(U, z) = c ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` for `U ∈ 𝒰`,
the integral at the averages `M^{j+1} U` (`levelFluctIntegral`), with one constant `c`.

The identity is one of exponentials, as in the Core: `𝒰` need not be connected, and a logarithm with
one constant could be off by a multiple of `2πi`.  The constant is not zero if `𝒰` is not empty
(`IsFluctFamilyOn.ne_zero`). -/
def IsFluctFamilyOn (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n m j : ℕ}
    {hj : j ≤ n} (𝒰 : Set (GField G (P.chainScales n m).size))
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (c : ℂ) : Prop :=
  ∀ U ∈ 𝒰, Complex.exp (P.levelTotal n m j hj E U.toConfig) =
    c * P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U)

/-- A family which gives the normalisation on a set gives it on every subset. -/
theorem IsNormalisationFamilyOn.mono {𝒰 𝒰' : Set (GField G (P.chainScales n m).size)}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {const : ℂ}
    (h : P.IsNormalisationFamilyOn 𝒰 E const) (h𝒰 : 𝒰' ⊆ 𝒰) :
    P.IsNormalisationFamilyOn 𝒰' E const :=
  fun U hU ↦ h U (h𝒰 hU)

/-- A family which gives the fluctuation integral on a set gives it on every subset. -/
theorem IsFluctFamilyOn.mono {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {𝒰 𝒰' : Set (GField G (P.chainScales n m).size)}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {c : ℂ}
    (h : P.IsFluctFamilyOn g β χ 𝒰 E c) (h𝒰 : 𝒰' ⊆ 𝒰) : P.IsFluctFamilyOn g β χ 𝒰' E c :=
  fun U hU ↦ h U (h𝒰 hU)

/-- The constant of a family which gives the fluctuation integral on a set which is not empty is not
zero, the exponential having no zero. -/
theorem IsFluctFamilyOn.ne_zero {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {𝒰 : Set (GField G (P.chainScales n m).size)}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {c : ℂ}
    (h : P.IsFluctFamilyOn g β χ 𝒰 E c) (h𝒰 : 𝒰.Nonempty) : c ≠ 0 :=
  let ⟨U, hU⟩ := h𝒰
  left_ne_zero_of_mul (h U hU ▸ Complex.exp_ne_zero _)

/-- **From the regular minimal configurations to the small minimal ones, for the order zero**: if a
family of terms gives `Z^{(j)}` on the regular minimal configurations of the level
(`chainRegularLevel`, with a constant `ρ > 0`), whose pairs lie in the pair spaces for the domains
of the level, then it gives `Z^{(j)}` at all the minimal configurations for small data
(`IsNormalisationFamily`), with the same constant.

A minimal configuration for small data is a gauge transform of `U_{j+1}(e^{iB₀})` with `B₀` near `0`
(`exists_eq_gauge_levelMinimiser_of_minimalField`), which is a configuration of the set
(`eventually_mem_chainRegularLevel_expChart`), and both sides are gauge invariant
(`levelTotal_gauge`, `gaussianNormalisation_gauge`). -/
theorem IsNormalisationFamilyOn.isNormalisationFamily [ConnectedSpace G.carrier]
    {R₀ : SeqDom} (hR₀ : R₀.L = L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace R₀.L} (hP₀ : P₀.Good)
    {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + L) * L ^ Q.mc ≤ L ^ P.e) {ρ α₀ α₁ E₀ κ : ℝ} (hρ : 0 < ρ)
    {T : LocalRegularTerms Q (j + 1) α₀ α₁ E₀ κ} {const : ℂ}
    (hT : P.IsNormalisationFamilyOn (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) T.E
      const)
    (hpair : ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj), ∀ X,
      IsLocDomain (P.levelSeqDom n m j hj) (j + 1) X →
      currentPair (P.levelSeqDom n m j hj) G.lieInput_of_compactSpace X
        (U.toConfig.cast (P.size_eq_N0_levelSeqDom hj)) ∈ pairSpace₂ Q (j + 1) X α₀ α₁) :
    IsNormalisationFamily Q T.E const := by
  obtain ⟨ε, hε, horbit⟩ := P.exists_eq_gauge_levelMinimiser_of_minimalField hR₀ hP₀ hj hSame
    hϱ hM ((P.eventually_mem_chainRegularLevel_expChart (n := n) m hj hρ).and
      (eventually_hasMeanTransports_levelUnitData_levelMinimiser P m hj))
  refine ⟨ε, hε, fun U hU ↦ ?_⟩
  obtain ⟨B₀, ⟨⟨hB₀, -⟩, hmean⟩, w, hw, -, rfl⟩ := horbit U hU
  rw [← P.levelMinimiserField_eq_torusBackground n m j hj] at hB₀
  have hZ : P.levelNormalisation n m j hj ((P.levelMinimiser n m j hj B₀).gauge w) =
      P.levelNormalisation n m j hj (P.levelMinimiser n m j hj B₀) :=
    gaussianNormalisation_gauge _ hmean hw
  rw [hZ]
  exact (levelTotal_gauge T (hpair _ hB₀) hw).trans (hT _ hB₀)

/-- **From an exponential on the regular minimal configurations to the logarithm near `B = 0`**: let
`e^{f(U)}` be `c` times the fluctuation integral at the averages of `U`, for the regular minimal
configurations `U` of a level, and let `f(U_{j+1}(e^{iB}))` be continuous at `B = 0`.  Then `f` is
the logarithm of the integral there, up to a constant. -/
theorem eventually_levelFluctFunctional_eq_add [ConnectedSpace G.carrier] {j : Fin (n + 1)} {ρ : ℝ}
    (hρ : 0 < ρ)
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {f : Config N (P.chainScales n m).size → ℂ} {c : ℂ}
    (hf : ∀ U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ j.is_le),
      Complex.exp (f U.toConfig) = c * P.levelFluctIntegral g β χ n m j j.is_le
        (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ j.is_le) U))
    (hcont : ContinuousAt (fun B ↦ f (P.levelMinimiser n m j j.is_le B)) 0) :
    ∃ const : ℂ, ∀ᶠ B in 𝓝 0, (P.levelFluctFunctional g β χ n m j B : ℂ) =
      f (P.levelMinimiser n m j j.is_le B) + const := by
  have hexp : ∀ᶠ B in 𝓝 0, Complex.exp (f (P.levelMinimiser n m j j.is_le B)) =
        c * P.levelFluctIntegral g β χ n m j j.is_le (GField.expChart B) := by
    filter_upwards [P.eventually_mem_chainRegularLevel_expChart (n := n) m
      j.is_le hρ] with B hB
    rw [← P.levelMinimiserField_eq_torusBackground n m j j.is_le] at hB
    have h := hf _ hB.1
    rw [hB.2] at h
    exact h
  exact ⟨_, hcont.eventually_ofReal_log_eq_add hexp⟩

/-- **From the exponential on the regular minimal configurations to the logarithm near `B = 0`**: a
family of regular terms which gives the fluctuation integral on the regular minimal configurations
of the level gives its logarithm, the functional `levelFluctFunctional`, for the data `e^{iB}`, `B`
near `0`, up to a constant (`IsFamilyOf`).

`U_{j+1}(e^{iB})` is in the set and has the averages `e^{iB}`
(`eventually_mem_chainRegularLevel_expChart`), and the sum of the terms there is continuous at
`B = 0` (`continuousAt_levelTotal_levelMinimiser`), so that the logarithms agree up to one constant
(`ContinuousAt.eventually_ofReal_log_eq_add`).  The positivity of the integral is not used:
near `B = 0` it has one sign because its product with `c` is an exponential. -/
theorem IsFluctFamilyOn.exists_isFamilyOf [ConnectedSpace G.carrier] (hL : Odd L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) (hM : A.blockThreshold ≤ L ^ P.e) {j : Fin (n + 1)}
    {ρ α₀ α₁ E₀ κ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ} {c : ℂ}
    (hT : P.IsFluctFamilyOn g β χ
      (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ j.is_le)) T.E c) :
    ∃ const, IsFamilyOf (P.levelFluctFunctional g β χ n m j) T.E const := by
  obtain ⟨const, h⟩ := eventually_levelFluctFunctional_eq_add
    (f := P.levelTotal n m j j.is_le T.E) hρ hT
    (continuousAt_levelTotal_levelMinimiser hL hA hM hα₀ hα₁ T)
  refine ⟨const, h.mono fun B hB ↦ ?_⟩
  rw [sum_regularSumAt_levelPoint_eq_levelTotal]
  exact hB

end OnSet

/-- **The normalisations of a level are given on sets `𝒰_m` of configurations by families along the
chain** ([WL] `lem:zero-coupling-family` with `lem:infinite-volume`(ii)): `HasLocalFamilyChain` with
the identity `IsNormalisationFamilyOn` on the set `𝒰_m` of each torus `𝕋_m`. -/
def HasNormalisationFamilyChainOn (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) {n : ℕ} (j : Fin (n + 1))
    (𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)) : Prop :=
  P.HasLocalFamilyChain K α j fun m _ E ↦ ∃ const, P.IsNormalisationFamilyOn (𝒰 m) E const

/-- A family which gives the normalisations on sets gives them on smaller sets. -/
theorem HasNormalisationFamilyChainOn.mono {P : ZeroCouplingSetting G L}
    {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants} {n : ℕ} {j : Fin (n + 1)}
    {𝒰 𝒰' : ∀ m, Set (GField G (P.chainScales n m).size)}
    (h : P.HasNormalisationFamilyChainOn K α j 𝒰) (h𝒰 : ∀ m, 𝒰' m ⊆ 𝒰 m) :
    P.HasNormalisationFamilyChainOn K α j 𝒰' :=
  h.imp fun _ m _ ⟨const, hT⟩ ↦ ⟨const, hT.mono (h𝒰 m)⟩

/-- **The fluctuation integrals of a level are given on sets `𝒰_m` of configurations by families of
regular terms along the chain** (Core `thm:small-field-step`(i)–(iii) with [WL]
`lem:infinite-volume`(ii)): `HasLocalFamilyChain` with the covariance of the sum
(`def:regular-terms`(iv), `SumCovariant`) and the identity `IsFluctFamilyOn` on the set `𝒰_m` of
each torus `𝕋_m`, with one constant for each torus. -/
def HasFluctFamilyChainOn (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n : ℕ} (j : Fin (n + 1))
    (𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)) : Prop :=
  P.HasLocalFamilyChain K α j fun m Q E ↦
    SumCovariant Q (j + 1) α.α₀ α.α₁ E ∧ ∃ c, P.IsFluctFamilyOn g β χ (𝒰 m) E c

/-- Families which give the fluctuation integrals on sets give them on smaller sets. -/
theorem HasFluctFamilyChainOn.mono {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
    {α : RegularFamilyConstants} {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)}
    {𝒰 𝒰' : ∀ m, Set (GField G (P.chainScales n m).size)}
    (h : P.HasFluctFamilyChainOn K α g β χ j 𝒰) (h𝒰 : ∀ m, 𝒰' m ⊆ 𝒰 m) :
    P.HasFluctFamilyChainOn K α g β χ j 𝒰' :=
  h.imp fun _ m _ ⟨hcov, c, hT⟩ ↦ ⟨hcov, c, hT.mono (h𝒰 m)⟩

/-- **The sets of the induction on the levels**: on each torus `𝕋_m` of the chain for the step
`n + 1`, the regular minimal configurations of the level `j + 1` with the constant `ρ`
(`chainRegularLevel`). -/
abbrev regularLevelSets (P : ZeroCouplingSetting G L) (ρ : ℝ) {n : ℕ} (j : Fin (n + 1)) (m : ℕ) :
    Set (GField G (P.chainScales n m).size) :=
  P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ j.is_le)

/-- The sets of the induction grow with the constant `ρ`. -/
theorem regularLevelSets_mono {P : ZeroCouplingSetting G L} {ρ ρ' : ℝ} (h : ρ ≤ ρ') {n : ℕ}
    (j : Fin (n + 1)) (m : ℕ) : P.regularLevelSets ρ j m ⊆ P.regularLevelSets ρ' j m :=
  torusRegularLevel_mono h _

/-- **Families of the fluctuation integral on the regular minimal configurations give the functional
of the level** (`IsFluctFamilyOn.exists_isFamilyOf` on every torus), with the same numbers and
constants. -/
theorem HasFluctFamilyChainOn.hasFamilyChain [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)} (hL : Odd L) {ρ : ℝ} (hρ : 0 < ρ)
    (h : P.HasFluctFamilyChainOn K α g β χ j (P.regularLevelSets ρ j)) :
    P.HasFamilyChain K α j fun m ↦ P.levelFluctFunctional g β χ n m j :=
  hasFamilyChain_iff.2 <| h.imp fun hM _ T ⟨hcov, _, hT⟩ ↦
    ⟨hcov, IsFluctFamilyOn.exists_isFamilyOf (T := T.toRegularTerms hcov) hL K.isAdmissible hM hρ
      α.α₀_pos α.α₁_pos hT⟩

/-- **Families of order zero on the regular minimal configurations give the normalisations at the
small minimal configurations** (`IsNormalisationFamilyOn.isNormalisationFamily` on every torus),
with the same numbers and constants, when the pairs of the regular minimal configurations lie in the
pair spaces for the domains of the level
(`eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`). -/
theorem HasNormalisationFamilyChainOn.hasNormalisationFamilyChain [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {n : ℕ} {j : Fin (n + 1)} (hL : Odd L) {ρ : ℝ} (hρ : 0 < ρ)
    (hpair : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ), ∀ U ∈ P.regularLevelSets ρ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) X α.α₀ α.α₁)
    (h : P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j)) :
    P.HasNormalisationFamilyChain K α j :=
  hasNormalisationFamilyChain_iff.2 <| h.imp fun hM m _ ⟨const, hT⟩ ↦
    ⟨const, hT.isNormalisationFamily (R₀ := refSeqDom L hL K.A.three_le_L) rfl
      K.isAdmissible.good (.refl _) K.isAdmissible.ϱ_le
      (K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM) hρ (hpair hM m)⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
