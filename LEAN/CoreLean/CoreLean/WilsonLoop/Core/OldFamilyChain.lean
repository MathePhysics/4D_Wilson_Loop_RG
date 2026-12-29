module

public import CoreLean.WilsonLoop.Core.LevelFamilyIdentity
public import CoreLean.WilsonLoop.Core.RegularTermsAdd
public import CoreLean.WilsonLoop.Core.RegularTermsChangeLevel

/-!
# The old families of a step along the chain of tori

The potentials of the step `j + 1` contain the whole families `𝐄^{(i+1)}`, `i < j`, of the earlier
steps (Core `def:old-terms`, `eq:step-family`).  The induction on the levels carries these families,
with one bound `E₀` (Core `thm:small-field-step`(i)) and as functions of a parameter `h` of the
couplings, in which they are continuous (`thm:small-field-step`(v)): `HasStepFamilyChainOver`.  The
family of each level is in the pair setting of its own level.  This file chooses the old families of
a step once: for every `i < j` the given families on the tori `𝕋_m, 𝕋_{m+1}, …`, as families of
regular terms of the order `i + 1` in the pair settings of the level `j + 1`, with all that the step
reads of them (`IsOldFamilyChain`).  And it gives the family of the fluctuation integral as the
difference `𝐄_fl = 𝐄 - 𝐄_0` of the whole family and the family of order zero ([WL] `eq:beta-split`,
`prop:coefficients`).

## Main definitions

* `ZeroCouplingSetting.IsStepFamilyOn`: a family of terms gives the whole step functional of a
  level on a set of configurations: `exp (Σ_z 𝐄(U, z) - log Z^{(j)}(U))` is the fluctuation
  integral up to a constant.
* `ZeroCouplingSetting.HasStepFamilyChainOn`: such families of regular terms along the chain.
* `ContinuousAtRealPairs`: the terms of families which depend on a parameter are continuous in it at
  the real pairs.
* `ZeroCouplingSetting.HasStepFamilyChainOver`: families as in `HasStepFamilyChainOn` for couplings
  which depend on a parameter, continuous at the real pairs.
* `ZeroCouplingSetting.IsOldFamilyChain`: the old families of a step along the chain.

## Main statements

* `ZeroCouplingSetting.HasStepFamilyChainOn.hasFluctFamilyChainOn`: the differences of the whole
  families and the families of order zero, on the regular minimal configurations of a level, are
  families of regular terms which give the fluctuation integral there.
* `ZeroCouplingSetting.hasStepFamilyChainOver_iff`: over a discrete space of parameters the families
  are those of `HasStepFamilyChainOn` at each of its points.
* `ZeroCouplingSetting.exists_isOldFamilyChain`: **the old families of a step exist** for small
  radii `α₀`, `α₁`, with the bound `E₀` of the given families, and are continuous in the parameter.
* `ZeroCouplingSetting.IsStepFamilyOn.exp_levelTotal_sub`: the differences of the totals of an old
  family are those of the step functional at the averages, in the exponential.
* `ZeroCouplingSetting.IsStepFamilyOn.exists_isFamilyOf`: a family which gives the step functional
  on the regular minimal configurations gives it near `B = 0`, up to a constant.

## Implementation notes

* **One choice of the witnesses.**  The hypotheses of the induction are existence statements, one
  for each level.  The identities, the agreement of the tori, the covariance, the continuity in the
  parameter and the reference coefficients have to be read for the same terms, so they are stated
  for given families, and `exists_isOldFamilyChain` is the only place where the families are chosen.
* **The parameter** `h` ranges over a topological space, in Core `thm:small-field-step`(v) a metric
  space.  The thresholds `ϑ`, that is the cut-offs `χ`, do not depend on it, as in the Core.
* The covariance of the sum of the family of order zero is not among the hypotheses. It follows from
  the identity with `Z^{(j)}` (`HasNormalisationFamilyChainOn.sumCovariant`), which is read near the
  trivial configuration only. So no condition on the regular constant `ρ` is needed.
* The families of a level are families of the later level by the equality of the pair spaces at
  small radii (`exists_pairSpace₂_levelPairSetting_eq`); the functions on the pairs are the same.

## References

* Core `def:old-terms`, `eq:step-family`, `def:regular-terms`, `eq:small-domain-agreement`,
  `eq:step-torus-identity`, `thm:small-field-step`.
* [WL] `lem:infinite-volume`(ii), `eq:beta-split`, `lem:zero-coupling-family`.
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup Cover

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The terms are continuous in the parameter at the real pairs** (Core
`thm:small-field-step`(v)): for families `𝐄_h` of terms, `h` in a topological space, the function
`h ↦ 𝐄_h(X, q, z)` is continuous for every domain `X` of `𝐃_j`, every point `z` of `T^{(j)}` in `X`
and every pair `q` of `𝔘^c_j(X; α₀, α₁)` with entries in `G` and `𝔤`.  It is the clause on the old
terms in upstream's `Couplings.Cont`. -/
def ContinuousAtRealPairs {S : SeqDom} {hG : G.LieInput}
    (Q : PairSetting hG S) (j : ℕ) (α₀ α₁ : ℝ) {Pm : Type*} [TopologicalSpace Pm]
    (E : Pm → TermFamily (N := N) S) : Prop :=
  ∀ X, IsLocDomain S j X → ∀ z ∈ S.TL j ∩ X, ∀ q ∈ pairSpace₂ Q j X α₀ α₁,
    (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → Continuous fun h ↦ E h X q z

omit [CompactSpace G.carrier] in
/-- The clause passes to a parameter on which `h` depends continuously. -/
theorem ContinuousAtRealPairs.comp {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ}
    {α₀ α₁ : ℝ} {Pm Pm' : Type*} [TopologicalSpace Pm] [TopologicalSpace Pm']
    {E : Pm → TermFamily (N := N) S} (hE : ContinuousAtRealPairs Q j α₀ α₁ E) {φ : Pm' → Pm}
    (hφ : Continuous φ) : ContinuousAtRealPairs Q j α₀ α₁ fun h ↦ E (φ h) :=
  fun X hX z hz q hq hq₁ hq₂ ↦ (hE X hX z hz q hq hq₁ hq₂).comp hφ

namespace ZeroCouplingSetting

/-! ### The whole family of a level on a set -/

section OnSet

variable {P : ZeroCouplingSetting G L} {n m j : ℕ} {hj : j ≤ n}

/-- The total `Σ_z 𝐄(U, z)` over the points of a level is additive in the family of terms. -/
theorem levelTotal_add (E E' : TermFamily (N := N) (P.levelSeqDom n m j hj))
    (U : Config N (P.chainScales n m).size) :
    P.levelTotal n m j hj (E + E') U = P.levelTotal n m j hj E U + P.levelTotal n m j hj E' U := by
  have hj' : j + 1 ≤ (P.levelSeqDom n m j hj).k := Nat.succ_le_succ hj
  simp only [levelTotal, regularSumAt_add hj',
    finsum_mem_add_distrib ((P.levelSeqDom n m j hj).finite_TL hj')]

/-- The total `Σ_z 𝐄(U, z)` of the negative of a family of terms. -/
theorem levelTotal_neg (E : TermFamily (N := N) (P.levelSeqDom n m j hj))
    (U : Config N (P.chainScales n m).size) :
    P.levelTotal n m j hj (-E) U = -P.levelTotal n m j hj E U := by
  have hj' : j + 1 ≤ (P.levelSeqDom n m j hj).k := Nat.succ_le_succ hj
  simp only [levelTotal, regularSumAt_neg hj',
    finsum_mem_neg_distrib _ ((P.levelSeqDom n m j hj).finite_TL hj')]

/-- **A family of terms gives the step functional of a level on a set `𝒰` of configurations** (Core
`eq:step-torus-identity` for the whole family `𝐄^{(j+1)}` of `eq:step-family`):
`exp (Σ_z 𝐄(U, z) - log Z^{(j)}(U)) = c ∫ χ^{(j)}(A) e^{Σ_Y 𝐕(Y; A)} dμ_C(A)` for `U ∈ 𝒰`, the
integral at the averages `M^{j+1} U` (`levelFluctIntegral`), with one constant `c`.  So the total is
a logarithm of `Z^{(j)}` times the integral, up to a constant. -/
def IsStepFamilyOn (P : ZeroCouplingSetting G L) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n m j : ℕ}
    {hj : j ≤ n} (𝒰 : Set (GField G (P.chainScales n m).size))
    (E : TermFamily (N := N) (P.levelSeqDom n m j hj)) (c : ℂ) : Prop :=
  ∀ U ∈ 𝒰, Complex.exp
      (P.levelTotal n m j hj E U.toConfig - Real.log (P.levelNormalisation n m j hj U.toConfig)) =
    c * P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U)

/-- **The part of the fluctuation integral as a difference** ([WL] `eq:beta-split`): if a family `𝐄`
gives the step functional on a set and `𝐄₀` gives the normalisation there, then `𝐄 - 𝐄₀` gives the
fluctuation integral there. -/
theorem IsStepFamilyOn.isFluctFamilyOn_sub {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {𝒰 : Set (GField G (P.chainScales n m).size)}
    {E E₀ : TermFamily (N := N) (P.levelSeqDom n m j hj)} {c const : ℂ}
    (h : P.IsStepFamilyOn g β χ 𝒰 E c) (h₀ : P.IsNormalisationFamilyOn 𝒰 E₀ const) :
    P.IsFluctFamilyOn g β χ 𝒰 (E - E₀) (Complex.exp const * c) := by
  intro U hU
  rw [sub_eq_add_neg, levelTotal_add, levelTotal_neg, h₀ U hU, mul_assoc, ← h U hU,
    ← Complex.exp_add]
  ring_nf

/-- **The constant of an old family cancels in the differences** (Core `def:old-terms`,
`eq:localised-action`): if a family gives the step functional on the regular minimal configurations
of the level, then for two of them at which the fluctuation integral is positive the exponential of
the difference of the totals is that of the values of the step functional at their averages
(`torusLevelFunctional`), the terms which the old action reads (`torusOldAction_succ`). -/
theorem IsStepFamilyOn.exp_levelTotal_sub {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {ρ : ℝ}
    {E : TermFamily (N := N) (P.levelSeqDom n m j hj)} {c : ℂ}
    (h : P.IsStepFamilyOn g β χ (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) E c)
    {U U' : GField G (P.chainScales n m).size}
    (hU : U ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
    (hU' : U' ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj))
    (hI : 0 < P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U))
    (hI' : 0 < P.levelFluctIntegral g β χ n m j hj
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U')) :
    Complex.exp (P.levelTotal n m j hj E U.toConfig - P.levelTotal n m j hj E U'.toConfig) =
      Real.exp
        (torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U) -
          torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) U')) := by
  -- at a configuration of the set the step functional of its averages is `log Z + log I`
  have key {V : GField G (P.chainScales n m).size}
      (hV : V ∈ P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ hj)) :
      torusLevelFunctional P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) g β χ
          (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) V) =
        Real.log (P.levelNormalisation n m j hj V.toConfig) +
          Real.log (P.levelFluctIntegral g β χ n m j hj
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (Nat.succ_le_succ hj) V)) :=
    congrArg (fun W : GField G (P.chainScales n m).size ↦
      Real.log (P.levelNormalisation n m j hj W.toConfig) + _) hV.1
  have hc : c ≠ 0 := left_ne_zero_of_mul (h U hU ▸ Complex.exp_ne_zero _)
  have hdiv := congrArg₂ (· / ·) (h U hU) (h U' hU')
  simp only [← Complex.exp_sub] at hdiv
  rw [mul_div_mul_left _ _ hc] at hdiv
  rw [key hU, key hU', show ∀ a b a' b' : ℝ, a + b - (a' + b') = (a - a') + (b - b') by
    intros; ring, Real.exp_add, Real.exp_sub (Real.log _) (Real.log (P.levelFluctIntegral ..)),
    Real.exp_log hI, Real.exp_log hI', Complex.ofReal_mul, Complex.ofReal_div, ← hdiv,
    Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **A family which gives the step functional on the regular minimal configurations gives it near
`B = 0`**, up to a constant (Core `eq:step-torus-identity`): there the total of the family and
`log Z^{(j)}` are continuous. -/
theorem IsStepFamilyOn.exists_isFamilyOf [ConnectedSpace G.carrier] (hL : Odd L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} {A : PairSettingNumbers P₀}
    (hA : A.IsAdmissible) (hM : A.blockThreshold ≤ L ^ P.e) {j : Fin (n + 1)}
    {ρ α₀ α₁ E₀ κ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hZ : ContinuousAt (P.levelFunction n m j) 0)
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ}
    {T : RegularTerms (P.levelPairSetting A hM n m j j.is_le) (j + 1) α₀ α₁ E₀ κ} {c : ℂ}
    (hT : P.IsStepFamilyOn g β χ (P.chainRegularLevel n m ρ (j + 1) (Nat.succ_le_succ j.is_le))
      T.E c) :
    ∃ const, IsFamilyOf (P.levelStepFunctional g β χ n m j) T.E const := by
  obtain ⟨k, hk⟩ := eventually_levelFluctFunctional_eq_add
    (f := fun U ↦ P.levelTotal n m j j.is_le T.E U -
      (Real.log (P.levelNormalisation n m j j.is_le U) : ℝ)) hρ hT
    ((continuousAt_levelTotal_levelMinimiser hL hA hM hα₀ hα₁ T).sub
      (Complex.continuous_ofReal.continuousAt.comp hZ))
  refine ⟨k, hk.mono fun B hB ↦ ?_⟩
  rw [levelStepFunctional_eq_add, sum_regularSumAt_levelPoint_eq_levelTotal, Pi.add_apply,
    Complex.ofReal_add, hB, levelFunction_apply]
  ring

end OnSet

/-- **The step functional of a level is given on sets `𝒰_m` of configurations by families of regular
terms along the chain** (Core `thm:small-field-step`(i)–(iii) for the whole family `𝐄^{(j+1)}`,
[WL] `lem:infinite-volume`(ii)): `HasLocalFamilyChain` with the covariance of the sum, the identity
`IsStepFamilyOn` on the set `𝒰_m` of each torus `𝕋_m`, and the identity `IsFamilyOf` with the step
functional near `B = 0`, in which there is one logarithm. -/
def HasStepFamilyChainOn (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) {n : ℕ} (j : Fin (n + 1))
    (𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)) : Prop :=
  P.HasLocalFamilyChain K α j fun m Q E ↦ SumCovariant Q (j + 1) α.α₀ α.α₁ E ∧
    (∃ c, P.IsStepFamilyOn g β χ (𝒰 m) E c) ∧
      ∃ const, IsFamilyOf (P.levelStepFunctional g β χ n m j) E const

/-- **The families of order zero on the regular minimal configurations have a covariant sum**
(`def:regular-terms`(iv), [WL] `lem:zero-coupling-family`), if the pairs of the configurations of
the set at some regular constant lie in the pair spaces
(`eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`): the sum is `log Z^{(j)}` at the
small minimal configurations (`IsNormalisationFamily.sumCovariant`). -/
theorem HasNormalisationFamilyChainOn.sumCovariant [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {n : ℕ} {j : Fin (n + 1)} (hL : Odd L) {ρ ρ₀ : ℝ} (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀)
    (hpair : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ), ∀ U ∈ P.regularLevelSets ρ₀ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) X α.α₀ α.α₁)
    (h : P.HasNormalisationFamilyChainOn K α j (P.regularLevelSets ρ j)) :
    P.HasLocalFamilyChain K α j fun m Q E ↦ SumCovariant Q (j + 1) α.α₀ α.α₁ E ∧
      ∃ const, P.IsNormalisationFamilyOn (P.regularLevelSets ρ j m) E const := by
  refine h.imp fun hM m T ⟨const, hT⟩ ↦ ⟨?_, const, hT⟩
  have hMc := K.A.two_mul_pow_mc_le_pow_mM (P.levelSeqDom n m j j.is_le) hM
  -- the family at the small minimal configurations
  have hN : IsNormalisationFamily (P.levelPairSetting K.A hM n m j j.is_le) T.E const :=
    (hT.mono (regularLevelSets_mono (min_le_left ρ ρ₀) j m)).isNormalisationFamily
      (R₀ := refSeqDom L hL K.A.three_le_L) rfl K.isAdmissible.good (.refl _) K.isAdmissible.ϱ_le
      hMc (lt_min hρ hρ₀) fun U hU ↦ hpair hM m U (regularLevelSets_mono (min_le_right ρ ρ₀) j m hU)
  exact hN.sumCovariant (R₀ := refSeqDom L hL K.A.three_le_L) rfl K.isAdmissible.good
    (.refl _) K.isAdmissible.ϱ_le hMc

/-- **The families of the fluctuation integral as differences** ([WL] `eq:beta-split`,
`prop:coefficients`): if the step functional and the normalisation of a level are given on its
regular minimal configurations by families `𝐄` and `𝐄₀` along the chain, with the numbers `K` and
the constants `α`, `α'`, then the differences `𝐄_fl = 𝐄 - 𝐄₀` give its fluctuation integral there,
with the constants `α.add α'`; the bound is the sum of the two bounds.  The pairs of the
configurations of the set at some regular constant are assumed to lie in the pair spaces. -/
theorem HasStepFamilyChainOn.hasFluctFamilyChainOn [ConnectedSpace G.carrier]
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)} (hL : Odd L) {ρ ρ₀ : ℝ} (hρ : 0 < ρ)
    (hρ₀ : 0 < ρ₀)
    (hpair : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ), ∀ U ∈ P.regularLevelSets ρ₀ j m, ∀ X,
      IsLocDomain (P.levelSeqDom n m j j.is_le) (j + 1) X →
        currentPair (P.levelSeqDom n m j j.is_le) G.lieInput_of_compactSpace X
          (U.toConfig.cast (P.size_eq_N0_levelSeqDom j.is_le)) ∈
            pairSpace₂ (P.levelPairSetting K.A hM n m j j.is_le) (j + 1) X α'.α₀ α'.α₁)
    (h : P.HasStepFamilyChainOn K α g β χ j (P.regularLevelSets ρ j))
    (h₀ : P.HasNormalisationFamilyChainOn K α' j (P.regularLevelSets ρ j)) :
    P.HasFluctFamilyChainOn K (α.add α') g β χ j (P.regularLevelSets ρ j) := by
  refine h.add (h₀.sumCovariant hL hρ hρ₀ hpair).neg fun _ _ T T' ⟨hcov, ⟨c, hT⟩, _⟩
    ⟨hcov', const, hT'⟩ ↦ ⟨(hcov.mono (min_le_left _ _) (min_le_left _ _)).add ?_,
      Complex.exp const * c, ?_⟩
  · simpa only [neg_neg] using (hcov'.mono (min_le_right _ _) (min_le_right _ _)).neg
  · simpa only [sub_neg_eq_add] using hT.isFluctFamilyOn_sub hT'

/-! ### Families which depend on a parameter -/

/-- **The step functional of a level is given on sets `𝒰_m` of configurations by families of regular
terms along the chain which are continuous in a parameter of the couplings** (Core
`thm:small-field-step`(i)–(iii), (v), [WL] `lem:infinite-volume`(ii)).  For `h` in a topological
space let `g(h)`, `β(h)` be couplings and coefficients.  For every torus `𝕋_m` of the chain there
are on the tori `𝕋_m, 𝕋_{m+1}, …` families `𝐄_h` of regular terms of the level `j + 1`, with the
constants `α`, which for every `h` give the step functional at `g(h)`, `β(h)`, on the set `𝒰` of
each torus (`IsStepFamilyOn`) and near `B = 0` (`IsFamilyOf`), and agree on the small domains; and
they are continuous in `h` at the real pairs.  At one `h` it is `HasStepFamilyChainOn`
(`HasStepFamilyChainOver.at_point`), and for a discrete space of parameters it says no more than
this at every `h` (`hasStepFamilyChainOver_iff`). -/
def HasStepFamilyChainOver (P : ZeroCouplingSetting G L) (K : RegularFamilyNumbers G L)
    (α : RegularFamilyConstants) {Pm : Type*} [TopologicalSpace Pm] (g β : Pm → ℕ → ℝ)
    (χ : ℕ → ℝ → ℝ) {n : ℕ} (j : Fin (n + 1))
    (𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)) : Prop :=
  ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
    ∃ T : Pm → ∀ i : ℕ, RegularTerms (P.levelPairSetting K.A hM n (m + i) j j.is_le) (j + 1)
        α.α₀ α.α₁ α.E₀ K.κ,
      (∀ h i, (∃ c, P.IsStepFamilyOn (g h) (β h) χ (𝒰 (m + i)) (T h i).E c) ∧
        ∃ const, IsFamilyOf (P.levelStepFunctional (g h) (β h) χ n (m + i) j) (T h i).E const) ∧
      (∀ h i, AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + i) j j.is_le)
        (P.levelPairSetting K.A hM n (m + i) j j.is_le)
        (P.levelPairSetting K.A hM n (m + (i + 1)) j j.is_le) (j + 1) α.α₀ α.α₁
        (T h i).E (T h (i + 1)).E) ∧
      ∀ i, ContinuousAtRealPairs (P.levelPairSetting K.A hM n (m + i) j j.is_le) (j + 1)
        α.α₀ α.α₁ fun h ↦ (T h i).E

/-- Families which depend on a parameter give at each of its values the step functional for the
couplings and coefficients there. -/
theorem HasStepFamilyChainOver.at_point {P : ZeroCouplingSetting G L}
    {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants} {Pm : Type*} [TopologicalSpace Pm]
    {g β : Pm → ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)}
    {𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)}
    (H : P.HasStepFamilyChainOver K α g β χ j 𝒰) (h : Pm) :
    P.HasStepFamilyChainOn K α (g h) (β h) χ j 𝒰 := fun hM m ↦
  let ⟨T, hT, hag, _⟩ := H hM m
  ⟨fun i ↦ (T h i).toLocalRegularTerms, fun i ↦ ⟨(T h i).sumCovariant, hT h i⟩, hag h⟩

/-- **For a discrete space of parameters the families over it are families at each of its points**:
only the continuity relates the values of the parameter. -/
theorem hasStepFamilyChainOver_iff {P : ZeroCouplingSetting G L}
    {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants} {Pm : Type*} [TopologicalSpace Pm]
    [DiscreteTopology Pm] {g β : Pm → ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)}
    {𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)} :
    P.HasStepFamilyChainOver K α g β χ j 𝒰 ↔
      ∀ h, P.HasStepFamilyChainOn K α (g h) (β h) χ j 𝒰 := by
  refine ⟨fun H h ↦ H.at_point h, fun H hM m ↦ ?_⟩
  choose T hT hag using fun h ↦ H h hM m
  exact ⟨fun h i ↦ (T h i).toRegularTerms (hT h i).1, fun h i ↦ (hT h i).2, hag,
    fun _ _ _ _ _ _ _ _ _ ↦ continuous_of_discreteTopology⟩

/-- **The families of a level in the pair settings of another level** (Core `def:old-terms`): if the
pair spaces of the order `i + 1` are the same for the levels `i + 1` and `j + 1`
(`exists_pairSpace₂_levelPairSetting_eq`), then the families along the chain which give the step
functional of the level `i + 1` are, with the same functions on the pairs, families of regular terms
of the order `i + 1` in the pair settings of the level `j + 1`, which agree on the small domains and
are continuous in the parameter at the real pairs. -/
theorem HasStepFamilyChainOver.exists_changeLevel
    {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {Pm : Type*} [TopologicalSpace Pm] {g β : Pm → ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {i : Fin (n + 1)}
    {j : ℕ} (hj : j ≤ n) {𝒰 : ∀ m, Set (GField G (P.chainScales n m).size)}
    (hM : K.A.blockThreshold ≤ L ^ P.e)
    (hX : ∀ (m : ℕ) (X : Set (Tor (ellT L (P.e + m + 1)))),
      pairSpace₂ (P.levelPairSetting K.A hM n m i i.is_le) (i + 1) X α.α₀ α.α₁ =
        pairSpace₂ (P.levelPairSetting K.A hM n m j hj) (i + 1) X α.α₀ α.α₁)
    (H : P.HasStepFamilyChainOver K α g β χ i 𝒰) (m : ℕ) :
    ∃ T : Pm → ∀ l : ℕ, RegularTerms (P.levelPairSetting K.A hM n (m + l) j hj) (i + 1)
        α.α₀ α.α₁ α.E₀ K.κ,
      (∀ h l, (∃ c, P.IsStepFamilyOn (g h) (β h) χ (j := i) (hj := i.is_le) (𝒰 (m + l))
          (T h l).E c) ∧
        ∃ const, IsFamilyOf (j := i) (P.levelStepFunctional (g h) (β h) χ n (m + l) i)
          (T h l).E const) ∧
      (∀ h l, AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + l) j hj)
        (P.levelPairSetting K.A hM n (m + l) j hj) (P.levelPairSetting K.A hM n (m + (l + 1)) j hj)
        (i + 1) α.α₀ α.α₁ (T h l).E (T h (l + 1)).E) ∧
      ∀ l, ContinuousAtRealPairs (P.levelPairSetting K.A hM n (m + l) j hj) (i + 1) α.α₀ α.α₁
        fun h ↦ (T h l).E := by
  obtain ⟨T, hT, hag, hcont⟩ := H hM m
  have hT' (h : Pm) (l : ℕ) := DomainSeq.exists_regularTerms_of_pairSpace₂_eq
    (D := P.levelTorus n (m + l) i i.is_le) (D' := P.levelTorus n (m + l) j hj) (hX (m + l)) (T h l)
  choose T' hTE using hT'
  refine ⟨T', fun h l ↦ ?_, fun h l ↦ ?_, fun l ↦ ?_⟩
  · rw [hTE]
    exact hT h l
  · rw [hTE, hTE]
    exact AgreeOnSmallDomains.changeSeq (D₁ := P.levelTorus n (m + l) i i.is_le)
      (D₂ := P.levelTorus n (m + l) j hj) (D₁' := P.levelTorus n (m + (l + 1)) i i.is_le)
      (D₂' := P.levelTorus n (m + (l + 1)) j hj) (hag h l) (P.isCover_levelSeqDom n (m + l) j hj)
      (hX (m + l)) (hX (m + (l + 1)))
  · simp only [hTE]
    exact fun X hXi z hz q hq ↦ hcont l X hXi z hz q ((hX (m + l) X).symm ▸ hq)

/-! ### The old families of a step -/

/-- **The old families of the step `j + 1` along the chain** (Core `def:old-terms`; [WL]
`lem:infinite-volume`(ii)), on the tori `𝕋_m, 𝕋_{m+1}, …` of the chain for the step `n + 1`:
families `T i l` of regular terms of the orders `i + 1 ≤ j` on `𝕋_{m+l}`, in the pair settings of
the level `j + 1`, with the properties which the step reads.  The clauses of `def:regular-terms`,
among them the covariance of the sum, are in the type of `T`. -/
structure IsOldFamilyChain {P : ZeroCouplingSetting G L} {K : RegularFamilyNumbers G L}
    {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ} {j : Fin (n + 1)} {α₀ α₁ E₀ : ℝ} (ρ : ℝ)
    (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
    (T : ∀ (i : Fin j) (l : ℕ),
      RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ) :
    Prop where
  /-- On the regular minimal configurations of the level `i + 1` the total of the family is a
  logarithm of the normalisation times the fluctuation integral of the level, up to a constant.  It
  is read by the identity of the potentials with the exponent of the fluctuation integral
  (`torusExponent_eq`, through `IsStepFamilyOn.exp_levelTotal_sub`). -/
  isStepFamilyOn : ∀ (i : Fin j) (l : ℕ), ∃ c, P.IsStepFamilyOn g β χ (j := i)
    (hj := i.is_lt.le.trans j.is_le) (P.regularLevelSets ρ (i.castLE j.isLt.le) (m + l))
    (T i l).E c
  /-- Near `B = 0` the total is the step functional of the level `i + 1`, up to a constant.  It is
  read by the reference coefficients of the families (`def:reference-coefficient`,
  `exists_isRefCoefficient_isOldFamilyChain`). -/
  isFamilyOf : ∀ (i : Fin j) (l : ℕ), ∃ const, IsFamilyOf (j := i.castLE j.isLt.le)
    (P.levelStepFunctional g β χ n (m + l) (i.castLE j.isLt.le)) (T i l).E const
  /-- The families of consecutive tori agree on the small domains.  It is read by the reference
  coefficients, and by the transport of the potentials between the tori
  (`prop:activity-locality`). -/
  agree : ∀ (i : Fin j) (l : ℕ), AgreeOnSmallDomains (P.isCover_levelSeqDom n (m + l) j j.is_le)
    (P.levelPairSetting K.A hM n (m + l) j j.is_le)
    (P.levelPairSetting K.A hM n (m + (l + 1)) j j.is_le) (i + 1) α₀ α₁ (T i l).E (T i (l + 1)).E

/-- **The old families of a step exist** (Core `def:old-terms` in `thm:small-field-step`): for the
numbers `K` there is a constant `c > 0` such that in every setting, for all constants `α` with
`M (α₀ + α₁) ≤ c`, the following holds at every level `j + 1` of every step.  If the step
functionals of the levels `i + 1 < j + 1` are given on their regular minimal configurations by
families along the chain with the numbers `K` and the constants `α`, for couplings and coefficients
which depend on a parameter `h` (`HasStepFamilyChainOver`), then on the tori from any `𝕋_m` on there
are for each `h` old families of the step `j + 1` (`IsOldFamilyChain`) with the constants `α`, and
they are continuous in `h` at the real pairs.  They are the given families, in the pair settings of
the level `j + 1`. -/
theorem exists_isOldFamilyChain [ConnectedSpace G.carrier] (hL : Odd L) (h28 : 28 ≤ L)
    (K : RegularFamilyNumbers G L) :
    ∃ c > (0 : ℝ), ∀ (P : ZeroCouplingSetting G L) (α : RegularFamilyConstants),
      (L : ℝ) ^ P.e * (α.α₀ + α.α₁) ≤ c → ∀ {Pm : Type*} [TopologicalSpace Pm] {ρ : ℝ}
        {g β : Pm → ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {n : ℕ} {j : Fin (n + 1)},
        (∀ i < j, P.HasStepFamilyChainOver K α g β χ i (P.regularLevelSets ρ i)) →
          ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
            ∃ T : Pm → ∀ (i : Fin j) (l : ℕ),
              RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1)
                α.α₀ α.α₁ α.E₀ K.κ,
              (∀ h, IsOldFamilyChain ρ (g h) (β h) χ (T h)) ∧
              ∀ (i : Fin j) (l : ℕ), ContinuousAtRealPairs
                (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α.α₀ α.α₁
                fun h ↦ (T h i l).E := by
  obtain ⟨c, hc, hspace⟩ := exists_pairSpace₂_levelPairSetting_eq (G := G) K hL h28
  refine ⟨c, hc, fun P α hα Pm _ ρ g β χ n j H hM m ↦ ?_⟩
  -- the families of each level in the settings of the level `j + 1`
  have hS (i : Fin (n + 1)) (hi : i < j) := (H i hi).exists_changeLevel j.is_le hM
    (fun m ↦ hspace P hM α.α₀ α.α₁ α.α₀_pos α.α₁_pos hα n m i j i.is_le j.is_le) m
  choose T hT hag hcont using fun i : Fin j ↦ hS (i.castLE j.isLt.le) i.is_lt
  exact ⟨fun h i ↦ T i h, fun h ↦ ⟨fun i l ↦ (hT i h l).1, fun i l ↦ (hT i h l).2,
    fun i ↦ hag i h⟩, hcont⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
