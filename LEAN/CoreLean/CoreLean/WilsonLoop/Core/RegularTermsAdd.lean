module

public import CoreLean.PolarisationDef
public import CoreLean.WilsonLoop.Core.HolomorphicOnPairs
public import CoreLean.WilsonLoop.Core.LocalFamilyChain

/-!
# Sums and negatives of families of regular terms

The first family of a step is a sum `𝐄 = 𝐄_0 + 𝐄_fl` of the family of order zero and of the family
of the fluctuation integral ([WL] `eq:beta-split`, Core `eq:step-family`), and the potentials of the
later steps are formed from the whole family (Core `def:old-terms`).  This file proves that the sum
of two families of regular terms (Core `def:regular-terms`) in one pair setting, with one decay rate
`κ`, is a family of regular terms with the bound `E₀ + E₀'`, that sums of families which agree on
the small domains agree there (Core `eq:small-domain-agreement`), and that sums of families along
the chain of tori give the sums of the functions of the unit fields which the families give.  The
negative of a family has the clauses of the family with the same constants, so the differences, as
`𝐄_fl = 𝐄 - 𝐄_0`, are sums.

## Main definitions

* `CoreLean.WilsonLoop.LocalRegularTerms.add`, `CoreLean.RetainedSmallField.RegularTerms.add`: the
  sum of two families of (local) regular terms.
* `CoreLean.WilsonLoop.LocalRegularTerms.neg`: the negative of a family of local regular terms.
* `CoreLean.WilsonLoop.RegularFamilyConstants.add`: the constants of the sum of two families along
  the chain, `min{α₀, α₀'}`, `min{α₁, α₁'}`, `E₀ + E₀'`.

## Main statements

* `CoreLean.Cover.AgreeOnSmallDomains.add`: sums of families agree on the small domains.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasLocalFamilyChain.add`: sums of families along the
  chain, for conditions on each torus which pass to the sums.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.HasLocalFamilyChain.neg`: negatives of families along the
  chain.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.IsFamilyOf.add`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.HasFamilyChain.add`: the sum of families which give `f`
  and `f'` gives `f + f'`, on one torus and along the chain.

## References

* Core `def:regular-terms`, `eq:regular-covariance`, `eq:small-domain-agreement`,
  `eq:step-family`; [WL] `eq:beta-split`, `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField

/-! ### The clauses of `def:regular-terms` -/

namespace RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}

/-- The sum `𝐄(U, z)` over the domains containing `z` (Core `eq:regular-covariance`) is additive in
the family of terms, there being finitely many domains (`locDomains_finite`). -/
theorem regularSumAt_add {j : ℕ} (hj : j ≤ S.k) (E E' : TermFamily (N := N) S)
    (U : Config N (SequenceAverages.N0 S)) (z : Tor (ellT S.L S.mT)) :
    regularSumAt hG j (E + E') U z = regularSumAt hG j E U z + regularSumAt hG j E' U z :=
  finsum_mem_add_distrib (s := {X | IsLocDomain S j X ∧ z ∈ X})
    ((locDomains_finite S hj).subset fun _ hX ↦ hX.1)

/-- The sum `𝐄(U, z)` over the domains containing `z` of the negative of a family of terms. -/
theorem regularSumAt_neg {j : ℕ} (hj : j ≤ S.k) (E : TermFamily (N := N) S)
    (U : Config N (SequenceAverages.N0 S)) (z : Tor (ellT S.L S.mT)) :
    regularSumAt hG j (-E) U z = -regularSumAt hG j E U z :=
  finsum_mem_neg_distrib (s := {X | IsLocDomain S j X ∧ z ∈ X}) _
    ((locDomains_finite S hj).subset fun _ hX ↦ hX.1)

end RetainedSmallField

/-! ### The agreement on the small domains -/

/-- **Sums of families which agree on the small domains agree there** (Core
`eq:small-domain-agreement`). -/
theorem Cover.AgreeOnSmallDomains.add {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {S S' : SeqDom} {d : ℕ} {hc : Cover.IsCover S S' d} {Q : PairSetting hG S}
    {Q' : PairSetting hG S'} {j : ℕ} {α₀ α₁ : ℝ} {E₁ E₂ : TermFamily (N := N) S}
    {E₁' E₂' : TermFamily (N := N) S'} (h₁ : Cover.AgreeOnSmallDomains hc Q Q' j α₀ α₁ E₁ E₁')
    (h₂ : Cover.AgreeOnSmallDomains hc Q Q' j α₀ α₁ E₂ E₂') :
    Cover.AgreeOnSmallDomains hc Q Q' j α₀ α₁ (E₁ + E₂) (E₁' + E₂') := fun X' hX' hs ↦
  ⟨(h₁ X' hX' hs).1, fun z' hz' q hq hq' ↦
    congrArg₂ (· + ·) ((h₁ X' hX' hs).2 z' hz' q hq hq') ((h₂ X' hX' hs).2 z' hz' q hq hq')⟩

/-- The negatives of families which agree on the small domains agree there. -/
theorem Cover.AgreeOnSmallDomains.neg {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
    {S S' : SeqDom} {d : ℕ} {hc : Cover.IsCover S S' d} {Q : PairSetting hG S}
    {Q' : PairSetting hG S'} {j : ℕ} {α₀ α₁ : ℝ} {E : TermFamily (N := N) S}
    {E' : TermFamily (N := N) S'} (h : Cover.AgreeOnSmallDomains hc Q Q' j α₀ α₁ E E') :
    Cover.AgreeOnSmallDomains hc Q Q' j α₀ α₁ (-E) (-E') := fun X' hX' hs ↦
  ⟨(h X' hX' hs).1, fun z' hz' q hq hq' ↦ congrArg Neg.neg ((h X' hX' hs).2 z' hz' q hq hq')⟩

namespace WilsonLoop

section Sum

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ E₀' κ : ℝ}

/-- **The covariance of the sum (`def:regular-terms`(iv)) is additive** in the family of terms. -/
theorem SumCovariant.add {E E' : TermFamily (N := N) S} (h : SumCovariant Q j α₀ α₁ E)
    (h' : SumCovariant Q j α₀ α₁ E') : SumCovariant Q j α₀ α₁ (E + E') := by
  intro hj
  obtain ⟨ε, hε, h⟩ := h hj
  obtain ⟨ε', hε', h'⟩ := h' hj
  refine ⟨min ε ε', lt_min hε hε', fun r B hB hBε U hU hX hrX ↦ ?_⟩
  simp only [regularSumAt_add hj, finsum_mem_add_distrib (S.finite_TL hj)]
  exact congrArg₂ (· + ·) (h r B hB (fun c ↦ (hBε c).trans (min_le_left _ _)) U hU hX hrX)
    (h' r B hB (fun c ↦ (hBε c).trans (min_le_right _ _)) U hU hX hrX)

/-- The covariance of the sum (`def:regular-terms`(iv)) passes to the negative of a family. -/
theorem SumCovariant.neg {E : TermFamily (N := N) S} (h : SumCovariant Q j α₀ α₁ E) :
    SumCovariant Q j α₀ α₁ (-E) := by
  intro hj
  obtain ⟨ε, hε, h⟩ := h hj
  refine ⟨ε, hε, fun r B hB hBε U hU hX hrX ↦ ?_⟩
  simp only [regularSumAt_neg hj, finsum_mem_neg_distrib _ (S.finite_TL hj)]
  exact congrArg Neg.neg (h r B hB hBε U hU hX hrX)

/-- **The sum of two families of terms with the clauses of `def:regular-terms` other than the
covariance of the sum** has them, with the bound `E₀ + E₀'`. -/
def LocalRegularTerms.add (T : LocalRegularTerms Q j α₀ α₁ E₀ κ)
    (T' : LocalRegularTerms Q j α₀ α₁ E₀' κ) : LocalRegularTerms Q j α₀ α₁ (E₀ + E₀') κ where
  E := T.E + T'.E
  holo X hX z hz := (T.holo X hX z hz).add (T'.holo X hX z hz)
  gauge_inv X hX z hz q hq w hw :=
    congrArg₂ (· + ·) (T.gauge_inv X hX z hz q hq w hw) (T'.gauge_inv X hX z hz q hq w hw)
  bound X hX z hz q hq := by
    rw [add_mul]
    exact norm_add_le_of_le (T.bound X hX z hz q hq) (T'.bound X hX z hz q hq)
  grid_covariant t ht X hX hs z hz q hq hq' := congrArg₂ (· + ·)
    (T.grid_covariant t ht X hX hs z hz q hq hq') (T'.grid_covariant t ht X hX hs z hz q hq hq')
  perm_covariant p hp X hX z hz q hq h₁ h₂ hq' := congrArg₂ (· + ·)
    (T.perm_covariant p hp X hX z hz q hq h₁ h₂ hq')
    (T'.perm_covariant p hp X hX z hz q hq h₁ h₂ hq')
  interior_local X hX z hz q hq q' hq' h h' := congrArg₂ (· + ·)
    (T.interior_local X hX z hz q hq q' hq' h h') (T'.interior_local X hX z hz q hq q' hq' h h')

@[simp]
theorem LocalRegularTerms.add_E (T : LocalRegularTerms Q j α₀ α₁ E₀ κ)
    (T' : LocalRegularTerms Q j α₀ α₁ E₀' κ) : (T.add T').E = T.E + T'.E :=
  rfl

/-- **The negative of a family of terms with the clauses of `def:regular-terms` other than the
covariance of the sum** has them, with the same bound. -/
def LocalRegularTerms.neg (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) :
    LocalRegularTerms Q j α₀ α₁ E₀ κ where
  E := -T.E
  holo X hX z hz := (T.holo X hX z hz).neg
  gauge_inv X hX z hz q hq w hw := congrArg Neg.neg (T.gauge_inv X hX z hz q hq w hw)
  bound X hX z hz q hq := (norm_neg _).trans_le (T.bound X hX z hz q hq)
  grid_covariant t ht X hX hs z hz q hq hq' :=
    congrArg Neg.neg (T.grid_covariant t ht X hX hs z hz q hq hq')
  perm_covariant p hp X hX z hz q hq h₁ h₂ hq' :=
    congrArg Neg.neg (T.perm_covariant p hp X hX z hz q hq h₁ h₂ hq')
  interior_local X hX z hz q hq q' hq' h h' :=
    congrArg Neg.neg (T.interior_local X hX z hz q hq q' hq' h h')

@[simp]
theorem LocalRegularTerms.neg_E (T : LocalRegularTerms Q j α₀ α₁ E₀ κ) : T.neg.E = -T.E :=
  rfl

/-- **The sum of two families of regular terms** (Core `def:regular-terms`) in one pair setting is
a family of regular terms with the bound `E₀ + E₀'`. -/
def _root_.CoreLean.RetainedSmallField.RegularTerms.add (T : RegularTerms Q j α₀ α₁ E₀ κ)
    (T' : RegularTerms Q j α₀ α₁ E₀' κ) : RegularTerms Q j α₀ α₁ (E₀ + E₀') κ :=
  (T.toLocalRegularTerms.add T'.toLocalRegularTerms).toRegularTerms
    (T.sumCovariant.add T'.sumCovariant)

@[simp]
theorem _root_.CoreLean.RetainedSmallField.RegularTerms.add_E (T : RegularTerms Q j α₀ α₁ E₀ κ)
    (T' : RegularTerms Q j α₀ α₁ E₀' κ) : (T.add T').E = T.E + T'.E :=
  rfl

end Sum

/-! ### Families which give functions of the unit fields of a level -/

/-- **The constants of the sum of two families along the chain**: the radii `min{α₀, α₀'}`,
`min{α₁, α₁'}`, at which both are families of regular terms (`RegularTerms.mono`), and the bound
`E₀ + E₀'`. -/
def RegularFamilyConstants.add (α α' : RegularFamilyConstants) : RegularFamilyConstants :=
  ⟨min α.α₀ α'.α₀, min α.α₁ α'.α₁, α.E₀ + α'.E₀, lt_min α.α₀_pos α'.α₀_pos,
    lt_min α.α₁_pos α'.α₁_pos, add_pos α.E₀_pos α'.E₀_pos⟩

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {P : ZeroCouplingSetting G L} {n : ℕ} {j : Fin (n + 1)}

/-- **The sum of families which give `f` and `f'` gives `f + f'`**. -/
theorem IsFamilyOf.add {m : ℕ} {f f' : (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ}
    {E E' : TermFamily (N := N) (P.levelSeqDom n m j j.is_le)} {const const' : ℂ}
    (h : IsFamilyOf f E const) (h' : IsFamilyOf f' E' const') :
    IsFamilyOf (f + f') (E + E') (const + const') := by
  filter_upwards [h, h'] with B hB hB'
  have hj : (j : ℕ) + 1 ≤ (P.levelSeqDom n m j j.is_le).k := Nat.succ_le_succ j.is_le
  rw [Pi.add_apply, Complex.ofReal_add, hB, hB', add_add_add_comm, ← Finset.sum_add_distrib]
  simp only [regularSumAt_add hj]

/-- **Families along the chain which satisfy `Φ` and `Φ'` have sums which satisfy `Φ''`**, if
`Φ''` holds for the sums `𝐄 + 𝐄'` on each torus, with the same numbers `K` and the constants
`RegularFamilyConstants.add`.  The sums agree on the small domains
(`Cover.AgreeOnSmallDomains.add`). -/
theorem HasLocalFamilyChain.add {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {Φ Φ' Φ'' : ∀ m : ℕ, PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) →
      TermFamily (N := N) (P.levelSeqDom n m j j.is_le) → Prop}
    (h : P.HasLocalFamilyChain K α j Φ) (h' : P.HasLocalFamilyChain K α' j Φ')
    (hΦ : ∀ (hM : K.A.blockThreshold ≤ L ^ P.e) (m : ℕ),
      ∀ (T : LocalRegularTerms (P.levelPairSetting K.A hM n m j j.is_le) (j + 1)
          α.α₀ α.α₁ α.E₀ K.κ)
        (T' : LocalRegularTerms (P.levelPairSetting K.A hM n m j j.is_le) (j + 1)
          α'.α₀ α'.α₁ α'.E₀ K.κ), Φ m (P.levelPairSetting K.A hM n m j j.is_le) T.E →
          Φ' m (P.levelPairSetting K.A hM n m j j.is_le) T'.E →
            Φ'' m (P.levelPairSetting K.A hM n m j j.is_le) (T.E + T'.E)) :
    P.HasLocalFamilyChain K (α.add α') j Φ'' := by
  intro hM m
  obtain ⟨T, hT, hag⟩ := h hM m
  obtain ⟨T', hT', hag'⟩ := h' hM m
  exact ⟨fun i ↦ ((T i).mono (min_le_left _ _) (min_le_left _ _) le_rfl).add
      ((T' i).mono (min_le_right _ _) (min_le_right _ _) le_rfl),
    fun i ↦ hΦ hM _ _ _ (hT i) (hT' i),
    fun i ↦ ((hag i).mono (min_le_left _ _) (min_le_left _ _)).add
      ((hag' i).mono (min_le_right _ _) (min_le_right _ _))⟩

/-- **The negatives of families along the chain** are families along the chain with the same
numbers and constants; they satisfy the condition which `Φ` puts on their negatives. -/
theorem HasLocalFamilyChain.neg {K : RegularFamilyNumbers G L} {α : RegularFamilyConstants}
    {Φ : ∀ m : ℕ, PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) →
      TermFamily (N := N) (P.levelSeqDom n m j j.is_le) → Prop}
    (h : P.HasLocalFamilyChain K α j Φ) :
    P.HasLocalFamilyChain K α j fun m Q E ↦ Φ m Q (-E) := fun hM m ↦
  let ⟨T, hT, hag⟩ := h hM m
  ⟨fun i ↦ (T i).neg, fun i ↦ by simpa only [LocalRegularTerms.neg_E, neg_neg] using hT i,
    fun i ↦ (hag i).neg⟩

/-- **Functions given by families of regular terms along the chain have sums which are** ([WL]
`eq:beta-split`, `lem:infinite-volume`(ii)): with the same numbers `K`, and the constants
`RegularFamilyConstants.add` of the sum (`HasLocalFamilyChain.add`). -/
theorem HasFamilyChain.add {K : RegularFamilyNumbers G L} {α α' : RegularFamilyConstants}
    {f f' : ∀ m : ℕ, (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
      GaugeGroup.LieSpace G.lieInput_of_compactSpace) → ℝ}
    (h : P.HasFamilyChain K α j f) (h' : P.HasFamilyChain K α' j f') :
    P.HasFamilyChain K (α.add α') j (f + f') :=
  hasFamilyChain_iff.2 <| (hasFamilyChain_iff.1 h).add (hasFamilyChain_iff.1 h')
    fun _ _ _ _ ⟨hc, _, hf⟩ ⟨hc', _, hf'⟩ ↦
      ⟨(hc.mono (min_le_left _ _) (min_le_left _ _)).add
        (hc'.mono (min_le_right _ _) (min_le_right _ _)), _, hf.add hf'⟩

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
