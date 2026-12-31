module

public import CoreLean.LACubeSplit
public import CoreLean.WilsonLoop.Core.OldActionTotals
public import CoreLean.WilsonLoop.Core.OldTermData

/-!
# The sum over upstream's old terms is the total of the old families

The exponent of upstream's step (`StepGeometry.dExp`, `CoreLean/StepDensity.lean`) contains the old
terms as the sum `Σ_τ (𝐄_τ(U_n(A)) - 𝐄_τ(U_{n+1}))` over the indices `τ`, the terms `(i, X, z)` of
the families and the marginal terms `(i, z)` (Core `def:old-terms`, `eq:localised-action`;
`Continuum Limit Drafts/BALABAN_CORE.tex`).  Our exponent of the fluctuation integral reads
`levelOldTotal`, the numbers `Σ_z 𝐄^{(i)}(U, z) - β_i A(U)` summed over the orders `1 ≤ i ≤ j`
(`eventually_exp_torusExponent_eq`).  On the torus of a level of the chain, where the data of the
old terms are those of the torus (`levelOldTermData`, or any `OldTermData.IsTorus`), the two are
equal: this is upstream's `old_sum_torus`, read in our families.

## Main statements

* `ZeroCouplingSetting.finsum_oldTerm_value_eq_levelOldTotal_of_isTorus`: **the sum over `τ` is
  `levelOldTotal`**, for any data of the old terms on the torus;
  `finsum_oldTerm_value_eq_levelOldTotal` for `levelOldTermData`.
* `ZeroCouplingSetting.finsum_oldTerm_value_sub_eq_levelOldTotal_sub`: the sum of the differences,
  for the families `oldRegularTerms` of the step, as it stands in upstream's exponent.

## References

* Core `def:old-terms`, `eq:regular-sum`, `eq:localised-action`, proof of
  `thm:small-field-step`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages RetainedSmallField GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- **The sum over the old terms on the torus of a level is the total of the old families** (Core
`def:old-terms`, `eq:regular-sum`; upstream's `old_sum_torus`): for data `OD` of the old terms on
the torus (`OldTermData.IsTorus`), families `𝐄_i` of terms of all orders, of which those of the
orders `i + 1`, `i < j`, are the families `𝐄'_i` of `levelOldTotal`, and coefficients which agree
at the orders `i + 1`, `i < j`,

`Σ_τ 𝐄_τ(U) = Σ_{i < j} (Σ_z 𝐄'_i(U, z) - β_{i+1} A(U))`. -/
theorem finsum_oldTerm_value_eq_levelOldTotal_of_isTorus {β β' : ℕ → ℝ} {n m j : ℕ} (hj : j ≤ n)
    {OD : OldTermData (P.levelSeqDom n m j hj) j} (hOD : OD.IsTorus)
    {E : ℕ → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {E' : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    (hE : ∀ i : Fin j, E (i + 1) = E' i) (hβ : ∀ i : Fin j, β (i + 1) = β' (i + 1))
    (U : Config N (P.chainScales n m).size) :
    ∑ᶠ (τ : OldTerm (P.levelSeqDom n m j hj)) (_ : τ.Mem OD),
        τ.value G.lieInput_of_compactSpace OD E β (U.cast (P.size_eq_N0_levelSeqDom hj)) =
      P.levelOldTotal β' hj E' U := by
  have hk : j ≤ (P.levelSeqDom n m j hj).k := hj.trans n.le_succ
  rw [old_sum_torus G.lieInput_of_compactSpace hk hOD, levelOldTotal]
  refine (Finset.sum_bij (fun (i : Fin j) _ ↦ (i : ℕ) + 1)
    (fun i _ ↦ Finset.mem_Icc.2 ⟨Nat.succ_pos _, i.is_lt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ_injective h))
    (fun i hi ↦ ?_) (fun i _ ↦ ?_)).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
    exact ⟨⟨i - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel h1⟩
  · rw [hE i, hβ i, action_cast]
    rfl

/-- **The sum over the old terms of `levelOldTermData` is the total of the old families**
(`finsum_oldTerm_value_eq_levelOldTotal_of_isTorus`). -/
theorem finsum_oldTerm_value_eq_levelOldTotal (β : ℕ → ℝ) {n m j : ℕ} (hj : j ≤ n) (Nt : ℕ)
    {E : ℕ → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    {E' : Fin j → TermFamily (N := N) (P.levelSeqDom n m j hj)}
    (hE : ∀ i : Fin j, E (i + 1) = E' i) (U : Config N (P.chainScales n m).size) :
    ∑ᶠ (τ : OldTerm (P.levelSeqDom n m j hj)) (_ : τ.Mem (P.levelOldTermData n m j hj Nt)),
        τ.value G.lieInput_of_compactSpace (P.levelOldTermData n m j hj Nt) E β
          (U.cast (P.size_eq_N0_levelSeqDom hj)) =
      P.levelOldTotal β hj E' U :=
  P.finsum_oldTerm_value_eq_levelOldTotal_of_isTorus hj (P.isTorus_levelOldTermData n m j hj Nt)
    hE (fun _ ↦ rfl) U

/-- **The old terms in the exponent of upstream's step are ours** (Core `eq:localised-action`,
`def:old-terms`): for the families `oldRegularTerms` of all orders made of the old families `T_i`,
`i < j`, of the step, and two configurations `U`, `U'` of the torus,

`Σ_τ (𝐄_τ(U) - 𝐄_τ(U')) = 𝐒(U) - 𝐒(U')`, `𝐒 = levelOldTotal`.

Upstream's exponent `StepGeometry.dExp` has this sum at a minimal field for the moved data, which is
the moved minimiser `U_j(A)` (`eventually_minimalField_movedData_and_gaugeFix_eq`), and at the
background of the step. -/
theorem finsum_oldTerm_value_sub_eq_levelOldTotal_sub (β : ℕ → ℝ) {n m j : ℕ} (hj : j ≤ n)
    (Nt : ℕ) {Q : PairSetting G.lieInput_of_compactSpace (P.levelSeqDom n m j hj)}
    {α₀ α₁ E₀ κ : ℝ} (hE₀ : 0 ≤ E₀) (T : ∀ i : Fin j, RegularTerms Q (i + 1) α₀ α₁ E₀ κ)
    (U U' : Config N (P.chainScales n m).size) :
    ∑ᶠ (τ : OldTerm (P.levelSeqDom n m j hj)) (_ : τ.Mem (P.levelOldTermData n m j hj Nt)),
        (τ.value G.lieInput_of_compactSpace (P.levelOldTermData n m j hj Nt)
            (fun i ↦ (oldRegularTerms hE₀ T i).E) β (U.cast (P.size_eq_N0_levelSeqDom hj)) -
          τ.value G.lieInput_of_compactSpace (P.levelOldTermData n m j hj Nt)
            (fun i ↦ (oldRegularTerms hE₀ T i).E) β (U'.cast (P.size_eq_N0_levelSeqDom hj))) =
      P.levelOldTotal β hj (fun i ↦ (T i).E) U - P.levelOldTotal β hj (fun i ↦ (T i).E) U' := by
  have hE (i : Fin j) : (oldRegularTerms hE₀ T (i + 1)).E = (T i).E := by
    rw [oldRegularTerms_succ]
  have hk : j ≤ (P.levelSeqDom n m j hj).k := hj.trans n.le_succ
  rw [← P.finsum_oldTerm_value_eq_levelOldTotal β hj Nt
      (E := fun i ↦ (oldRegularTerms hE₀ T i).E) hE U,
    ← P.finsum_oldTerm_value_eq_levelOldTotal β hj Nt
      (E := fun i ↦ (oldRegularTerms hE₀ T i).E) hE U']
  exact finsum_mem_sub_distrib _ _ (oldTerms_finite hk _)

end WilsonLoop.ZeroCouplingSetting

end CoreLean
