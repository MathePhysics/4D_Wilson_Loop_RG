module

public import CoreLean.WilsonLoop.Proof.MatchedPairBounds

/-!
# Labelled terms with another loop

[WL] `thm:uniform-bound`, `thm:cauchy` and `prop:nonvanishing` read the labelled terms at the
stopping step through their masses `Z_ℓ` and their numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ`, and through the
bounds of the loops (`lem:term-bound`).  This file replaces the loops of any labelled terms by
loops with the same weighted expectations `w_ℓ ⟨Ŵ_ℓ⟩_ℓ`.  The replacement changes neither the terms,
the labels and the masses, nor the numerators, hence none of the statements which read only these.
It is used for the loop of the sum of Supplement `S-prop:ensemble-operation`(ii)
(`ParameterConstants.TubeSetting.summedStoppingTerms`).

## Main definitions

* `StoppingTerms.LoopReplacement T`: a loop with the term expectations of the loop of `T` on the
  terms of positive weight, and its form on `ℓ₀`.
* `StoppingTerms.replaceLoop`: the labelled terms `T` with this loop.
* `StoppingTerms.Matching.replaceLoop`: a matching of two runs is a matching of the runs with other
  loops.

## Main statements

* `StoppingTerms.termNumerator_replaceLoop`: the numerators do not change.
* `StoppingTerms.largeFieldWeight_replaceLoop_iff`: the weight of the large-field terms
  ([WL] `prop:large-field-weight`) does not change.
* `StoppingTerms.HasMatchedPairBounds.replaceLoop`: matched terms with pair bounds keep them.

## References

* [WL] `thm:stopping-identity`, `eq:stopping-identity`, `eq:term-expectation`, `lem:term-bound`,
  `prop:large-field-weight`, `lem:matched-decomposition`, `thm:lf-comparison`, `sec:cauchy-proof`.
* Supplement `S-prop:ensemble-operation`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L K' : ℕ}

/-- The numerator `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` of a term is the total mass times its summand `w_ℓ ⟨Ŵ_ℓ⟩_ℓ` in [WL]
`eq:stopping-identity`. Both sides are `0` if the total mass is `0`. -/
theorem termNumerator_eq_totalMass_mul (T : StoppingTerms W L K') (ℓ : T.expansion.Index) :
    T.termNumerator ℓ = T.totalMass * (T.expansion.weight ℓ • T.value ℓ) := by
  have hw : T.expansion.weight ℓ = T.mass ℓ / T.totalMass := by
    rw [TermExpansion.weight, totalMass,
      ← (T.expansion.hasSum_mass_toReal T.totalMass_ne_top).tsum_eq]
  have hm : T.totalMass * (T.mass ℓ / T.totalMass) = T.mass ℓ :=
    mul_div_cancel_of_imp' fun h0 ↦ le_antisymm (h0 ▸ mass_le_totalMass ℓ) (mass_nonneg ℓ)
  rw [hw, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hm]

/-- **Another loop on labelled terms with the same weighted expectations** ([WL]
`thm:stopping-identity`, `eq:term-expectation`): measurable functions on the terms of `T` with
`w_ℓ ⟨Ŵ'_ℓ⟩_ℓ = w_ℓ ⟨Ŵ_ℓ⟩_ℓ` on every term, and the form
`e^{E_const} [∏ᵢ f^{(i)} + ∑_{𝔅 ≠ ∅} Q(𝔅) w(𝔅)]` of the new loop on the support of `ℓ₀`. -/
structure LoopReplacement (T : StoppingTerms W L K') where
  /-- The new loop. -/
  loop : ∀ ℓ, (T.expansion.term ℓ).Field → ℂ
  measurable_loop : ∀ ℓ, Measurable (loop ℓ)
  /-- The constant `E_const` of the new loop on `ℓ₀`. -/
  loopConstant : ℂ
  /-- The leading words of the new loop on `ℓ₀`. -/
  leadingWord : (T.expansion.term T.trivialTerm).Field → ℂ
  /-- The sum over the nonempty families of the new loop on `ℓ₀`. -/
  familySum : (T.expansion.term T.trivialTerm).Field → ℂ
  /-- The weighted expectations are those of the loop of `T`. -/
  weight_smul_expect_eq : ∀ ℓ, T.expansion.weight ℓ • (T.expansion.term ℓ).expect (loop ℓ) =
    T.expansion.weight ℓ • T.value ℓ
  /-- The form of the new loop on the support of `ℓ₀`. -/
  loop_trivialTerm : ∀ x, (T.expansion.term T.trivialTerm).integrand x ≠ 0 →
    loop T.trivialTerm x = Complex.exp loopConstant * (leadingWord x + familySum x)

variable (T : StoppingTerms W L K') (R : T.LoopReplacement)

/-- **The labelled terms with another loop** (`LoopReplacement`): the same terms, labels and grids,
and the identity of [WL] `eq:stopping-identity` with the new loop. -/
def replaceLoop : StoppingTerms W L K' :=
  { T with
    dressedLoop := R.loop
    measurable_dressedLoop := R.measurable_loop
    loopConstant := R.loopConstant
    leadingWord := R.leadingWord
    familySum := R.familySum
    eq_tsum := T.eq_tsum.trans (tsum_congr fun ℓ ↦ (R.weight_smul_expect_eq ℓ).symm)
    dressedLoop_trivialTerm := R.loop_trivialTerm }

@[simp]
theorem expansion_replaceLoop : (T.replaceLoop R).expansion = T.expansion :=
  rfl

@[simp]
theorem trivialTerm_replaceLoop : (T.replaceLoop R).trivialTerm = T.trivialTerm :=
  rfl

@[simp]
theorem cubeSystem_replaceLoop : (T.replaceLoop R).cubeSystem = T.cubeSystem :=
  rfl

@[simp]
theorem label_replaceLoop : (T.replaceLoop R).label = T.label :=
  rfl

@[simp]
theorem mass_replaceLoop (ℓ : T.expansion.Index) : (T.replaceLoop R).mass ℓ = T.mass ℓ :=
  rfl

@[simp]
theorem totalMass_replaceLoop : (T.replaceLoop R).totalMass = T.totalMass :=
  rfl

@[simp]
theorem dressedLoop_replaceLoop : (T.replaceLoop R).dressedLoop = R.loop :=
  rfl

/-- The expectations of the terms with another loop are those of the new loop. -/
@[simp]
theorem value_replaceLoop (ℓ : T.expansion.Index) :
    (T.replaceLoop R).value ℓ = (T.expansion.term ℓ).expect (R.loop ℓ) :=
  congrArg (T.expansion.term ℓ).expect (congrFun (T.dressedLoop_replaceLoop R) ℓ)

/-- **The numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ` do not change with the loop** ([WL] `eq:term-expectation`). -/
@[simp]
theorem termNumerator_replaceLoop (ℓ : T.expansion.Index) :
    (T.replaceLoop R).termNumerator ℓ = T.termNumerator ℓ :=
  ((T.replaceLoop R).termNumerator_eq_totalMass_mul ℓ).trans <|
    (congrArg ((T.totalMass : ℂ) * ·)
      ((congrArg (T.expansion.weight ℓ • ·) (T.value_replaceLoop R ℓ)).trans
        (R.weight_smul_expect_eq ℓ))).trans (T.termNumerator_eq_totalMass_mul ℓ).symm

/-- **The weight of the large-field terms does not change with the loop** ([WL]
`prop:large-field-weight`): it reads only the masses and the labels. -/
@[simp]
theorem largeFieldWeight_replaceLoop_iff {Bh δ : ℝ} :
    (T.replaceLoop R).LargeFieldWeight Bh δ ↔ T.LargeFieldWeight Bh δ :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- The terms with another loop, at a step `K'' = K'` (`castStep`), are those at `K''` with another
loop. -/
theorem exists_castStep_replaceLoop {K'' : ℕ} (h : K' = K'') :
    ∃ R' : (T.castStep h).LoopReplacement,
      (T.replaceLoop R).castStep h = (T.castStep h).replaceLoop R' := by
  subst h
  exact ⟨R, rfl⟩

/-! ### Two runs -/

variable (A : StoppingTerms W L K') (B : StoppingTerms W' L (K' + 1))
  (RA : A.LoopReplacement) (RB : B.LoopReplacement)

variable {A B} in
/-- A matching of two runs is a matching of the runs with other loops: it reads the labels. -/
def Matching.replaceLoop (M : A.Matching B) : (A.replaceLoop RA).Matching (B.replaceLoop RB) where
  toFun := M
  injective' := M.injective
  label_agree' := M.label_agree
  map_trivialTerm' := M.map_trivialTerm
  Z_one_eq_empty' := M.Z_one_eq_empty

variable {A B} in
/-- Replacing the loops preserves the matching map of [WL] `lem:matched-decomposition`.
Deliberately omitted from `@[simp]` because `expansion_replaceLoop` rewrites the index types
first, so this lemma fails `simpNF`. -/
theorem Matching.coe_replaceLoop (M : A.Matching B) : ⇑(M.replaceLoop RA RB) = ⇑M :=
  rfl

variable {A B} in
/-- Replacing the loops preserves coverage at each depth in [WL] `lem:matched-decomposition`. -/
@[simp]
theorem Matching.covers_replaceLoop_iff (M : A.Matching B) {e : ℕ} :
    (M.replaceLoop RA RB).Covers e ↔ M.Covers e :=
  Iff.rfl

/-- The numerators of the runs with other loops, divided by a constant. -/
theorem termNumerator_smulMeasure_replaceLoop (c : ℝ≥0) (hc : c ≠ 0) (ℓ : T.expansion.Index) :
    ((T.replaceLoop R).smulMeasure c hc).termNumerator ℓ =
      (T.smulMeasure c hc).termNumerator ℓ :=
  ((T.replaceLoop R).termNumerator_smulMeasure c hc ℓ).trans <|
    (congrArg (((c : ℝ) : ℂ) * ·) (T.termNumerator_replaceLoop R ℓ)).trans
      (T.termNumerator_smulMeasure c hc ℓ).symm

/-- The bound of the pair of the terms `ℓ₀` does not see the loops, only the numerators. -/
theorem trivialPairBound_replaceLoop_iff {cA cB : ℝ≥0} (hA : cA ≠ 0) (hB : cB ≠ 0) {r : ℝ} :
    ((A.replaceLoop RA).smulMeasure cA hA).TrivialPairBound
        ((B.replaceLoop RB).smulMeasure cB hB) r ↔
      (A.smulMeasure cA hA).TrivialPairBound (B.smulMeasure cB hB) r :=
  Eq.to_iff <| congrArg (· ≤ r * ((A.smulMeasure cA hA).totalMass +
    (B.smulMeasure cB hB).totalMass)) <| congrArg (_ + ‖·‖) <| congrArg₂ (· - ·)
      (B.termNumerator_smulMeasure_replaceLoop RB cB hB B.trivialTerm)
      (A.termNumerator_smulMeasure_replaceLoop RA cA hA A.trivialTerm)

variable {A B} in
/-- The bound of the young pairs does not see the loops, only the numerators. -/
theorem Matching.youngPairBound_replaceLoop_iff (M : A.Matching B) {cA cB : ℝ≥0} (hA : cA ≠ 0)
    (hB : cB ≠ 0) {m : ℕ} {r : ℝ} :
    ((M.replaceLoop RA RB).smulMeasure hA hB).YoungPairBound m r ↔
      (M.smulMeasure hA hB).YoungPairBound m r := by
  refine Eq.to_iff (congrArg (· ≤ r * ((A.smulMeasure cA hA).totalMass +
    (B.smulMeasure cB hB).totalMass)) (congrArg (fun f ↦ ∑' ℓ, (A.youngSet m).indicator f ℓ)
      (funext fun ℓ ↦ congrArg₂ (· + ·) rfl (congrArg norm (congrArg₂ (· - ·) ?_ ?_)))))
  · rw [coe_smulMeasure, coe_replaceLoop, coe_smulMeasure]
    exact B.termNumerator_smulMeasure_replaceLoop RB cB hB (M ℓ)
  · exact A.termNumerator_smulMeasure_replaceLoop RA cA hA ℓ

variable {A B} in
/-- Matched terms with pair bounds keep them when the loops are replaced. -/
theorem HasMatchedPairBounds.replaceLoop {m : ℕ} {r : ℝ} (h : A.HasMatchedPairBounds B m r) :
    (A.replaceLoop RA).HasMatchedPairBounds (B.replaceLoop RB) m r := by
  obtain ⟨hsh, M, e, he, hM, cA, cB, hA, hB, h₀, hy⟩ := h
  exact ⟨hsh, M.replaceLoop RA RB, e, he, (M.covers_replaceLoop_iff RA RB).2 hM, cA, cB, hA, hB,
    (trivialPairBound_replaceLoop_iff A B RA RB hA hB).2 h₀,
    (M.youngPairBound_replaceLoop_iff RA RB hA hB).2 hy⟩

end StoppingTerms

end WilsonLoop

end CoreLean
