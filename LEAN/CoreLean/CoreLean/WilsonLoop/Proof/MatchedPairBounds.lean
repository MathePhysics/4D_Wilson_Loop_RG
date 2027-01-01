module

public import CoreLean.WilsonLoop.Proof.StoppingTermsScale

/-!
# Matched labelled terms of two runs with the pair bounds

[WL] `sec:cauchy-proof` compares two runs through a matching of their labelled terms
(`lem:matched-decomposition`) and bounds of the differences of the masses and the numerators of the
young pairs, each run being divided by a constant.  This file collects these facts for two families
of labelled terms in one property, `StoppingTerms.HasMatchedPairBounds`, and builds from it and the
bounds of the terms of each run (`lem:term-bound`, `prop:large-field-weight`) the two runs of
`RGConstruction.HasTwoRunTermBounds`.

## Main definitions

* `StoppingTerms.HasMatchedPairBounds A B m r`: the terms of `A` and `B` are matched, and the young
  pairs at the depth `m` have bounds with the rate `r`, for the runs divided by constants.

## Main statements

* `StoppingTerms.HasMatchedPairBounds.exists_twoRunTerms`: two families of labelled terms with this
  property and the bounds of `lem:term-bound` and `prop:large-field-weight` give `TwoRunTerms` with
  the bounds which `TwoRunTermBounds` asks at one index.

## References

* [WL] `lem:matched-decomposition`, `lem:shared-parameters`, `thm:lf-comparison`,
  `prop:stopping-shells`, `sec:cauchy-proof`, `eq:constant-swap`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L K' : ℕ}

/-- **The terms of two runs are matched and their young pairs are close** ([WL]
`lem:matched-decomposition`, `thm:lf-comparison`, `prop:stopping-shells`, as `sec:cauchy-proof` uses
them), for the labelled terms `A` of run A at its stopping step `K'` and `B` of run B at `K' + 1`:

* the cube system of `B` is the shift of that of `A` (`lem:shared-parameters`(i));
* there is a matching of the terms, which covers the terms of `B` without large fields at a scale
  `e` with `2 e ≤ K' + 2` (`Matching.Covers`);
* for the runs divided by constants `c_A, c_B > 0` (`smulMeasure`), the pair of the terms `ℓ₀`
  (`TrivialPairBound`) and the other young pairs at the depth `m` (`Matching.YoungPairBound`) have
  the bounds with `r`. -/
def HasMatchedPairBounds (A : StoppingTerms W L K') (B : StoppingTerms W' L (K' + 1)) (m : ℕ)
    (r : ℝ) : Prop :=
  A.cubeSystem.IsShift B.cubeSystem ∧
    ∃ (M : A.Matching B) (e : ℕ), 2 * e ≤ K' + 2 ∧ M.Covers e ∧
      ∃ (cA cB : ℝ≥0) (hA : cA ≠ 0) (hB : cB ≠ 0),
        (A.smulMeasure cA hA).TrivialPairBound (B.smulMeasure cB hB) r ∧
          (M.smulMeasure hA hB).YoungPairBound m r

variable {A : StoppingTerms W L K'} {B : StoppingTerms W' L (K' + 1)} {m : ℕ} {r : ℝ}

/-- The pair bounds hold for every larger `r`. -/
theorem HasMatchedPairBounds.mono {r' : ℝ} (h : A.HasMatchedPairBounds B m r) (hr : r ≤ r') :
    A.HasMatchedPairBounds B m r' := by
  obtain ⟨hsh, M, e, he, hM, cA, cB, hA, hB, h₀, hy⟩ := h
  exact ⟨hsh, M, e, he, hM, cA, cB, hA, hB, h₀.mono hr, hy.mono hr⟩

/-- **The two runs of [WL] `sec:cauchy-proof` at one index**: matched labelled terms with the pair
bounds (`HasMatchedPairBounds`), the bounds of `lem:term-bound` and of `prop:large-field-weight`
give `TwoRunTerms` of the numbers `W₁ = W` and `W₂ = W'` with these bounds. The runs are divided by
the constants of the pair bounds, and the constant of run B is kept (`constSwap = 0`,
`eq:constant-swap`). -/
theorem HasMatchedPairBounds.exists_twoRunTerms (h : A.HasMatchedPairBounds B m r) {W₁ W₂ : ℂ}
    (hW : W = W₁) (hW' : W' = W₂) {BE I Cw Bh δ : ℝ} (hTA : A.TermBound BE I Cw)
    (hTB : B.TermBound BE I Cw) (hLA : A.LargeFieldWeight Bh δ) (hLB : B.LargeFieldWeight Bh δ) :
    ∃ R : TwoRunTerms W₁ W₂ L K', R.runA.TermBound BE I Cw ∧ R.runB.TermBound BE I Cw ∧
      R.runA.LargeFieldWeight Bh δ ∧ R.runB.LargeFieldWeight Bh δ ∧
      R.runA.TrivialPairBound R.runB r ∧ R.toMatching.YoungPairBound m r ∧
      R.constSwap = 0 ∧ 2 * R.unmatchedScale ≤ K' + 2 := by
  obtain ⟨hsh, M, e, he, hM, cA, cB, hA, hB, h₀, hy⟩ := h
  exact ⟨{
    constSwap := 0
    swappedValue := W₂
    eq_exp_constSwap_mul := by rw [Complex.exp_zero, one_mul]
    runA := (A.smulMeasure cA hA).castNumber hW
    runB := (B.smulMeasure cB hB).castNumber hW'
    cubeSystem_isShift := hsh
    toMatching := (M.smulMeasure hA hB).castNumber hW hW'
    unmatchedScale := e
    covers := hM },
    (termBound_castNumber_iff hW).2 ((A.termBound_smulMeasure_iff cA hA).2 hTA),
    (termBound_castNumber_iff hW').2 ((B.termBound_smulMeasure_iff cB hB).2 hTB),
    (largeFieldWeight_castNumber_iff hW).2 (hLA.smulMeasure cA hA),
    (largeFieldWeight_castNumber_iff hW').2 (hLB.smulMeasure cB hB), h₀, hy, rfl, he⟩

end StoppingTerms

end WilsonLoop

end CoreLean
