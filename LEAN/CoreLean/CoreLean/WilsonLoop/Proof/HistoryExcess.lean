module

public import CoreLean.WilsonLoop.Proof.HistoryPairRates

/-!
# The summed excesses of the young pairs, from charges in the two runs — [WL] `thm:lf-comparison`

The last statement of [WL] `thm:lf-comparison` bounds the excesses `σ` of the tests of the
nontrivial young pairs, summed with the history factor `e^{C_w P}`, by a small rate times the masses
of the two runs.  Its proof bounds the excess of a pair by integrals in each of the two runs with
one marked position, and the number of positions costs a factor `1 + P`, which the history factor
absorbs.  This file does the summation: if the excess of every young pair is at most
`r (1 + P) (u + v)`, with a charge `u` of the term of run A and a charge `v` of the matched term of
run B, then the sum of the excesses with the factor `e^{b P}` is at most `r` times the sums of the
two charges with the factor `e^{(b + 1) P}`.

## Main statements

* `StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le`: the summed
  excesses of the nontrivial young pairs.
* `Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le_of_mass` uses the masses as
  charges when they suffice for the bound on each pair.

## Implementation notes

The charges are arbitrary nonnegative functions, since the majorant of a marked sharp shell need not
be a small multiple of the mass of its own term.  Only the injectivity of the matching is used: the
charges of the young terms of run B which are not matched are dropped.

The conclusion has the form of the hypotheses `hs` and `ht` of
`StoppingTerms.Matching.youngPairEstimateWith_of_rates`, with `b = C_w` and `r` a multiple of
`e^{-cH} + w`.

## References

* [WL] `eq:history-quantities`, `eq:young-old`, `thm:lf-comparison`, `sec:cauchy-proof`.
* Supplement `def:matched-terms`(iii), `eq:excess-tests`, `prop:two-run-density-operation`.
-/

public section

open Set

namespace CoreLean.WilsonLoop.StoppingTerms

variable {W W' : ℂ} {L k : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L (k + 1)}

/-- **The summed excesses of the nontrivial young pairs, from charges in the two runs** (the last
step for the excesses in [WL] `thm:lf-comparison`, with `1 + P ≤ e^P` as in `sec:cauchy-proof`), for
a matching which keeps the histories `H`, `J`.  Assumed here, at the depth `m` of `eq:young-old`:

* `hs` assumes the excess `σ i` of a young pair is nonnegative and at most
  `r (1 + P) (u i + v (M i))` for nonnegative charges `u`, `v` of the two runs (expected from
  Supplement `eq:excess-tests` for the sharp tests and from the proof of [WL]
  `thm:lf-comparison` for the soft tests).
* `ha`, `hb`, `hA`, `hB`: the charges of the young terms of each run, with the history factor
  `e^{(b + 1) P}`, are summable with sums at most `ZA` and `ZB` (expected from the proof of [WL]
  `prop:large-field-weight` with one marked position).

Then the excesses with the history factor `e^{b P}` are summable, with sum at most
`r (ZA + ZB)`. -/
theorem Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le
    {M : A.Matching B} {H : A.ComponentHistory} {J : B.ComponentHistory}
    (hM : M.PreservesHistory H J) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (m : ℕ) {b r : ℝ} (hr : 0 ≤ r)
    (u : A.expansion.Index → ℝ) (v : B.expansion.Index → ℝ) (σ : A.expansion.Index → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hs : ∀ i ∈ H.youngSet m, 0 ≤ σ i ∧ σ i ≤ r * (1 + H.totalVolume i) * (u i + v (M i)))
    {ZA ZB : ℝ}
    (ha : Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight (b + 1) i * u i))
    (hb : Summable ((J.youngSet m).indicator fun j ↦ J.historyWeight (b + 1) j * v j))
    (hA : ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight (b + 1) l * u l) i ≤ ZA)
    (hB : ∑' j, (J.youngSet m).indicator (fun l ↦ J.historyWeight (b + 1) l * v l) j ≤ ZB) :
    Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight b i * σ i) ∧
      ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight b l * σ l) i ≤ r * (ZA + ZB) := by
  set f := (H.youngSet m).indicator fun i ↦ H.historyWeight (b + 1) i * u i
  set g := (J.youngSet m).indicator fun j ↦ J.historyWeight (b + 1) j * v j
  have hg₀ : ∀ j, 0 ≤ g j := indicator_nonneg fun j _ ↦
    mul_nonneg (J.historyWeight_pos _ j).le (hv j)
  -- the charges of run B, read on the matched terms
  have hgM : Summable fun i ↦ g (M i) := hb.comp_injective M.injective
  have hgM' : ∑' i, g (M i) ≤ ZB := (tsum_comp_le_tsum_of_inj hb hg₀ M.injective).trans hB
  have h₀ : ∀ i, 0 ≤ (H.youngSet m).indicator (fun l ↦ H.historyWeight b l * σ l) i :=
    indicator_nonneg fun i hi ↦ mul_nonneg (H.historyWeight_pos b i).le (hs i hi).1
  -- the bound of each young pair: the factor `1 + P` is absorbed by the history factor
  have hle : ∀ i, (H.youngSet m).indicator (fun l ↦ H.historyWeight b l * σ l) i ≤
      r * (f i + g (M i)) := fun i ↦ by
    by_cases hi : i ∈ H.youngSet m
    · have hMi : M i ∈ J.youngSet m := (hM.apply_mem_youngSet_iff hC).2 hi
      simp only [f, g, indicator_of_mem hi, indicator_of_mem hMi, hM.historyWeight_apply hC]
      calc H.historyWeight b i * σ i
          ≤ H.historyWeight b i * (r * (1 + H.totalVolume i) * (u i + v (M i))) :=
            mul_le_mul_of_nonneg_left (hs i hi).2 (H.historyWeight_pos b i).le
        _ = r * ((1 + H.totalVolume i) * H.historyWeight b i * (u i + v (M i))) := by ring
        _ ≤ r * (H.historyWeight (b + 1) i * (u i + v (M i))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (H.one_add_totalVolume_mul_historyWeight_le b i) (add_nonneg (hu i) (hv _))) hr
        _ = _ := by ring
    · have hMi : M i ∉ J.youngSet m := mt (hM.apply_mem_youngSet_iff hC).1 hi
      simp only [f, g, indicator_of_notMem hi, indicator_of_notMem hMi, add_zero, mul_zero, le_refl]
  have hmaj : Summable fun i ↦ r * (f i + g (M i)) := (ha.add hgM).mul_left r
  have hsum := hmaj.of_nonneg_of_le h₀ hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hmaj).trans ?_⟩
  rw [tsum_mul_left, ha.tsum_add hgM]
  exact mul_le_mul_of_nonneg_left (add_le_add hA hgM') hr

/-- The summation step of [WL] `thm:lf-comparison` when the charges are the masses.
We assume the large-field weight estimates (expected from `prop:large-field-weight`) and
the bound `hs` on each young pair. This special case applies only when the two masses
suffice to control the excess. -/
theorem Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le_of_mass
    {M : A.Matching B} {H : A.ComponentHistory} {J : B.ComponentHistory}
    (hM : M.PreservesHistory H J) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (m : ℕ) {b r Bh δA δB : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b + 1) (hbh : b + 1 ≤ Bh)
    (hA : A.LargeFieldWeightWith H.volume Bh δA) (hB : B.LargeFieldWeightWith J.volume Bh δB)
    (σ : A.expansion.Index → ℝ)
    (hs : ∀ i ∈ H.youngSet m, 0 ≤ σ i ∧
      σ i ≤ r * (1 + H.totalVolume i) * (A.mass i + B.mass (M i))) :
    Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight b i * σ i) ∧
      ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight b l * σ l) i ≤
        r * (δA * A.mass A.trivialTerm + δB * B.mass B.trivialTerm) := by
  obtain ⟨hsA, htA⟩ := H.summable_and_tsum_youngSet_historyWeight_mul_mass_le m hA hb hbh
  obtain ⟨hsB, htB⟩ := J.summable_and_tsum_youngSet_historyWeight_mul_mass_le m hB hb hbh
  exact hM.summable_and_tsum_weight_mul_excess_le hC m hr A.mass B.mass σ
    A.mass_nonneg B.mass_nonneg hs hsA hsB htA htB

end CoreLean.WilsonLoop.StoppingTerms
