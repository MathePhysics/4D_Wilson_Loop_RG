module

public import CoreLean.WilsonLoop.Core.MinimiserTests
public import CoreLean.WilsonLoop.Core.OldTestsParts
public import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The conclusion of `lem:old-tests` and its numbers

Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`; the statement of the Core and the
hypotheses of the lemma are in `Core/OldTests.lean`) concludes with five statements on the tests of
a step, which are the structures of `Core/OldTestsParts.lean`.  This file gives their conjunction,
the numbers `c₈`, `C₁₂`, `δ₂` at which it holds, and its consequences in the form in which the later
sections use them.

## Main definitions

* `CoreLean.WilsonLoop.OldTestsConstants.Holds`: the conclusion of the lemma at the numbers, for
  the tests of one cube system; it extends the five parts.
* `CoreLean.WilsonLoop.MinimiserConstants.IsC₈Choice`: the Core's choice of `c₈` in the proof,
  `10 B₃ L² c₈ ≤ a^v_1` and `3 L² c₈ ≤ a_∘`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOldTestsConstants`: the numbers are those of the lemma
  for the numbers of `thm:minimiser` and the block size `M_c`: `c₈` is the Core's choice, and the
  conclusion holds for the tests of every cube system with these numbers.

## Main statements

* `CoreLean.WilsonLoop.OldTestsConstants.holds_iff`: the conclusion of the lemma is the
  conjunction of its five parts.
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_oldTestsHolds`: `lem:old-tests`,
  and `IsMinimalOrbit.exists_isOldTestsConstants`: the numbers of the lemma with the Core's choice
  of `c₈`, proved from it and the numbers of `lem:localised-background` (both in
  `Core/OldTestsExistence.lean`).
* (i) is `h.plaquetteTest_le` and `h.transport_lt` for `h : O.Holds …`, fields of the parts
  `PlaquetteTestsHold` and `TransportsHold`;
  `OldTestsConstants.Holds.softChi_plaquetteTest_eq_one`: the factors of `χ_n` equal one on the
  cubes of `Ω^∼_{n+1}`.
* (ii) is `h.isRegularData`, `h.hasSmallPlaquettes` and `h.bondDeviation_le`, of `NewDataRegular`
  and `NewBackgroundHolds`; `OldTestsConstants.Holds.oldTestsNewRegular`: its first assertion as
  the hypothesis of (iii).
* (iii), first claim, is `h.bondDeviation_cubeReferenceField_le`, of `ReferenceFieldHolds`, under
  the regularity of the new data;
  `OldTestsConstants.Holds.bondDeviation_reference_le_of_mem_innerCubes`: its case of the cubes in
  `Ω^{∼-1}_{n+1}`; `Holds.deviation_le_two_mul`: (iii), second claim, proved from the first.
* `OldTestsConstants.Holds.mono`, `MinimiserConstants.IsC₈Choice.mono`,
  `MinimiserConstants.IsOldTestsConstants.mono`: the lemma holds at all smaller numbers.

## Implementation notes

* **The parts.**  `Holds` extends the five structures: `h : O.Holds …` gives a part as
  `h.toNewDataRegular` and an assertion of the lemma as `h.isRegularData`.
* **The choice of `c₈`.**  The proof of the lemma chooses `c₈` so small that `10 B₃ L² c₈ ≤ a^v_1`
  and `ε' ≤ 3 L² c₈ ≤ a_∘` (`eq:a-star`); the second makes the localised data of the steps of
  `lem:localised-background` regular, which `prop:boundary-change` uses.  Both are carried by the
  numbers of the lemma (`IsC₈Choice`), the second as `3 L² c₈ ≤ a_∘` for the threshold of numbers
  of `lem:localised-background` (`IsLocalisedBackgroundConstants`), below which the data of `U_Y`
  are regular in every setting of that lemma (`MixedDataRegular`, proved in its proof);
  at the steps the localised data are regular
  (`HistoryTests.BoundaryChangeStep.isRegularData_mixedData`, `Core/LocalisedBackgroundStep.lean`).
  The consequences of `10 B₃ L² c₈ ≤ a^v_1` for `ε'` are in `Core/NewDataConstant.lean`.
* **(iii), second claim.**  The field `V_n` of the step has the coordinates `A` about `V^{(n)}`
  (`thm:fluctuation-coordinates`), `V_n(b) = e^{i g_n A(b)} V^{(n)}(b)` on the bonds of
  `(□'^{∼2})^*`, and the Core uses only `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ g_n ‖A(b)‖`.  The statement
  here is for any magnitudes `a(b) ≥ ‖V_n(b) V^{(n)}(b)⁻¹ - 1‖` on `(□'^{∼2})^*`, the test
  `f''_{□'}` being `fluctuationTest` of the magnitudes (`def:step-regions`(v)).

## References

* Core, `lem:old-tests` and its proof, `def:step-regions`, `eq:a-star`,
  `lem:localised-background`, `thm:minimiser`, `prop:boundary-change`.
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

/-! ### The conclusion -/

namespace OldTestsConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

end OldTestsConstants

/-! ### The numbers of the lemma -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **The choice of `c₈` in the proof of `lem:old-tests`** (Core), for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}`:
* "We take `c₈` so small that `10 B₃ L² c₈ ≤ a^v_1`" (the proof of (ii)).  Then the constant
  `ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data has
  `4 B₃ ε' = 8 B₃ L² (1 + κ_s) ε̂ ≤ 10 B₃ L² c₈ ≤ a^v_1` (`κ_s ≤ ¼`, `ε̂ ≤ c₈`;
  `IsC₈Choice.four_mul_B₃_mul_newDataConstant_le`, `Core/NewDataConstant.lean`), so that
  `thm:minimiser` applies to the data of the new sequence (the proofs of (iii) and of
  `prop:boundary-change`(i)).
* `ε' ≤ 3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of `lem:two-minimisers` (`eq:a-star`; the proofs
  of (iii) and of `prop:boundary-change`(i)): the threshold of numbers of
  `lem:localised-background` (`IsLocalisedBackgroundConstants`), which then applies to the data
  of the new sequence of the steps.  By it the localised data of the steps are regular in the
  setting of `thm:minimiser` for the tests (`HistoryTests.MinimiserSetting`;
  `HistoryTests.BoundaryChangeStep.isRegularData_mixedData`, from
  `IsLocalisedBackgroundConstants.mixedDataRegular`). -/
structure IsC₈Choice (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (O : OldTestsConstants) : Prop where
  /-- `10 B₃ L² c₈ ≤ a^v_1`. -/
  ten_mul_B₃_mul_le : 10 * K.B₃ * L ^ 2 * O.c₈ ≤ K.a₁v
  /-- `3 L² c₈ ≤ a_∘`, for the threshold `a_∘` of numbers of `lem:localised-background`
  (`MinimiserConstants.IsLocalisedBackgroundConstants`). -/
  exists_three_mul_le_aCirc : ∃ Q : LocalisedBackgroundConstants,
    K.IsLocalisedBackgroundConstants hr hG eMc Q ∧ 3 * (L : ℝ) ^ 2 * O.c₈ ≤ Q.aCirc

/-- **Numbers of `lem:old-tests` with the choice of `c₈` in its proof** (Core): the lemma holds with
them (`IsOldTestsConstants`), and `c₈` is as small as the later proofs ask (`IsC₈Choice`). -/
structure IsOldTestsChoice (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (eMc : ℕ) (O : OldTestsConstants) : Prop where
  isOldTestsConstants : K.IsOldTestsConstants hr hG eMc O
  isC₈Choice : K.IsC₈Choice hr hG eMc O

end MinimiserConstants

/-! ### Consequences -/

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

end OldTestsConstants.Holds

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

end MinimiserConstants

end WilsonLoop

end CoreLean
