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

/-- **The conclusion of `lem:old-tests` at the numbers `O`** (Core), for the tests `H` of a cube
system, the numbers `M₁ = L^{eM₁}` and `R₂` of the supports and the number `B₃` of
`thm:minimiser`.  For every step `n + 1` of a label `ℓ` of the order `n`, with the choice `σ`, and
every gauge field `V_n` of `T^{(n)}` under the hypotheses on the numbers (`OldTestsNumbers`), at
which the factors of the tests of `def:step-regions`(i) for the cubes of `Ω^{∼2}_{n+1}` do not
vanish:

* (i) if also the factors of the tests of `def:step-regions`(iii) do not vanish
  (`HistoryTests.StepTestsPass`), then `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in
  `Ω^∼_{n+1}` (`plaquetteTest_le`, of `PlaquetteTestsHold`) and `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for the
  points `x` of `T^{(n)}` whose block of order one has its centre `y` in `Ω^∼_{n+1}`
  (`transport_lt`, of `TransportsHold`);
* (ii) under the hypothesis `OldTestsRegular` on the data of the label, the data of the new
  sequence are regular with the constant `ε'` on `W` (`isRegularData`, of `NewDataRegular`); if also
  the tests of the step pass, the minimal configuration `U_{n+1}` of the new data has
  `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}` (`hasSmallPlaquettes`), and
  `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})` (`bondDeviation_le`; both of
  `NewBackgroundHolds`);
* (iii) under the regularity of the new data (`OldTestsNewRegular`, which (ii) gives under
  `OldTestsRegular`), for a cube `□'` of `𝗌_{n+1}` with
  `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`,
  `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`
  (`bondDeviation_cubeReferenceField_le`, of `ReferenceFieldHolds`).

The second claim of (iii) follows (`Holds.deviation_le_two_mul`). -/
structure Holds (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) (B₃ : ℝ) : Prop
    extends O.PlaquetteTestsHold H, O.TransportsHold H, O.NewDataRegular H eM₁ R₂,
      O.NewBackgroundHolds H eM₁ R₂ B₃, O.ReferenceFieldHolds H eM₁ R₂

/-- **The conclusion of `lem:old-tests` is its parts**: the two statements of (i), the first
assertion of (ii), its other two assertions, and the first claim of (iii). -/
theorem holds_iff {O : OldTestsConstants} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {B₃ : ℝ} :
    O.Holds H eM₁ R₂ B₃ ↔
      O.PlaquetteTestsHold H ∧ O.TransportsHold H ∧ O.NewDataRegular H eM₁ R₂ ∧
        O.NewBackgroundHolds H eM₁ R₂ B₃ ∧ O.ReferenceFieldHolds H eM₁ R₂ :=
  ⟨fun h ↦ ⟨h.toPlaquetteTestsHold, h.toTransportsHold, h.toNewDataRegular,
      h.toNewBackgroundHolds, h.toReferenceFieldHolds⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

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

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- The choice of `c₈` holds at every smaller numbers. -/
theorem IsC₈Choice.mono {O' : OldTestsConstants} (h : K.IsC₈Choice hr hG eMc O) (hle : O' ≤ O) :
    K.IsC₈Choice hr hG eMc O' where
  ten_mul_B₃_mul_le := by
    refine le_trans ?_ h.ten_mul_B₃_mul_le
    have : 0 ≤ 10 * K.B₃ * (L : ℝ) ^ 2 := by have := K.one_le_B₃; positivity
    exact mul_le_mul_of_nonneg_left hle.1 this
  exists_three_mul_le_aCirc :=
    let ⟨Q, hQ, hc⟩ := h.exists_three_mul_le_aCirc
    ⟨Q, hQ, (mul_le_mul_of_nonneg_left hle.1 (by positivity)).trans hc⟩

/-- **The numbers of `lem:old-tests` for the numbers `K` of `thm:minimiser` and the block size
`M_c = L^{eMc}`** (Core): the conclusion of the lemma (`OldTestsConstants.Holds`) holds at `O` for
the tests of every cube system which are formed with `K` and `M_c`
(`HistoryTests.UsesMinimiserConstants`: the scale factor `L`, the radius `r_G`, the block size
`M_c` and the numbers `M₁`, `a^v_0`, `a^v_1`), with the numbers `M₁`, `R₂` of the supports and `B₃`
of `K`.  The numbers are uniform in the cube system
(its `k`, the size of the torus, `M`, `M₂` and `R_j`) and in the numbers `κ_s`, `ε_j`, `ϑ_j` of the
tests.

The rule `𝔱` of the tests is one of the Core's two, `ax` or `m` (`def:transports`), in the form
`∃ t, TransportRule.ofRetained _ hr hG t = H.𝔱`; tests which use the mean transports have it
(`HistoryTests.UsesMinimiserConstants.exists_ofRetained_eq`).  The type `TransportRule` has other
rules, and the second statement of (i) is not expected for all of them: the transports of a rule
need not depend continuously on the field.

The number `c₈` is moreover the Core's choice in the proof of the lemma
(`MinimiserConstants.IsC₈Choice`), by which `thm:minimiser` applies to the data of the new sequence
and the localised data of the steps are regular (`lem:localised-background`). -/
structure IsOldTestsConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (O : OldTestsConstants) : Prop where
  /-- `c₈` is the Core's choice: `10 B₃ L² c₈ ≤ a^v_1`, and `3 L² c₈ ≤ a_∘`, by which the
  localised data of the steps are regular. -/
  isC₈Choice : K.IsC₈Choice hr hG eMc O
  /-- The conclusion of the lemma holds at `O` for the tests of every cube system with the numbers
  `K` and `M_c` and one of the Core's transport rules. -/
  holds : ∀ (C : CubeSystem) (H : HistoryTests C G), H.UsesMinimiserConstants K hr hG eMc →
    H.UsesAxialOrMeanTransports → O.Holds H K.eM₁ K.R₂ K.B₃

end MinimiserConstants

/-! ### Consequences -/

namespace OldTestsConstants.Holds

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {O : OldTestsConstants} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-- **The conclusion of `lem:old-tests` is weaker at smaller numbers**: if it holds at `O`, it holds
at numbers `O' ≤ O`, with a smaller `c₈`, a smaller rate `δ₂` and a larger `C₁₂`, at which the
hypotheses are stronger (`HistoryTests.OldTestsNumbers.mono`) and the bound of (iii) is weaker
(`OldTestsConstants.ofReal_tailBound_mul_le_of_le`); each part does. -/
theorem mono {O' : OldTestsConstants} (h : O.Holds H eM₁ R₂ B₃) (hle : O' ≤ O) :
    O'.Holds H eM₁ R₂ B₃ where
  toPlaquetteTestsHold := h.toPlaquetteTestsHold.mono hle
  toTransportsHold := h.toTransportsHold.mono hle
  toNewDataRegular := h.toNewDataRegular.mono hle
  toNewBackgroundHolds := h.toNewBackgroundHolds.mono hle
  toReferenceFieldHolds := h.toReferenceFieldHolds.mono hle

/-- **`lem:old-tests`(ii), first assertion, as the hypothesis of (iii)**: under the hypothesis
`OldTestsRegular` on the data of the label and the tests of `def:step-regions`(i), the data of the
new sequence are regular (`OldTestsNewRegular`). -/
theorem oldTestsNewRegular (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsRegular O ℓ σ hLR Vn V W ε) : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε :=
  ⟨hreg.toOldTestsParams, h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg⟩

/-- **`lem:old-tests`(i), the factors of `χ_n`**: at the scales `n ≥ 1` the factors
`χ̄(f_□(V_n)/ε_n)` of the test function `χ_n` of the label equal one on the cubes of `𝗌_n` in
`Ω^∼_{n+1}`. -/
theorem softChi_plaquetteTest_eq_one (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} (hn : n ≠ 0)
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {Vn : GField G (C.cellNum n)}
    (hnum : H.OldTestsNumbers O n) (hT : H.StepTestsPass ℓ σ Vn) {c : (C.s n hk.le).Idx}
    (hc : c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region))) :
    softChi H.κs (H.cubeTest.test n hk.le c Vn / H.ε n) = 1 := by
  have hle := h.plaquetteTest_le n hk ℓ σ Vn hnum hT c hc
  rw [CubeTestParams.plaquetteTest_of_ne_zero _ hn] at hle
  exact softChi_eq_one hnum.κs_pos (ENNReal.div_le_of_le_mul (by rwa [one_mul]))

/-- **`lem:old-tests`(iii), first claim, for the cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}`**: their
sets `□'^{∼4}` lie in `Ω_{n+1}` (`CubeSystem.cubeSupport_four_subset_unionSites`). -/
theorem bondDeviation_reference_le_of_mem_innerCubes (h : O.Holds H eM₁ R₂ B₃) {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)}
    {Vn : GField G (C.cellNum n)} {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ deviationBonds n hk c) :
    bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
        (H.cubeTest.cubeReferenceField H.𝔱 n hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn))
        b ≤
      ENNReal.ofReal (O.tailBound C (n + 1) * ε) :=
  h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c
    (CubeSystem.cubeSupport_four_subset_unionSites hc) b hb

/-- **`lem:old-tests`(iii), second claim** (Core): for a cube `□'` of `𝗌_{n+1}` in
`Ω^{∼-1}_{n+1}`, if the field `V_n` deviates from `V^{(n)}` by at most `a(b)` at the bonds `b` of
`(□'^{∼2})^*` and the test of the fluctuation `f''_{□'}` of the magnitudes `a` is below `ϑ_n`, then
`f'_{□'}(V_n) ≤ 2 ϑ_n`.  For the field `V_n = e^{i g_n A} V^{(n)}` of the coordinates `A` the
magnitudes `a(b) = g_n ‖A(b)‖` bound the deviation.  Proved from the first claim (with
`C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂ ≤ ϑ_n`) and the triangle inequality of the deviation
(`CubeTestParams.deviationTest_le_add`); the tests of `def:step-regions`(i) make the plaquette
test of `□'` finite. -/
theorem deviation_le_two_mul (h : O.Holds H eM₁ R₂ B₃) {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)}
    {V : Data G C.toScales} {heM₁ : eM₁ ≤ C.mT + C.k}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hnum : H.OldTestsNumbers O n)
    (hP : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : H.OldTestsNewRegular O ℓ σ hLR Vn V W ε) {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ C.innerCubes hk σ.region)
    {a : Fin 4 × Site (C.cellNum n) → ℝ≥0∞}
    (ha : ∀ b ∈ deviationBonds n hk c,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤ a b)
    (hf : fluctuationTest hk a c < H.ϑ n) :
    H.deviation n hk c Vn ≤ 2 * H.ϑ n := by
  -- the plaquette test of `□'` is finite: its factor of the tests of `def:step-regions`(i) is not
  -- zero
  have htest :
      H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤ := by
    intro htop
    refine H.plaquetteTestProduct_ne_zero_iff.1 hP c
      (Label.mem_inner_stepTestRegion_of_mem_innerCubes hc) ?_
    rw [htop, ENNReal.top_div_of_ne_top hnum.ε_succ_ne_top, softChi_top]
  rw [two_mul]
  refine H.cubeTest.deviationTest_le_add (W := H.stepEvaluationField ℓ σ hLR W.sites V Vn) htest
    (fun b hb ↦ ?_) fun b hb ↦ ?_
  · exact ((ha b hb).trans_lt ((fluctuationTest_lt_iff (bot_lt_iff_ne_bot.2
      hnum.ϑ_pos.ne')).1 hf b hb)).le
  · exact (h.bondDeviation_reference_le_of_mem_innerCubes hnum hP hreg hc hb).trans
      hreg.tailBound_mul_le

end OldTestsConstants.Holds

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {O : OldTestsConstants}

/-- **The numbers of `lem:old-tests` stay numbers of the lemma at smaller numbers**: the choice of
`c₈` (`IsC₈Choice.mono`) and the conclusion (`OldTestsConstants.Holds.mono`) hold at `O' ≤ O`. -/
theorem IsOldTestsConstants.mono {O' : OldTestsConstants}
    (hO : K.IsOldTestsConstants hr hG eMc O) (hle : O' ≤ O) :
    K.IsOldTestsConstants hr hG eMc O' where
  isC₈Choice := hO.isC₈Choice.mono hle
  holds C H hU h𝔱 := (hO.holds C H hU h𝔱).mono hle

end MinimiserConstants

end WilsonLoop

end CoreLean
