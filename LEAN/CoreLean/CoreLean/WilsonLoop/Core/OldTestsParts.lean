module

public import CoreLean.WilsonLoop.Core.OldTestsSmallData
public import CoreLean.WilsonLoop.Core.OldTests

/-!
# The parts of `lem:old-tests`

Core `lem:old-tests` (`Continuum Limit Drafts/BALABAN_CORE.tex`; its hypotheses are in
`Core/OldTests.lean`) has three parts, which are here five statements:

* (i), first statement: the old plaquette tests pass on the new region, `f_□(V_n) ≤ ε_n`.  The
  Core compares, on `□^{∼2}`, the minimiser of a cube of `𝗌_n` with that of the cube of `𝗌_{n+1}`
  which contains it.
* (i), second statement: `‖V_{n,𝔱}(y, x) - 1‖ < ε_n`, from the deviation tests and the continuity
  of the transports (`lem:moved-transports`(ii), (iii)).
* (ii), first assertion: the data of the new sequence are regular, from the plaquette tests of the
  step alone.
* (ii), second and third assertions: the minimal configuration `U_{n+1}` of the new data has small
  plaquettes on `Ω_{n+1}`, and `V^{(n)}` is close to `V_n` on `𝖻(Ω_{n+1})`.  The Core compares
  `U_{n+1}` with the minimisers of the cubes of `Ω_{n+1}`, as in (i); its proof uses the first
  assertion of (ii) and the second statement of (i).
* (iii), first claim: `V^{(n)}` is close to the reference fields `V^{(n)}_{□'}` of the cubes with
  `□'^{∼4} ⊂ Ω_{n+1}`: this is `lem:localised-background`(iii) with `Y = □'^{∼4}`.

This file states each of them as a property of the numbers and the tests, so that they can be
proved apart.  Each holds at all smaller numbers when it holds at some, so that the parts can be
combined: numbers at which each part holds are proved to exist in the form "at all small numbers"
(`∀ᶠ O in OldTestsConstants.atSmall, …`: a small `c₈` and a large `C₁₂`; where the part reads the
rate, `∀ᶠ O in OldTestsConstants.atSmallLE δ, …` with a bound `δ` on it).  The conclusion of the
lemma is their conjunction, `OldTestsConstants.Holds` (`Core/OldTestsHolds.lean`), which extends
the five structures.

## Main definitions

* `CoreLean.WilsonLoop.OldTestsConstants.PlaquetteTestsHold`,
  `CoreLean.WilsonLoop.OldTestsConstants.TransportsHold`: the two statements of (i) at the numbers.
* `CoreLean.WilsonLoop.OldTestsConstants.NewDataRegular`,
  `CoreLean.WilsonLoop.OldTestsConstants.NewBackgroundHolds`: the first assertion and the other two
  assertions of (ii) at the numbers.
* `CoreLean.WilsonLoop.OldTestsConstants.ReferenceFieldHolds`: the first claim of (iii) at the
  numbers.

## Main statements

* `OldTestsConstants.PlaquetteTestsHold.mono`, `TransportsHold.mono`, `NewDataRegular.mono`,
  `NewBackgroundHolds.mono`, `ReferenceFieldHolds.mono`: each part holds at smaller numbers.

## References

* Core, `lem:old-tests` and its proofs of (i) and of (ii), (iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace OldTestsConstants

/-! ### The parts -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- **`lem:old-tests`(i), first statement, at the numbers `O`** (Core), for the tests `H` of a
cube system: for every step `n + 1` of a label `ℓ` of the order `n`, with the choice `σ`, and
every gauge field `V_n` of `T^{(n)}` under the hypotheses on the numbers (`OldTestsNumbers`), at
which the factors of the tests of `def:step-regions`(i) and (iii) for the cubes of `Ω^{∼2}_{n+1}`
do not vanish (`HistoryTests.StepTestsPass`), `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in
`Ω^∼_{n+1}`. -/
structure PlaquetteTestsHold (O : OldTestsConstants) (H : HistoryTests C G) : Prop where
  /-- `f_□(V_n) ≤ ε_n` for the cubes `□` of `𝗌_n` in `Ω^∼_{n+1}`. -/
  plaquetteTest_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ c ∈ (C.s n hk.le).inner ((C.r (n + 1) hk).unionSites (enlarge ↑σ.region)),
      H.cubeTest.plaquetteTest n hk.le c Vn ≤ H.ε n

/-- **`lem:old-tests`(i), second statement, at the numbers `O`** (Core), for the tests `H` of a
cube system: at every step and every gauge field `V_n` under the hypotheses on the numbers
(`OldTestsNumbers`), at which the factors of the tests of `def:step-regions`(i) and (iii) for the
cubes of `Ω^{∼2}_{n+1}` do not vanish (`HistoryTests.StepTestsPass`),
`‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for the points `x` of `T^{(n)}` whose block of order one has its
centre `y` in `Ω^∼_{n+1}`, for the transport rule `𝔱` of the tests.

The rule of the tests is here any `TransportRule`.  The lemma has the statement for the Core's two
rules, `ax` and `m` (`MinimiserConstants.IsMinimalOrbit.eventually_transportsHold`,
`Core/OldTestsTransports.lean`), whose transports of close fields are close
(`lem:close-transports`, `lem:moved-transports`(ii), (iii)): the numbers of the lemma are those for
the tests with one of these rules (`MinimiserConstants.IsOldTestsConstants`). -/
structure TransportsHold (O : OldTestsConstants) (H : HistoryTests C G) : Prop where
  /-- `‖V_{n,𝔱}(y, x) - 1‖ < ε_n` for `y ∈ T^{(n+1)} ∩ Ω^∼_{n+1}` and `x ∈ B^1(y)`. -/
  transport_lt : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (Vn : GField G (C.cellNum n)), H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn →
    ∀ z : Site (C.cellNum n),
      (C.cells (n + 1) hk).centre (parent (C.cells n hk.le) (C.cells (n + 1) hk) z) ∈
        (C.r (n + 1) hk).unionSites (enlarge ↑σ.region) →
      (‖((H.𝔱.transport n hk Vn z : GLN) : Mat) - 1‖₊ : ℝ≥0∞) < H.ε n

/-- **`lem:old-tests`(ii), first assertion, at the numbers `O`** (Core), for the tests `H` of a
cube system and the numbers `M₁ = L^{eM₁}` and `R₂` of the supports: at every step under the
hypotheses on the numbers (`OldTestsNumbers`) and on the data of the label (`OldTestsRegular`), if
the factors of the tests of `def:step-regions`(i) do not vanish, the data of the new sequence are
regular with the constant `ε'` on `W`. -/
structure NewDataRegular (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) :
    Prop where
  /-- The data of the new sequence are regular with the constant `ε'` on `W`.  The tests of
  `def:step-regions`(iii) are not needed. -/
  isRegularData : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) (H.newDataConstant ε)

/-- **`lem:old-tests`(ii), second and third assertions, at the numbers `O`** (Core), for the tests
`H` of a cube system, the numbers `M₁ = L^{eM₁}` and `R₂` of the supports and the number `B₃` of
`thm:minimiser`: at every step under the hypotheses on the numbers (`OldTestsNumbers`) and on the
data of the label (`OldTestsRegular`), if the factors of the tests of `def:step-regions`(i) and
(iii) do not vanish (`HistoryTests.StepTestsPass`), the minimal configuration `U_{n+1}` of the new
data has `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`, and
`‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` on `𝖻(Ω_{n+1})`. -/
structure NewBackgroundHolds (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ)
    (B₃ : ℝ) : Prop where
  /-- Second assertion: `|U_{n+1}(∂p) - 1| ≤ 2 B₃ ε_{n+1} (a₀/a_{n+1})²` on `Ω_{n+1}`. -/
  hasSmallPlaquettes : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    (ℓ.step σ hLR).toDomainSeq.HasSmallPlaquettes (n + 1)
      (H.stepMinimiser ℓ σ hLR W.sites V Vn) (2 * B₃ * (H.ε (n + 1)).toReal)
  /-- Third assertion: `‖V_n(b) V^{(n)}(b)⁻¹ - 1‖ ≤ C₁₂ ε_n` for `b ∈ 𝖻(Ω_{n+1})`. -/
  bondDeviation_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n) (σ : ℓ.StepChoice hk)
    (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n)) (V : Data G C.toScales)
    (heM₁ : eM₁ ≤ C.mT + C.k) (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.StepTestsPass ℓ σ Vn → H.OldTestsRegular O ℓ σ hLR Vn V W ε →
    ∀ b ∈ C.stepBonds hk σ.region,
      bondDeviation Vn (H.stepEvaluationField ℓ σ hLR W.sites V Vn) b ≤
        ENNReal.ofReal O.C₁₂ * H.ε n

/-- The last two assertions of (ii) are for tests with the rule `m` (`OldTestsParams`), so that
they may be proved under this hypothesis on the tests. -/
theorem NewBackgroundHolds.of_usesMeanTransports {O : OldTestsConstants} {H : HistoryTests C G}
    {eM₁ R₂ : ℕ} {B₃ : ℝ} (h : H.UsesMeanTransports → O.NewBackgroundHolds H eM₁ R₂ B₃) :
    O.NewBackgroundHolds H eM₁ R₂ B₃ where
  hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    (h hreg.usesMeanTransports).hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg
  bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    (h hreg.usesMeanTransports).bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg

/-- **`lem:old-tests`(iii), first claim, at the numbers `O`** (Core), for the tests `H` of a cube
system and the numbers `M₁ = L^{eM₁}` and `R₂` of the supports: at every step under the hypotheses
on the numbers (`OldTestsNumbers`), at which the factors of the tests of `def:step-regions`(i) do
not vanish, and under the regularity of the new data (`OldTestsNewRegular`), for a cube `□'` of
`𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`,
`‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂`. -/
structure ReferenceFieldHolds (O : OldTestsConstants) (H : HistoryTests C G) (eM₁ R₂ : ℕ) :
    Prop where
  /-- `‖V^{(n)}(b) V^{(n)}_{□'}(b)⁻¹ - 1‖ ≤ C₁₂ e^{-¼ δ₂ M₂ R_{n+1}} ε̂` for the cubes `□'` of
  `𝗌_{n+1}` with `□'^{∼4} ⊂ Ω_{n+1}` and `b ∈ (□'^{∼2})^*`.  The tests of `def:step-regions`(iii)
  are not needed, and of the regularity only that of the new data (`OldTestsNewRegular`), as the
  Core says in the proofs of (iii) and of `lem:step-term`.  The tests (i) are a hypothesis of the
  Core's lemma, kept here; the proof does not use them
  (`MinimiserConstants.IsLocalisedBackgroundConstants.bondDeviation_cubeReferenceField_le`,
  `Core/OldTestsReference.lean`, is the bound without them). -/
  bondDeviation_cubeReferenceField_le : ∀ (n : ℕ) (hk : n < C.k) (ℓ : Label C n)
    (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) (Vn : GField G (C.cellNum n))
    (V : Data G C.toScales) (heM₁ : eM₁ ≤ C.mT + C.k)
    (W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂) (ε : ℝ),
    H.OldTestsNumbers O n → H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0 →
    H.OldTestsNewRegular O ℓ σ hLR Vn V W ε →
    ∀ c : (C.s (n + 1) hk).Idx,
      cubeSupport C (n + 1) hk c 4 ⊆ (C.r (n + 1) hk).unionSites σ.region →
      ∀ b ∈ deviationBonds n hk c,
        bondDeviation (H.stepEvaluationField ℓ σ hLR W.sites V Vn)
            (H.cubeTest.cubeReferenceField H.𝔱 n hk c
              (stepAverage C.toScales H.cubeTest.hr n hk Vn)) b ≤
          ENNReal.ofReal (O.tailBound C (n + 1) * ε)

variable {O : OldTestsConstants} {H : HistoryTests C G} {eM₁ R₂ : ℕ} {B₃ : ℝ}

/-! ### The parts at smaller numbers -/

variable {O' : OldTestsConstants}

/-- The first statement of `lem:old-tests`(i), from the lemma. -/
theorem Holds.toPlaquetteTestsHold (h : O.Holds H eM₁ R₂ B₃) : O.PlaquetteTestsHold H :=
  ⟨h.plaquetteTest_le⟩

/-- The first assertion of `lem:old-tests`(ii), from the lemma. -/
theorem Holds.toNewDataRegular (h : O.Holds H eM₁ R₂ B₃) : O.NewDataRegular H eM₁ R₂ :=
  ⟨h.isRegularData⟩

/-- The second and third assertions of `lem:old-tests`(ii), from the lemma. -/
theorem Holds.toNewBackgroundHolds (h : O.Holds H eM₁ R₂ B₃) : O.NewBackgroundHolds H eM₁ R₂ B₃ where
  hasSmallPlaquettes := h.hasSmallPlaquettes
  bondDeviation_le := h.bondDeviation_le

/-- The first statement of `lem:old-tests`(i) holds at smaller numbers, at which the hypotheses
on the numbers are stronger (`HistoryTests.OldTestsNumbers.mono`). -/
theorem PlaquetteTestsHold.mono (h : O.PlaquetteTestsHold H) (hle : O' ≤ O) :
    O'.PlaquetteTestsHold H where
  plaquetteTest_le n hk ℓ σ Vn hnum := h.plaquetteTest_le n hk ℓ σ Vn (hnum.mono hle)

/-- The second statement of `lem:old-tests`(i) holds at smaller numbers. -/
theorem TransportsHold.mono (h : O.TransportsHold H) (hle : O' ≤ O) : O'.TransportsHold H where
  transport_lt n hk ℓ σ Vn hnum := h.transport_lt n hk ℓ σ Vn (hnum.mono hle)

/-- The first assertion of `lem:old-tests`(ii) holds at smaller numbers. -/
theorem NewDataRegular.mono (h : O.NewDataRegular H eM₁ R₂) (hle : O' ≤ O) :
    O'.NewDataRegular H eM₁ R₂ where
  isRegularData n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg :=
    h.isRegularData n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hP (hreg.mono hle)

/-- The second and third assertions of `lem:old-tests`(ii) hold at smaller numbers, with their
larger `C₁₂`. -/
theorem NewBackgroundHolds.mono (h : O.NewBackgroundHolds H eM₁ R₂ B₃) (hle : O' ≤ O) :
    O'.NewBackgroundHolds H eM₁ R₂ B₃ where
  hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg :=
    h.hasSmallPlaquettes n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hT (hreg.mono hle)
  bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hT hreg b hb :=
    (h.bondDeviation_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hT (hreg.mono hle) b hb).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle.2.2) _)

/-- The first claim of `lem:old-tests`(iii) holds at smaller numbers, at which its bound is larger
(`OldTestsConstants.ofReal_tailBound_mul_le_of_le`). -/
theorem ReferenceFieldHolds.mono (h : O.ReferenceFieldHolds H eM₁ R₂) (hle : O' ≤ O) :
    O'.ReferenceFieldHolds H eM₁ R₂ where
  bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε hnum hP hreg c hc b hb :=
    (h.bondDeviation_cubeReferenceField_le n hk ℓ σ hLR Vn V heM₁ W ε (hnum.mono hle) hP
      (hreg.mono hle) c hc b hb).trans (ofReal_tailBound_mul_le_of_le hle C (n + 1) ε)

end OldTestsConstants

end WilsonLoop

end CoreLean

end
