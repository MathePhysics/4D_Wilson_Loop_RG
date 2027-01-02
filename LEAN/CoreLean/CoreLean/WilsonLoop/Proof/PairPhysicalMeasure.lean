module

public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.StoppingTermsScale
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.MapWithDensity

/-!
# Presenting stopping terms by integrals and by weighted pushforwards

[WL] `sec:shells` writes the density of each run as the product of its tests and the
rest of its integrand against a common measure. The two maps into the physical variables
of Supplement `def:matched-terms` (ii) can have different source spaces.

The comparison reads only the mass and the numerator of each term, so that a presentation
can also be given by these two integrals alone, without a map from the fields of the term.

## Main definitions and results

* `IntegralPresentation` writes a real number and a complex number as the integrals of a
  density `test * rest` and of this density times a word.
* `StoppingTerms.TermPresentation` is such a presentation of the mass and numerator of a term.
  `StoppingTerms.TermPresentation.smulMeasure` scales it with the run.
* `StoppingTerms.PairPresentation.ofTermPresentations` pairs two of them on one measure space.
* `StoppingTerms.WeightedPushforward` records one term's map, density factors and word
  together with the hypotheses of `StoppingTerms.integrable_and_integral_eq_of_map_weighted`.
* `StoppingTerms.WeightedPushforward.mass_eq_integral` and
  `StoppingTerms.WeightedPushforward.termNumerator_eq_integral` express the mass and
  numerator as integrals against the common measure. They give
  `StoppingTerms.WeightedPushforward.toTermPresentation`.
* `StoppingTerms.WeightedPushforward.smulMeasure` scales the rest of the density with the run.
* `StoppingTerms.PairPresentation.ofWeightedPushforward` pairs two such records for [WL]
  `eq:three-piece` and `sec:cauchy-proof`. The space, measure, tests, rests and words are
  the supplied data by definition. It is the pair of the two term presentations
  (`StoppingTerms.PairPresentation.ofWeightedPushforward_eq`).

## Implementation notes

Applying the same integral formula to the constant one and to the word avoids dividing
by the mass of the term. Only the weighted measure of each source term needs to be finite.
The common measure need not be finite or σ-finite. The maps need only be almost everywhere
measurable and may identify different fields.

Each map identity uses the unnormalised term measure `(Re F)⁺ τ`. For [WL]
`thm:lf-comparison` and `sec:cauchy-proof`, apply `WeightedPushforward.smulMeasure`
to each record with the inverse of its run's positive trivial-term constant before
pairing them. This leaves the common measure, tests and words unchanged.

## Physical inputs

* The maps and their measurability are assumed here (expected from Supplement
  `def:matched-terms` and `lem:matched-terms`).
* The tests and rests are assumed nonnegative almost everywhere, their product almost
  everywhere measurable. The pushforward identities for the input weighted measures
  are also assumed here (expected from [WL] `sec:shells` and `thm:lf-comparison`).
* The conditional words, their measurability for the image measures, integrability
  after composition and the numerator identities are assumed here (expected from [WL]
  `eq:term-expectation` and `sec:cauchy-proof`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

/-- A mass `m` and a numerator `z` written as integrals against one measure, in the form of
[WL] `eq:term-integral`, `eq:term-expectation` and `sec:shells`: `m = ∫ test * rest` and
`z = ∫ test * rest * word`, with both integrands integrable and both factors of the density
nonnegative almost everywhere. Nothing ties the space to the fields of a term. In particular
`m` and `z` can be supplied by any other expansion with the same two numbers. -/
@[ext]
structure IntegralPresentation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℝ) (z : ℂ) where
  /-- The product of the tests and indicators. -/
  test : Ω → ℝ
  /-- The remaining factor of the density. -/
  rest : Ω → ℝ
  /-- The conditional word. -/
  word : Ω → ℂ
  test_nonneg : 0 ≤ᵐ[μ] test
  rest_nonneg : 0 ≤ᵐ[μ] rest
  integrable_density : Integrable (fun x ↦ test x * rest x) μ
  integrable_density_smul_word : Integrable (fun x ↦ (test x * rest x) • word x) μ
  /-- The density integrates to the mass. -/
  mass_eq : m = ∫ x, test x * rest x ∂μ
  /-- The density times the word integrates to the numerator. -/
  numerator_eq : z = ∫ x, (test x * rest x) • word x ∂μ

namespace IntegralPresentation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m m' : ℝ} {z z' : ℂ}

/-- The same density and word present equal numbers. This moves a presentation between two
expansions whose masses and numerators in [WL] `eq:term-integral` and `eq:term-expectation`
agree. -/
@[simps]
def congr (p : IntegralPresentation μ m z) (hm : m' = m) (hz : z' = z) :
    IntegralPresentation μ m' z' where
  test := p.test
  rest := p.rest
  word := p.word
  test_nonneg := p.test_nonneg
  rest_nonneg := p.rest_nonneg
  integrable_density := p.integrable_density
  integrable_density_smul_word := p.integrable_density_smul_word
  mass_eq := hm.trans p.mass_eq
  numerator_eq := hz.trans p.numerator_eq

/-- Multiplying the rest of the density by a constant `c ≥ 0` multiplies the mass and the
numerator by `c`. -/
@[simps]
def constMul (p : IntegralPresentation μ m z) (c : ℝ≥0) :
    IntegralPresentation μ (c * m) ((c : ℝ) * z) where
  test := p.test
  rest x := c * p.rest x
  word := p.word
  test_nonneg := p.test_nonneg
  rest_nonneg := p.rest_nonneg.mono fun _ hx ↦ mul_nonneg c.coe_nonneg hx
  integrable_density := by
    simpa only [mul_left_comm] using p.integrable_density.const_mul (c : ℝ)
  integrable_density_smul_word := by
    simpa only [mul_left_comm, mul_smul, Pi.smul_def] using
      p.integrable_density_smul_word.smul (c : ℝ)
  mass_eq := by
    simp_rw [mul_left_comm (p.test _), integral_const_mul, ← p.mass_eq]
  numerator_eq := by
    simp_rw [mul_left_comm (p.test _), mul_smul (c : ℝ), integral_smul, ← p.numerator_eq,
      Complex.real_smul]

end IntegralPresentation

namespace StoppingTerms

variable {W W' : ℂ} {L k r : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L r}
  {i : A.expansion.Index} {j : B.expansion.Index}

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The mass and numerator of one term in common variables, as in [WL] `eq:term-integral`,
`eq:term-expectation` and `sec:shells`. The map, density and word with the stated identities
are assumed here (expected from Supplement `lem:matched-terms` and [WL] `thm:lf-comparison`,
`sec:cauchy-proof`). The map identity uses the weighted measure of the input term. The word
is almost everywhere strongly measurable for the image measure. Its composition with the
map must be integrable and reproduce the numerator after integration. -/
theorem integrable_and_integral_eq_of_map_weighted
    (φ : (A.expansion.term i).Field → Ω) (t u : Ω → ℝ) (v : Ω → ℂ)
    (ht : 0 ≤ᵐ[μ] t) (hu : 0 ≤ᵐ[μ] u)
    (hm : AEMeasurable (fun x ↦ t x * u x) μ)
    (hφ : AEMeasurable φ (A.expansion.term i).weighted)
    (he : (A.expansion.term i).weighted.map φ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (t x * u x)))
    (hv : AEStronglyMeasurable v ((A.expansion.term i).weighted.map φ))
    (hi : Integrable (v ∘ φ) (A.expansion.term i).weighted)
    (hn : A.termNumerator i = ∫ y, v (φ y) ∂(A.expansion.term i).weighted) :
    Integrable (fun x ↦ t x * u x) μ ∧ Integrable (fun x ↦ (t x * u x) • v x) μ ∧
      A.mass i = (∫ x, t x * u x ∂μ) ∧ A.termNumerator i = ∫ x, (t x * u x) • v x ∂μ := by
  have hw : 0 ≤ᵐ[μ] fun x ↦ t x * u x := by
    filter_upwards [ht, hu] with x htx hux
    exact mul_nonneg htx hux
  -- Transport an observable with values in a real normed space, for use with ℝ and ℂ.
  have transport {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : Ω → E) (hg : AEStronglyMeasurable g ((A.expansion.term i).weighted.map φ))
      (hgi : Integrable (g ∘ φ) (A.expansion.term i).weighted) :
      Integrable (fun x ↦ (t x * u x) • g x) μ ∧
        (∫ y, g (φ y) ∂(A.expansion.term i).weighted) = ∫ x, (t x * u x) • g x ∂μ := by
    obtain ⟨hiff, hint⟩ :=
      Measure.integrable_comp_iff_and_integral_comp_of_map_eq_withDensity hφ hw hm he g hg
    exact ⟨hiff.mp hgi, hint⟩
  -- The source integral of one is the mass, even for a term of mass zero.
  have := (A.expansion.term i).isFiniteMeasure_weighted
    (A.expansion.mass_ne_top A.totalMass_ne_top i)
  have hmass := transport (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const (integrable_const _)
  simp only [integral_const, Measure.real, ExpansionTerm.weighted_apply_univ, smul_eq_mul,
    mul_one] at hmass
  obtain ⟨hword, hnum⟩ := transport v hv hi
  exact ⟨hmass.1, hword, hmass.2, hn.trans hnum⟩

/-- The data for one term in the common variables of [WL] `sec:shells`. The physical map
and its measurability are assumed here (expected from Supplement `def:matched-terms` (ii)
and `lem:matched-terms`). The density of the image of the input weighted measure, the
integrability of the pullback of the word and the numerator identity are assumed here
(expected from [WL] `thm:lf-comparison`, `eq:term-expectation` and `sec:cauchy-proof`). -/
structure WeightedPushforward {W : ℂ} {L n : ℕ} (A : StoppingTerms W L n)
    (i : A.expansion.Index) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- The map from the fields of this term to the common variables. -/
  φ : (A.expansion.term i).Field → Ω
  /-- The product of the tests and indicators. -/
  test : Ω → ℝ
  /-- The remaining factor of the density. -/
  rest : Ω → ℝ
  /-- The conditional word. -/
  word : Ω → ℂ
  test_nonneg : 0 ≤ᵐ[μ] test
  rest_nonneg : 0 ≤ᵐ[μ] rest
  aemeasurable_density : AEMeasurable (fun x ↦ test x * rest x) μ
  aemeasurable_map : AEMeasurable φ (A.expansion.term i).weighted
  /-- The pushforward of the unnormalised term measure has density `test * rest`. -/
  map_eq : (A.expansion.term i).weighted.map φ =
    μ.withDensity (fun x ↦ ENNReal.ofReal (test x * rest x))
  aestronglyMeasurable_word : AEStronglyMeasurable word ((A.expansion.term i).weighted.map φ)
  integrable_word_comp : Integrable (word ∘ φ) (A.expansion.term i).weighted
  /-- Integrating the pullback of the word recovers the term numerator. -/
  numerator_eq : A.termNumerator i = ∫ y, word (φ y) ∂(A.expansion.term i).weighted

/-- The mass and numerator of one stopping term as integrals over common variables, in the
form of [WL] `eq:term-integral`, `eq:term-expectation` and `sec:shells`. Unlike
`WeightedPushforward`, this asks for no map from the fields of the term and no density of an
image measure. -/
abbrev TermPresentation {W : ℂ} {L n : ℕ} (A : StoppingTerms W L n) (i : A.expansion.Index)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :=
  IntegralPresentation μ (A.mass i) (A.termNumerator i)

/-- Scaling a run multiplies the rest of the density by the same scalar, as in
`WeightedPushforward.smulMeasure`. For the normalisation of [WL] `thm:lf-comparison` and
`sec:cauchy-proof`, take `c` to be the inverse of the positive constant of the run's trivial
term. -/
@[simps! test rest word]
noncomputable def TermPresentation.smulMeasure {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n}
    {i : A.expansion.Index} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : A.TermPresentation i μ) (c : ℝ≥0) (hc : c ≠ 0) :
    (A.smulMeasure c hc).TermPresentation i μ :=
  (p.constMul c).congr (A.mass_smulMeasure c hc i) (A.termNumerator_smulMeasure c hc i)

namespace WeightedPushforward

variable {W : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {i : A.expansion.Index}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integrable density and weighted word give the mass and numerator of [WL]
`eq:term-integral` and `eq:term-expectation`, even when the term has zero mass. -/
theorem integrals (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ p.test x * p.rest x) μ ∧
      Integrable (fun x ↦ (p.test x * p.rest x) • p.word x) μ ∧
      A.mass i = (∫ x, p.test x * p.rest x ∂μ) ∧
      A.termNumerator i = ∫ x, (p.test x * p.rest x) • p.word x ∂μ :=
  integrable_and_integral_eq_of_map_weighted μ p.φ p.test p.rest p.word p.test_nonneg
    p.rest_nonneg p.aemeasurable_density p.aemeasurable_map p.map_eq
    p.aestronglyMeasurable_word p.integrable_word_comp p.numerator_eq

/-- The density in [WL] `eq:term-integral` is integrable against the common measure. -/
theorem integrable_density (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ p.test x * p.rest x) μ := p.integrals.1

/-- The weighted word in [WL] `eq:term-expectation` is integrable on the common space. -/
theorem integrable_density_smul_word (p : A.WeightedPushforward i μ) :
    Integrable (fun x ↦ (p.test x * p.rest x) • p.word x) μ := p.integrals.2.1

/-- The term mass in common variables, as in [WL] `eq:term-integral`. -/
theorem mass_eq_integral (p : A.WeightedPushforward i μ) :
    A.mass i = ∫ x, p.test x * p.rest x ∂μ := p.integrals.2.2.1

/-- The numerator of [WL] `eq:term-expectation` in common variables. -/
theorem termNumerator_eq_integral (p : A.WeightedPushforward i μ) :
    A.termNumerator i = ∫ x, (p.test x * p.rest x) • p.word x ∂μ := p.integrals.2.2.2

/-- A weighted pushforward presents the mass and numerator of its term by integrals with the
same test, rest and word. The map and the law of its image are forgotten. -/
@[simps]
def toTermPresentation (p : A.WeightedPushforward i μ) : A.TermPresentation i μ where
  test := p.test
  rest := p.rest
  word := p.word
  test_nonneg := p.test_nonneg
  rest_nonneg := p.rest_nonneg
  integrable_density := p.integrable_density
  integrable_density_smul_word := p.integrable_density_smul_word
  mass_eq := p.mass_eq_integral
  numerator_eq := p.termNumerator_eq_integral

/-- Scaling a run multiplies the rest of its density by the same scalar. For the
normalisation of [WL] `thm:lf-comparison` and `sec:cauchy-proof`, take `c` to be the inverse
of the positive constant of the run's trivial term. -/
@[simps]
noncomputable def smulMeasure (p : A.WeightedPushforward i μ) (c : ℝ≥0) (hc : c ≠ 0) :
    (A.smulMeasure c hc).WeightedPushforward i μ :=
  have hweighted : ((A.smulMeasure c hc).expansion.term i).weighted =
      (c : ℝ≥0∞) • (A.expansion.term i).weighted :=
    (A.expansion.term i).weighted_smulMeasure c
  have hmap : ((A.smulMeasure c hc).expansion.term i).weighted.map p.φ =
      (c : ℝ≥0∞) • (A.expansion.term i).weighted.map p.φ :=
    (congrArg (Measure.map p.φ) hweighted).trans (Measure.map_smul _ p.aemeasurable_map)
  { φ := p.φ
    test := p.test
    rest := fun x ↦ (c : ℝ) * p.rest x
    word := p.word
    test_nonneg := p.test_nonneg
    rest_nonneg := p.rest_nonneg.mono fun _ hx ↦ mul_nonneg c.coe_nonneg hx
    aemeasurable_density := by
      simp_rw [mul_left_comm (p.test _) (c : ℝ)]
      exact p.aemeasurable_density.const_mul _
    aemeasurable_map := by
      rw [hweighted]
      exact p.aemeasurable_map.mono_ac Measure.smul_absolutelyContinuous
    map_eq := by
      refine hmap.trans ?_
      rw [p.map_eq, ← withDensity_smul' _ _ ENNReal.coe_ne_top]
      congr 1
      funext x
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm (p.test x), ENNReal.ofReal_mul c.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
    aestronglyMeasurable_word :=
      p.aestronglyMeasurable_word.mono_ac
        (hmap.absolutelyContinuous.trans Measure.smul_absolutelyContinuous)
    integrable_word_comp := by
      rw [hweighted]
      exact p.integrable_word_comp.smul_measure ENNReal.coe_ne_top
    numerator_eq := by
      rw [termNumerator_smulMeasure, p.numerator_eq, hweighted]
      exact (integral_smul_nnreal_measure _ c).symm }

end WeightedPushforward

/-- Present two terms on one measure space from the integrals giving their masses and
numerators ([WL] `sec:shells`). Each term keeps its own test, rest and word for
`eq:three-piece` and `sec:cauchy-proof`. This construction supplies no comparison estimates. -/
@[simps μ testA testB restA restB wordA wordB]
def PairPresentation.ofTermPresentations
    {W W' : ℂ} {L n m : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L m}
    {i : A.expansion.Index} {j : B.expansion.Index} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (a : A.TermPresentation i μ) (b : B.TermPresentation j μ) :
    A.PairPresentation B i j where
  Ω := Ω
  μ := μ
  testA := a.test
  testB := b.test
  restA := a.rest
  restB := b.rest
  wordA := a.word
  wordB := b.word
  testA_nonneg := a.test_nonneg
  testB_nonneg := b.test_nonneg
  restA_nonneg := a.rest_nonneg
  restB_nonneg := b.rest_nonneg
  integrable_massA := a.integrable_density
  integrable_massB := b.integrable_density
  integrable_numeratorA := a.integrable_density_smul_word
  integrable_numeratorB := b.integrable_density_smul_word
  mass_left := a.mass_eq
  mass_right := b.mass_eq
  termNumerator_left := a.numerator_eq
  termNumerator_right := b.numerator_eq

/-- Present two terms on the common measure of [WL] `sec:shells` from their supplied
weighted pushforwards. Each term keeps its own test, rest and word for `eq:three-piece`
and `sec:cauchy-proof`. This construction supplies no comparison estimates. -/
noncomputable def PairPresentation.ofWeightedPushforward
    {W W' : ℂ} {L n m : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L m}
    {i : A.expansion.Index} {j : B.expansion.Index} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (a : A.WeightedPushforward i μ) (b : B.WeightedPushforward j μ) :
    A.PairPresentation B i j :=
  { Ω := Ω
    μ := μ
    testA := a.test
    testB := b.test
    restA := a.rest
    restB := b.rest
    wordA := a.word
    wordB := b.word
    testA_nonneg := a.test_nonneg
    testB_nonneg := b.test_nonneg
    restA_nonneg := a.rest_nonneg
    restB_nonneg := b.rest_nonneg
    integrable_massA := a.integrable_density
    integrable_massB := b.integrable_density
    integrable_numeratorA := a.integrable_density_smul_word
    integrable_numeratorB := b.integrable_density_smul_word
    mass_left := a.mass_eq_integral
    mass_right := b.mass_eq_integral
    termNumerator_left := a.termNumerator_eq_integral
    termNumerator_right := b.termNumerator_eq_integral }

/-- The pair of two weighted pushforwards reads only the integrals which they give. -/
theorem PairPresentation.ofWeightedPushforward_eq
    {W W' : ℂ} {L n m : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L m}
    {i : A.expansion.Index} {j : B.expansion.Index} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (a : A.WeightedPushforward i μ) (b : B.WeightedPushforward j μ) :
    PairPresentation.ofWeightedPushforward a b =
      PairPresentation.ofTermPresentations a.toTermPresentation b.toTermPresentation :=
  rfl

/-- `PairPresentation.ofWeightedPushforward` with separate arguments. The two maps,
densities, word integrability and numerator identities are assumed here (expected from
Supplement `def:matched-terms` (ii), `lem:matched-terms` and [WL] `eq:term-expectation`,
`sec:shells`, `thm:lf-comparison`, `sec:cauchy-proof`). Each map identity uses its input
term's weighted measure, with no further normalisation hypothesis. -/
@[deprecated "Use `PairPresentation.ofWeightedPushforward` with two `WeightedPushforward` records."
  (since := "2027-01-01")]
noncomputable def PairPresentation.ofMapWeighted
    (φA : (A.expansion.term i).Field → Ω) (tA uA : Ω → ℝ) (vA : Ω → ℂ)
    (htA : 0 ≤ᵐ[μ] tA) (huA : 0 ≤ᵐ[μ] uA)
    (hmA : AEMeasurable (fun x ↦ tA x * uA x) μ)
    (hφA : AEMeasurable φA (A.expansion.term i).weighted)
    (heA : (A.expansion.term i).weighted.map φA =
      μ.withDensity (fun x ↦ ENNReal.ofReal (tA x * uA x)))
    (hvA : AEStronglyMeasurable vA ((A.expansion.term i).weighted.map φA))
    (hiA : Integrable (vA ∘ φA) (A.expansion.term i).weighted)
    (hnA : A.termNumerator i = ∫ y, vA (φA y) ∂(A.expansion.term i).weighted)
    (φB : (B.expansion.term j).Field → Ω) (tB uB : Ω → ℝ) (vB : Ω → ℂ)
    (htB : 0 ≤ᵐ[μ] tB) (huB : 0 ≤ᵐ[μ] uB)
    (hmB : AEMeasurable (fun x ↦ tB x * uB x) μ)
    (hφB : AEMeasurable φB (B.expansion.term j).weighted)
    (heB : (B.expansion.term j).weighted.map φB =
      μ.withDensity (fun x ↦ ENNReal.ofReal (tB x * uB x)))
    (hvB : AEStronglyMeasurable vB ((B.expansion.term j).weighted.map φB))
    (hiB : Integrable (vB ∘ φB) (B.expansion.term j).weighted)
    (hnB : B.termNumerator j = ∫ y, vB (φB y) ∂(B.expansion.term j).weighted) :
    A.PairPresentation B i j :=
  PairPresentation.ofWeightedPushforward (μ := μ)
    { φ := φA
      test := tA
      rest := uA
      word := vA
      test_nonneg := htA
      rest_nonneg := huA
      aemeasurable_density := hmA
      aemeasurable_map := hφA
      map_eq := heA
      aestronglyMeasurable_word := hvA
      integrable_word_comp := hiA
      numerator_eq := hnA }
    { φ := φB
      test := tB
      rest := uB
      word := vB
      test_nonneg := htB
      rest_nonneg := huB
      aemeasurable_density := hmB
      aemeasurable_map := hφB
      map_eq := heB
      aestronglyMeasurable_word := hvB
      integrable_word_comp := hiB
      numerator_eq := hnB }

end StoppingTerms

end CoreLean.WilsonLoop
