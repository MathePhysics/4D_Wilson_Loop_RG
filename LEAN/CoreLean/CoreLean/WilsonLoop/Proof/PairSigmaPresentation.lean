module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sigma
public import CoreLean.WilsonLoop.Proof.PairPhysicalMeasure
public import CoreLean.WilsonLoop.Proof.StoppedPairEstimate
import CoreLean.WilsonLoop.Proof.PairExponents

/-!
# Matched terms on a disjoint union of physical variables

A history key records the label, births and volumes of [WL] `eq:history-quantities` and
`eq:young-old`. Several terms may have the same key. Each matched pair of terms uses one
space of physical variables, which may depend on the pair.

## Main definitions and results

* `IntegralPresentation.sigma` presents a finite sum of masses and numerators.
* `StoppingTerms.PairPresentation.ofSigma` uses a common index for the members of two keys.
* `IntegralPresentation.HasLocalBounds` states the bounds for a pair of members.
* `StoppingTerms.PairPresentation.hasLocalBounds_ofSigma_iff` characterizes the bounds on
  the disjoint union by the bounds on each member.
* `StoppingTerms.PairPresentation.integral_excess_ofSigma` sums the integrals of the two
  excesses in [WL] `eq:three-piece` using only the measurability field of the local bounds.

## Implementation notes

The index stays in the integration variable. Each point therefore retains one member's
test, rest and word. Wherever the rest is an exponential, it keeps that member's
exponent. Only the index type needs to be finite, and it may be empty.

## References

The matching and common physical variables are assumed here (expected from Supplement
`def:matched-terms` (i)–(ii) and `lem:matched-terms`). The comparison in [WL]
`sec:cauchy-proof` treats unmatched terms separately by `cor:unmatched-old`.
-/

@[expose] public section

open MeasureTheory

namespace CoreLean.WilsonLoop

namespace IntegralPresentation

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)} {m : ι → ℝ} {z : ι → ℂ}

/-- Present the sum of the masses and the sum of the numerators of finitely many terms
on the disjoint union of their spaces, as needed for a history key in [WL]
`sec:cauchy-proof`. Each member's two integral formulas are assumed here
(expected from [WL] `eq:term-integral` and `eq:term-expectation`). -/
@[simps]
noncomputable def sigma (p : ∀ j, IntegralPresentation (μ j) (m j) (z j)) :
    IntegralPresentation (Measure.sigma μ) (∑ j, m j) (∑ j, z j) where
  test x := (p x.1).test x.2
  rest x := (p x.1).rest x.2
  word x := (p x.1).word x.2
  test_nonneg := (Measure.ae_sigma_iff μ).2 fun j ↦ (p j).test_nonneg
  rest_nonneg := (Measure.ae_sigma_iff μ).2 fun j ↦ (p j).rest_nonneg
  integrable_density :=
    Measure.integrable_sigma_of_finite μ fun j ↦ (p j).integrable_density
  integrable_density_smul_word :=
    Measure.integrable_sigma_of_finite μ fun j ↦ (p j).integrable_density_smul_word
  mass_eq :=
    Measure.sum_eq_integral_sigma μ (fun j ↦ (p j).integrable_density) fun j ↦ (p j).mass_eq
  numerator_eq :=
    Measure.sum_eq_integral_sigma μ (fun j ↦ (p j).integrable_density_smul_word)
      fun j ↦ (p j).numerator_eq

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {mA mB : ℝ} {zA zB : ℂ}
  (a : IntegralPresentation ν mA zA) (b : IntegralPresentation ν mB zB)

/-- The sum of the two one-sided excesses in [WL] `eq:three-piece` on a common space. -/
def excess (x : Ω) : ℝ :=
  (a.test x - b.test x)⁺ * a.rest x + (b.test x - a.test x)⁺ * b.rest x

/-- The local hypotheses of [WL] `sec:cauchy-proof` for two integrals, before grouping the
members of a history key. Only the excess needs to be a.e. strongly measurable. -/
structure HasLocalBounds (f g : Ω → ℝ) (cost : ℝ → Prop) (w : ℂ) (β d : ℝ) : Prop where
  /-- Exponential rests and cost on the overlap, assumed here
  (expected from Supplement `prop:two-run-stopping`). -/
  exponents : ∀ᵐ x ∂ν, 0 < a.test x → 0 < b.test x →
    a.rest x = Real.exp (f x) ∧ b.rest x = Real.exp (g x) ∧ cost (g x - f x)
  /-- A's word bound on its support, assumed here (expected from [WL] `lem:term-bound`). -/
  wordA_le : ∀ᵐ x ∂ν, a.test x * a.rest x ≠ 0 → ‖a.word x‖ ≤ β
  /-- B's word bound on its support, assumed here (expected from [WL] `lem:term-bound`). -/
  wordB_le : ∀ᵐ x ∂ν, b.test x * b.rest x ≠ 0 → ‖b.word x‖ ≤ β
  /-- The comparison with a common loop exponent, assumed here (expected from
  Supplement `prop:dressed-loops-two-runs` and [WL] `eq:constant-swap`). -/
  diff_le : ∀ᵐ x ∂ν, a.test x * a.rest x ≠ 0 → b.test x * b.rest x ≠ 0 →
    ‖Complex.exp (-w) * b.word x - a.word x‖ ≤ d
  /-- A.e. strong measurability of the excess in [WL] `eq:three-piece` is assumed here. -/
  measurable : AEStronglyMeasurable (a.excess b) ν

end IntegralPresentation

namespace StoppingTerms.PairPresentation

variable {W W' : ℂ} {L n n' : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L n'}
  {i : A.expansion.Index} {i' : B.expansion.Index}
  {ι : Type} [Fintype ι] {X : ι → Type} [∀ j, MeasurableSpace (X j)]
  {μ : ∀ j, Measure (X j)} {mA mB : ι → ℝ} {zA zB : ι → ℂ}
  (pA : ∀ j, IntegralPresentation (μ j) (mA j) (zA j))
  (pB : ∀ j, IntegralPresentation (μ j) (mB j) (zB j))
  (hmA : A.mass i = ∑ j, mA j) (hzA : A.termNumerator i = ∑ j, zA j)
  (hmB : B.mass i' = ∑ j, mB j) (hzB : B.termNumerator i' = ∑ j, zB j)

/-- Presenting the two terms on one space preserves exactly the local hypotheses of
[WL] `sec:cauchy-proof`. -/
theorem hasLocalBounds_ofTermPresentations_iff {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (a : A.TermPresentation i ν) (b : B.TermPresentation i' ν)
    (f g : Ω → ℝ) (cost : ℝ → Prop) (w : ℂ) (β d : ℝ) :
    (ofTermPresentations a b).HasLocalBounds f g cost w β d ↔
      a.HasLocalBounds b f g cost w β d := by
  constructor <;> intro h <;>
    exact ⟨h.exponents, h.wordA_le, h.wordB_le, h.diff_le, h.measurable⟩

/-- Present two grouped terms on the disjoint union of the shared spaces of their matched
members (Supplement `lem:matched-terms`). The four identities identifying the masses and
numerators with the member sums are assumed here for [WL] `sec:cauchy-proof`. For history
keys they follow by regrouping (`TermExpansion.mass_regroup` and
`TubeSetting.hasSum_numerator_group`) and the two joint laws. In each run the index must
enumerate the full key. -/
@[simps! μ testA testB restA restB wordA wordB]
noncomputable def ofSigma : A.PairPresentation B i i' :=
  ofTermPresentations ((IntegralPresentation.sigma pA).congr hmA hzA)
    ((IntegralPresentation.sigma pB).congr hmB hzB)

/-- The excess in [WL] `eq:three-piece` on member `j`. -/
@[deprecated IntegralPresentation.excess +typeChanged (since := "2027-01-02")]
def memberExcess (j : ι) (y : X j) : ℝ :=
  (pA j).excess (pB j) y

@[simp]
theorem ofSigma_excess (x : Σ j, X j) :
    (ofSigma pA pB hmA hzA hmB hzB).excess x = (pA x.1).excess (pB x.1) x.2 :=
  rfl

/-- The local bounds on a grouped pair in [WL] `sec:cauchy-proof` hold exactly when
they hold on every matched pair of members, with common costs and word bounds. -/
theorem hasLocalBounds_ofSigma_iff (f g : ∀ j, X j → ℝ) {cost : ℝ → Prop} {w : ℂ} {β d : ℝ} :
    (ofSigma pA pB hmA hzA hmB hzB).HasLocalBounds (fun x : Σ j, X j ↦ f x.1 x.2)
      (fun x : Σ j, X j ↦ g x.1 x.2) cost w β d ↔
      ∀ j, (pA j).HasLocalBounds (pB j) (f j) (g j) cost w β d := by
  unfold ofSigma
  rw [hasLocalBounds_ofTermPresentations_iff]
  constructor
  · intro h j
    exact {
      exponents := (Measure.ae_sigma_iff μ).1 h.exponents j
      wordA_le := (Measure.ae_sigma_iff μ).1 h.wordA_le j
      wordB_le := (Measure.ae_sigma_iff μ).1 h.wordB_le j
      diff_le := (Measure.ae_sigma_iff μ).1 h.diff_le j
      measurable := (Measure.aestronglyMeasurable_sigma_iff μ).1 h.measurable j }
  · intro h
    exact {
      exponents := (Measure.ae_sigma_iff μ).2 fun j ↦ (h j).exponents
      wordA_le := (Measure.ae_sigma_iff μ).2 fun j ↦ (h j).wordA_le
      wordB_le := (Measure.ae_sigma_iff μ).2 fun j ↦ (h j).wordB_le
      diff_le := (Measure.ae_sigma_iff μ).2 fun j ↦ (h j).diff_le
      measurable := (Measure.aestronglyMeasurable_sigma_iff μ).2 fun j ↦ (h j).measurable }

/-- Transfer the local hypotheses of [WL] `sec:cauchy-proof` from each matched pair.
The exponential rests and cost on the overlap are assumed here (expected from Supplement
`prop:two-run-stopping`), as are the individual word bounds ([WL] `lem:term-bound`),
the word comparison (Supplement `prop:dressed-loops-two-runs`, [WL] `eq:constant-swap`)
and a.e. strong measurability of the excess ([WL] `eq:three-piece`). -/
theorem hasLocalBounds_ofSigma (f g : ∀ j, X j → ℝ) {cost : ℝ → Prop} {w : ℂ} {β d : ℝ}
    (hexp : ∀ j, ∀ᵐ y ∂μ j, 0 < (pA j).test y → 0 < (pB j).test y →
      (pA j).rest y = Real.exp (f j y) ∧ (pB j).rest y = Real.exp (g j y) ∧
        cost (g j y - f j y))
    (hwA : ∀ j, ∀ᵐ y ∂μ j, (pA j).test y * (pA j).rest y ≠ 0 → ‖(pA j).word y‖ ≤ β)
    (hwB : ∀ j, ∀ᵐ y ∂μ j, (pB j).test y * (pB j).rest y ≠ 0 → ‖(pB j).word y‖ ≤ β)
    (hd : ∀ j, ∀ᵐ y ∂μ j, (pA j).test y * (pA j).rest y ≠ 0 →
      (pB j).test y * (pB j).rest y ≠ 0 →
        ‖Complex.exp (-w) * (pB j).word y - (pA j).word y‖ ≤ d)
    (hm : ∀ j, AEStronglyMeasurable ((pA j).excess (pB j)) (μ j)) :
    (ofSigma pA pB hmA hzA hmB hzB).HasLocalBounds (fun x : Σ j, X j ↦ f x.1 x.2)
      (fun x : Σ j, X j ↦ g x.1 x.2) cost w β d :=
  (hasLocalBounds_ofSigma_iff pA pB hmA hzA hmB hzB f g).2 fun j ↦
    ⟨hexp j, hwA j, hwB j, hd j, hm j⟩

/-- The integral of the excess in [WL] `eq:three-piece` is the sum of its integrals on
the members. A.e. strong measurability on each member suffices since the two mass densities
together dominate the excess. -/
theorem integral_excess_ofSigma
    (hm : ∀ j, AEStronglyMeasurable ((pA j).excess (pB j)) (μ j)) :
    ∫ x, (ofSigma pA pB hmA hzA hmB hzB).excess x
        ∂(ofSigma pA pB hmA hzA hmB hzB).μ =
      ∑ j, ∫ y, (pA j).excess (pB j) y ∂μ j := by
  apply Measure.integral_sigma_fintype μ
  apply integrable_excess_of_aestronglyMeasurable
  exact (Measure.aestronglyMeasurable_sigma_iff μ).2 hm

@[deprecated (since := "2027-01-02")]
alias integral_excess_ofSigma_of_aestronglyMeasurable := integral_excess_ofSigma

/-- Sum the integrals of the member excesses in [WL] `eq:three-piece` when integrability
is given on each member. -/
theorem integral_excess_ofSigma_of_integrable
    (hi : ∀ j, Integrable ((pA j).excess (pB j)) (μ j)) :
    ∫ x, (ofSigma pA pB hmA hzA hmB hzB).excess x
        ∂(ofSigma pA pB hmA hzA hmB hzB).μ =
      ∑ j, ∫ y, (pA j).excess (pB j) y ∂μ j :=
  integral_excess_ofSigma pA pB hmA hzA hmB hzB fun j ↦
    (hi j).aestronglyMeasurable

end StoppingTerms.PairPresentation

end CoreLean.WilsonLoop
