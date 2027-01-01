module

public import CoreLean.WilsonLoop.Proof.MatchedLabelComparison
public import CoreLean.WilsonLoop.Proof.PairPresentation

/-!
# Pair estimates from real exponents on the common support

## Main results

* `PairPresentation.aestronglyMeasurable_excess` gives a.e. strong measurability of the excess
  from that of the tests and rests.
* `PairPresentation.integrable_excess_of_aestronglyMeasurable` proves integrability of the
  excess in [WL] `eq:three-piece` by comparison with the sum of the two mass densities.
* `PairPresentation.lf_comparison_of_exponents` derives [WL] `eq:lf-comparison` from a
  comparison of exponents on the common support.
* `PairPresentation.estimate_of_exponents` combines this comparison with the word and shell
  bounds to give the estimates of one pair.

## Application to the two runs

For both the labelled trivial pair and the young pairs of histories, the intended presentation
uses the physical variables of Supplement `def:matched-terms`(ii). For `eq:stopped-density` each
exponent is relative to the constant of its own run's trivial term. All soft and sharp tests
stay outside the exponential. The presentation and the estimates on its data are inputs here.

## Implementation notes

Only the common support needs exponential representations. Elsewhere the minimum of the tests
vanishes, and the two excesses use each run's own rest. Integrability of the tested masses
alone does not supply measurability of the excess.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.StoppingTerms

open MeasureTheory
open scoped ENNReal NNReal

variable {W W' : ℂ} {L k k' : ℕ} {A : StoppingTerms W L k} {B : StoppingTerms W' L k'}
  {i : A.expansion.Index} {j : B.expansion.Index}

namespace PairPresentation

variable (p : A.PairPresentation B i j)

/-- The sum of the two excesses in [WL] `eq:three-piece` is a.e. strongly measurable
when each test and each rest is a.e. strongly measurable. -/
theorem aestronglyMeasurable_excess
    (hA : AEStronglyMeasurable p.testA p.μ) (hB : AEStronglyMeasurable p.testB p.μ)
    (hrA : AEStronglyMeasurable p.restA p.μ) (hrB : AEStronglyMeasurable p.restB p.μ) :
    AEStronglyMeasurable p.excess p.μ :=
  (((hA.sub hB).sup aestronglyMeasurable_const).mul hrA).add
    (((hB.sub hA).sup aestronglyMeasurable_const).mul hrB)

/-- The sum of the two excesses in [WL] `eq:three-piece` is integrable if it is a.e. strongly
measurable. Each positive part is bounded by the test of the run supplying its rest. -/
theorem integrable_excess_of_aestronglyMeasurable
    (hm : AEStronglyMeasurable p.excess p.μ) : Integrable p.excess p.μ := by
  refine (p.integrable_massA.add p.integrable_massB).mono' hm ?_
  filter_upwards [p.testA_nonneg, p.testB_nonneg, p.restA_nonneg, p.restB_nonneg]
    with x hA hB hrA hrB
  have hpart {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (a - b)⁺ ≤ a :=
    sup_le (sub_le_self a hb) ha
  have hnonneg : 0 ≤ p.excess x :=
    add_nonneg (mul_nonneg (posPart_nonneg _) hrA) (mul_nonneg (posPart_nonneg _) hrB)
  rw [Real.norm_of_nonneg hnonneg]
  exact add_le_add (mul_le_mul_of_nonneg_right (hpart hA hB) hrA)
    (mul_le_mul_of_nonneg_right (hpart hB hA) hrB)

/-- The a.e. density comparison of [WL] `eq:lf-comparison` in the proof of
`thm:lf-comparison`. The exponential representations and the bound `D` on the difference
of exponents are assumed here where both tests are positive (expected from Supplement
`prop:two-run-stopping`, `eq:stopped-density`). -/
theorem lf_comparison_of_exponents {D : ℝ} (hD : 0 ≤ D) (f g : p.Ω → ℝ)
    (he : ∀ᵐ x ∂p.μ, 0 < p.testA x → 0 < p.testB x →
      p.restA x = Real.exp (f x) ∧ p.restB x = Real.exp (g x) ∧ |g x - f x| ≤ D) :
    ∀ᵐ x ∂p.μ, min (p.testA x) (p.testB x) * |p.restB x - p.restA x| ≤
      D * (p.testA x * p.restA x + p.testB x * p.restB x) := by
  filter_upwards [p.testA_nonneg, p.testB_nonneg, p.restA_nonneg, p.restB_nonneg, he]
    with x hA hB hrA hrB hx
  rcases (le_min hA hB).eq_or_lt with hzero | hpos
  · rw [← hzero, zero_mul]
    exact mul_nonneg hD (add_nonneg (mul_nonneg hA hrA) (mul_nonneg hB hrB))
  obtain ⟨hA', hB'⟩ := lt_min_iff.mp hpos
  obtain ⟨hrestA, hrestB, hdiff⟩ := hx hA' hB'
  rw [hrestA, hrestB]
  exact min_mul_abs_exp_sub_exp_le hA hB hD fun _ _ ↦ hdiff

/-- [WL] `eq:lf-comparison` and the estimates of one pair. The exponential representations
and the bound `D` are assumed here on the intersection of the positive tests (expected from
Supplement `prop:two-run-stopping`, `eq:stopped-density`). The bounds `β` on each word on its
own support and `d` on their difference on the common support are assumed here (expected from
[WL] `lem:term-bound` and Supplement `prop:dressed-loops-two-runs`). We also assume a.e. strong
measurability of the excess and its integral bound `σ` (expected from [WL] `thm:lf-comparison`
or `prop:stopping-shells` for the trivial pair). -/
theorem estimate_of_exponents {D β d σ : ℝ} (hD : 0 ≤ D) (hb : 0 ≤ β) (hd : 0 ≤ d)
    (f g : p.Ω → ℝ)
    (he : ∀ᵐ x ∂p.μ, 0 < p.testA x → 0 < p.testB x →
      p.restA x = Real.exp (f x) ∧ p.restB x = Real.exp (g x) ∧ |g x - f x| ≤ D)
    (ha : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → ‖p.wordA x‖ ≤ β)
    (hb' : ∀ᵐ x ∂p.μ, p.testB x * p.restB x ≠ 0 → ‖p.wordB x‖ ≤ β)
    (hw : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 →
      p.testB x * p.restB x ≠ 0 → ‖p.wordB x - p.wordA x‖ ≤ d)
    (hm : AEStronglyMeasurable p.excess p.μ) (hs : ∫ x, p.excess x ∂p.μ ≤ σ) :
    p.Estimate D β d σ where
  lf_comparison := p.lf_comparison_of_exponents hD f g he
  β_nonneg := hb
  norm_wordA_le := ha
  norm_wordB_le := hb'
  d_nonneg := hd
  norm_wordB_sub_wordA_le := hw
  integrable_excess := p.integrable_excess_of_aestronglyMeasurable hm
  integral_excess_le := hs

end PairPresentation

end CoreLean.WilsonLoop.StoppingTerms
