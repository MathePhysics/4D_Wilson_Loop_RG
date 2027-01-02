module

public import CoreLean.WilsonLoop.Proof.ComponentHistory
public import CoreLean.WilsonLoop.Proof.MatchedHistoryWeight
public import CoreLean.WilsonLoop.Proof.MatchedLabelComparison
public import CoreLean.WilsonLoop.Proof.TwoRunTerms

/-!
# Matched terms of two runs in common variables — the comparison of [WL] `sec:cauchy-proof`

The proof of [WL] `thm:cauchy` (`sec:cauchy-proof`) compares the young pairs of the two runs one by
one.  In [WL] the two terms of a matched pair are integrals over the same physical variables
(Supplement `S-lem:matched-terms`), each the product `Π_X ϱ_X` of its tests and of the rest of its
integrand, relative to the constant of the trivial term of its run, against the common product `λ`
of Haar and Lebesgue measures (`thm:lf-comparison`).  On each pair [WL] splits the difference by
`eq:three-piece`, bounds the common part by `eq:lf-comparison` times the bound of the word
(`lem:term-bound`) and the change of the word by Supplement `S-prop:dressed-loops-two-runs`, and
the two excesses by `thm:lf-comparison` and `prop:stopping-shells`; then it sums over the young
pairs, where the history factors `(1 + P) e^{C_w P}` are carried by `prop:large-field-weight` with
the weight `e^{(C_w + 1) P(X)}` ("since `1 + P ≤ e^P`").

This file states the presentation of a pair in common variables with the four estimates of a pair,
and proves the bound of each pair and the sums over the young pairs, which give the bounds of the
pairs of the two runs (`StoppingTerms.TrivialPairBound`, `StoppingTerms.Matching.YoungPairBound`).
A presentation is any measure space with functions which give the masses and numerators of the two
terms: Lean does not tie it to the physical variables, and a point mass presents every pair, so a
presentation alone asserts nothing; the content is in the estimates.  Supplement
`S-lem:matched-terms` is where the physical presentation, the witness of the estimates, comes
from.

## Main definitions

* `StoppingTerms.PairPresentation A B ℓ ℓ'`: a term `ℓ` of run A and a term `ℓ'` of run B as
  integrals over common variables: tests `Π_A`, `Π_B`, rests `ϱ_A`, `ϱ_B` and words `Ŵ_A`, `Ŵ_B`
  (any measure space will do; the physical one is that of Supplement `S-lem:matched-terms`).
* `StoppingTerms.PairPresentation.Estimate D β d σ`: the estimates of [WL] on a pair: the
  comparison `eq:lf-comparison` with the factor `D`, the words bounded by `β` (`lem:term-bound`),
  their difference by `d` on the common support (Supplement `S-prop:dressed-loops-two-runs`), and
  the excesses of `eq:three-piece` integrating to at most `σ` (`thm:lf-comparison`,
  `prop:stopping-shells`).
* `StoppingTerms.TrivialPairEstimate`, `StoppingTerms.Matching.YoungPairEstimate`: the estimates
  of the all-small-field pair and of the other young pairs, at a rate `θ` relative to the history
  factors `e^{b P}` (`StoppingTerms.historyWeight`, `Proof/HistoryWeight.lean`).

## Main statements

* `StoppingTerms.PairPresentation.Estimate.abs_mass_sub_add_norm_termNumerator_sub_le`: the bound
  `(1 + β) (D (Z_ℓ + Z_ℓ') + σ) + d Z_ℓ'` of one pair (`matched_label_comparison`).
* `StoppingTerms.TrivialPairEstimate.trivialPairBound`,
  `StoppingTerms.Matching.YoungPairEstimate.youngPairBound`: the bounds of the pairs of the two
  runs from their estimates.

## Implementation notes

* **One history factor for a pair.**  [WL] uses one `P = ∑_X P(X)` for a matched pair: the labels
  of matched terms agree at the shared scales (Supplement `S-lem:matched-terms`), so that matched
  terms have the same history factor (`StoppingTerms.Matching.historyWeight_apply`,
  `Proof/MatchedHistoryWeight.lean`, for the cube system of run B a shift of that of run A).  The
  estimates of a young pair are stated with the history factor of the term of run A.
* **The presentation is existential.**  `StoppingTerms.PairPresentation` asks only that the
  integrals give the masses and numerators of the two terms; it does not say that `Ω` is the space
  of the physical variables, and `Ω = Unit` with a point mass presents every pair.  The estimates
  (`PairPresentation.Estimate`) and the rates of `TrivialPairEstimate`, `Matching.YoungPairEstimate`
  carry the content; the statements which ask for a presentation with estimates are therefore no
  stronger than [WL], whose physical presentation (Supplement `S-lem:matched-terms`) is the
  witness.
* **One run at a time.**  `TrivialTermPresentation` (`Proof/StoppingShells.lean`) presents the
  term `ℓ₀` of one run in the same way (a measure, a test, a rest and a word giving the mass and the
  numerator), with the bounds of `prop:stopping-shells`.  `StoppingTerms.TermPresentation`
  (`Proof/PairPhysicalMeasure.lean`) presents any term of one run by these two integrals, and
  `PairPresentation.ofTermPresentations` pairs two of them on one measure space.
  `TrivialTermPresentation` is not expressed through it here.
* The tests are only asked to be nonnegative (in [WL] they take values in `[0, 1]`), and the rest
  of the integrand to be nonnegative: `eq:three-piece` needs no more.
* **The rate `θ`.**  The estimates ask `(1 + β) D` and `d` to be at most `θ` times the history
  factors, and `(1 + β) σ`, summed, at most `θ (Z_A + Z_B)`.  In [WL], `β = 𝔟(𝒞) e^{C_w P}`,
  `D = C (N_q⁴ + P) (e^{-cH} + H^{2 - a_*} + (1 + H) w)`,
  `d = C (1 + P) e^{C_w P} (x^W_K + λ_K)`, and `(1 + P) e^{C_w P} ≤ e^{(C_w + 1) P}`.

## References

* [WL] `eq:three-piece`, `lem:soft-shells`, `thm:lf-comparison`, `eq:lf-comparison`,
  `prop:stopping-shells`, `lem:term-bound`, `prop:large-field-weight`, `sec:cauchy-proof`.
* Supplement `S-lem:matched-terms`, `S-prop:two-run-stopping`, `S-prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CoreLean

namespace WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L K' K'' : ℕ}

/-! ### A pair of terms in common variables -/

variable (A : StoppingTerms W L K') (B : StoppingTerms W' L K'')

/-- **A term of run A and a term of run B in common variables** ([WL] `sec:shells`,
`thm:lf-comparison`): a measure space `(Ω, λ)`, nonnegative functions `Π_A`, `Π_B` (the tests) and
`ϱ_A`, `ϱ_B` (the rests of the integrands) and words `Ŵ_A`, `Ŵ_B`, such that the masses are
`Z_ℓ = ∫ Π_A ϱ_A dλ`, `Z_ℓ' = ∫ Π_B ϱ_B dλ` and the numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ = ∫ Π_A ϱ_A Ŵ_A dλ` and
`∫ Π_B ϱ_B Ŵ_B dλ`.

Lean does not tie `Ω` to the physical variables: any presentation will do, and a point mass
presents every pair (`Ω = Unit`, tests `1`, rests the masses), so a presentation carries no content
by itself; the content is in `PairPresentation.Estimate`.  The presentation of [WL], the witness of
the estimates, is that of Supplement `S-lem:matched-terms`: `λ` the product of Haar and Lebesgue
measures on the common physical variables, `Π_A`, `Π_B` the products of the tests and indicators
of the two terms, with values in `[0, 1]`, `ϱ_A`, `ϱ_B` the rests of their integrands, each
relative to the constant of the trivial term of its run, and `Ŵ_A`, `Ŵ_B` their conditional words.
The structure asks only what `eq:three-piece` uses (module docstring). -/
structure PairPresentation (ℓ : A.expansion.Index) (ℓ' : B.expansion.Index) where
  /-- The common physical variables. -/
  Ω : Type
  [measurableSpace : MeasurableSpace Ω]
  /-- The common measure `λ`, a product of Haar and Lebesgue measures in [WL]. -/
  μ : Measure Ω
  /-- The product `Π_A` of the tests of the term of run A. -/
  testA : Ω → ℝ
  /-- The product `Π_B` of the tests of the term of run B. -/
  testB : Ω → ℝ
  /-- The rest `ϱ_A` of the integrand of run A, relative to the constant of its trivial term. -/
  restA : Ω → ℝ
  /-- The rest `ϱ_B` of the integrand of run B, relative to the constant of its trivial term. -/
  restB : Ω → ℝ
  /-- The word `Ŵ_A` of the term of run A. -/
  wordA : Ω → ℂ
  /-- The word `Ŵ_B` of the term of run B. -/
  wordB : Ω → ℂ
  testA_nonneg : ∀ᵐ x ∂μ, 0 ≤ testA x
  testB_nonneg : ∀ᵐ x ∂μ, 0 ≤ testB x
  restA_nonneg : ∀ᵐ x ∂μ, 0 ≤ restA x
  restB_nonneg : ∀ᵐ x ∂μ, 0 ≤ restB x
  integrable_massA : Integrable (fun x ↦ testA x * restA x) μ
  integrable_massB : Integrable (fun x ↦ testB x * restB x) μ
  integrable_numeratorA : Integrable (fun x ↦ (testA x * restA x) • wordA x) μ
  integrable_numeratorB : Integrable (fun x ↦ (testB x * restB x) • wordB x) μ
  /-- `Z_ℓ = ∫ Π_A ϱ_A dλ`. -/
  mass_left : A.mass ℓ = ∫ x, testA x * restA x ∂μ
  /-- `Z_ℓ' = ∫ Π_B ϱ_B dλ`. -/
  mass_right : B.mass ℓ' = ∫ x, testB x * restB x ∂μ
  /-- `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ = ∫ Π_A ϱ_A Ŵ_A dλ`. -/
  termNumerator_left : A.termNumerator ℓ = ∫ x, (testA x * restA x) • wordA x ∂μ
  /-- `Z_ℓ' ⟨Ŵ_ℓ'⟩_ℓ' = ∫ Π_B ϱ_B Ŵ_B dλ`. -/
  termNumerator_right : B.termNumerator ℓ' = ∫ x, (testB x * restB x) • wordB x ∂μ

namespace PairPresentation

attribute [instance] measurableSpace

variable {A B} {ℓ : A.expansion.Index} {ℓ' : B.expansion.Index}
  (p : A.PairPresentation B ℓ ℓ')

/-- **The two excesses of [WL] `eq:three-piece`**: `(Π_A - Π_B)₊ ϱ_A + (Π_B - Π_A)₊ ϱ_B`, each on
the support of the term of its own run. -/
def excess (x : p.Ω) : ℝ :=
  (p.testA x - p.testB x)⁺ * p.restA x + (p.testB x - p.testA x)⁺ * p.restB x

/-- **The estimates of [WL] on a pair**, with the factor `D` of the comparison, the bound `β` of
the words, the bound `d` of their difference and the bound `σ` of the excesses:

* `eq:lf-comparison` (`thm:lf-comparison`, from Supplement `S-prop:two-run-stopping`):
  `Π₀ |ϱ_B - ϱ_A| ≤ D (Π_A ϱ_A + Π_B ϱ_B)` with `Π₀ = min(Π_A, Π_B)`;
* `lem:term-bound`: `|Ŵ_X| ≤ β` on the support of the term of each run;
* Supplement `S-prop:dressed-loops-two-runs`: `|Ŵ_B - Ŵ_A| ≤ d` on the common support;
* the excesses of `eq:three-piece` integrate to at most `σ` (`thm:lf-comparison` for the
  nontrivial labels, `prop:stopping-shells` with `lem:soft-shells` for `ℓ₀`). -/
structure Estimate (D β d σ : ℝ) : Prop where
  /-- [WL] `eq:lf-comparison`. -/
  lf_comparison : ∀ᵐ x ∂p.μ, min (p.testA x) (p.testB x) * |p.restB x - p.restA x| ≤
    D * (p.testA x * p.restA x + p.testB x * p.restB x)
  /-- The bound `β` of the words is nonnegative. -/
  β_nonneg : 0 ≤ β
  /-- [WL] `lem:term-bound` on the term of run A. -/
  norm_wordA_le : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → ‖p.wordA x‖ ≤ β
  /-- [WL] `lem:term-bound` on the term of run B. -/
  norm_wordB_le : ∀ᵐ x ∂p.μ, p.testB x * p.restB x ≠ 0 → ‖p.wordB x‖ ≤ β
  /-- The bound `d` of the difference of the words is nonnegative. -/
  d_nonneg : 0 ≤ d
  /-- Supplement `S-prop:dressed-loops-two-runs`, on the common support. -/
  norm_wordB_sub_wordA_le : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 →
    p.testB x * p.restB x ≠ 0 → ‖p.wordB x - p.wordA x‖ ≤ d
  /-- The excesses are integrable. -/
  integrable_excess : Integrable p.excess p.μ
  /-- [WL] `thm:lf-comparison`, `prop:stopping-shells`: the excesses integrate to at most `σ`. -/
  integral_excess_le : ∫ x, p.excess x ∂p.μ ≤ σ

variable {p} {D β d σ : ℝ}

section

variable {V V' : ℂ} {L' m n : ℕ} {U : StoppingTerms V L' m} {U' : StoppingTerms V' L' n}
  {i : U.expansion.Index} {i' : U'.expansion.Index}

/-- Reuse the common variables of Supplement `lem:matched-terms` for any two terms
with the same masses and numerators in [WL] `sec:cauchy-proof`. -/
def congr (p : A.PairPresentation B ℓ ℓ')
    (hmA : A.mass ℓ = U.mass i) (hmB : B.mass ℓ' = U'.mass i')
    (hnA : A.termNumerator ℓ = U.termNumerator i) (hnB : B.termNumerator ℓ' = U'.termNumerator i') :
    U.PairPresentation U' i i' :=
  { p with
    mass_left := hmA.symm.trans p.mass_left
    mass_right := hmB.symm.trans p.mass_right
    termNumerator_left := hnA.symm.trans p.termNumerator_left
    termNumerator_right := hnB.symm.trans p.termNumerator_right }

/-- The estimates of [WL] `sec:cauchy-proof` use only the common measure and integrands,
so they hold with the same bounds after changing the terms by `PairPresentation.congr`. -/
theorem Estimate.congr (h : p.Estimate D β d σ)
    (hmA : A.mass ℓ = U.mass i) (hmB : B.mass ℓ' = U'.mass i')
    (hnA : A.termNumerator ℓ = U.termNumerator i) (hnB : B.termNumerator ℓ' = U'.termNumerator i') :
    (p.congr hmA hmB hnA hnB).Estimate D β d σ :=
  { h with }

end

/-- The estimates of [WL] `sec:cauchy-proof` on a pair hold with any larger bounds. -/
theorem Estimate.mono {D' β' d' σ' : ℝ} (h : p.Estimate D β d σ) (hD : D ≤ D') (hβ : β ≤ β')
    (hd : d ≤ d') (hσ : σ ≤ σ') : p.Estimate D' β' d' σ' where
  lf_comparison := by
    filter_upwards [h.lf_comparison, p.testA_nonneg, p.testB_nonneg, p.restA_nonneg,
      p.restB_nonneg] with x hx hA hB hA' hB'
    exact hx.trans (mul_le_mul_of_nonneg_right hD
      (add_nonneg (mul_nonneg hA hA') (mul_nonneg hB hB')))
  β_nonneg := h.β_nonneg.trans hβ
  norm_wordA_le := h.norm_wordA_le.mono fun _ hx h₀ ↦ (hx h₀).trans hβ
  norm_wordB_le := h.norm_wordB_le.mono fun _ hx h₀ ↦ (hx h₀).trans hβ
  d_nonneg := h.d_nonneg.trans hd
  norm_wordB_sub_wordA_le :=
    h.norm_wordB_sub_wordA_le.mono fun _ hx hA hB ↦ (hx hA hB).trans hd
  integrable_excess := h.integrable_excess
  integral_excess_le := h.integral_excess_le.trans hσ

/-- The bound `σ` of the excesses is nonnegative. -/
theorem Estimate.σ_nonneg (h : p.Estimate D β d σ) : 0 ≤ σ := by
  refine (integral_nonneg_of_ae ?_).trans h.integral_excess_le
  filter_upwards [p.restA_nonneg, p.restB_nonneg] with x hA hB
  exact add_nonneg (mul_nonneg (posPart_nonneg _) hA) (mul_nonneg (posPart_nonneg _) hB)

/-- **The bound of one pair** (the proof of [WL] `thm:cauchy`, `sec:cauchy-proof`: on each pair
`eq:three-piece`, then on the common support "change first the conditional word and then the
density"): `|Z_ℓ' - Z_ℓ| + |N_ℓ' - N_ℓ| ≤ (1 + β) (D (Z_ℓ + Z_ℓ') + σ) + d Z_ℓ'`
(`matched_label_comparison`). -/
theorem Estimate.abs_mass_sub_add_norm_termNumerator_sub_le (h : p.Estimate D β d σ) :
    |B.mass ℓ' - A.mass ℓ| + ‖B.termNumerator ℓ' - A.termNumerator ℓ‖ ≤
      (1 + β) * (D * (A.mass ℓ + B.mass ℓ') + σ) + d * B.mass ℓ' := by
  obtain ⟨hZ, hN⟩ := matched_label_comparison p.testA_nonneg p.testB_nonneg p.restA_nonneg
    p.restB_nonneg p.integrable_massA p.integrable_massB p.integrable_numeratorA
    p.integrable_numeratorB h.lf_comparison h.integrable_excess (.of_forall fun x ↦ le_rfl)
    h.β_nonneg h.norm_wordA_le h.norm_wordB_le h.d_nonneg
    h.norm_wordB_sub_wordA_le
  rw [← p.mass_left, ← p.mass_right] at hZ hN
  rw [← p.termNumerator_left, ← p.termNumerator_right] at hN
  have hσ : D * (A.mass ℓ + B.mass ℓ') + ∫ x, p.excess x ∂p.μ ≤ D * (A.mass ℓ + B.mass ℓ') + σ :=
    add_le_add_right h.integral_excess_le _
  have hβ := h.β_nonneg
  nlinarith

/-- **The bound of one pair at a rate `r`** (the proof of [WL] `thm:cauchy`, `sec:cauchy-proof`):
if `(1 + β) D ≤ r` and `d ≤ r`, then `|Z_ℓ' - Z_ℓ| + |N_ℓ' - N_ℓ| ≤ r Z_ℓ + 2 r Z_ℓ' + (1 + β) σ`.
For the young pairs `r = θ e^{b P}` (`Matching.YoungPairEstimate`), for `ℓ₀` `r = θ`
(`TrivialPairEstimate`). -/
theorem Estimate.abs_mass_sub_add_norm_termNumerator_sub_le_of_le {r : ℝ}
    (h : p.Estimate D β d σ) (hD : (1 + β) * D ≤ r) (hd : d ≤ r) :
    |B.mass ℓ' - A.mass ℓ| + ‖B.termNumerator ℓ' - A.termNumerator ℓ‖ ≤
      r * A.mass ℓ + 2 * r * B.mass ℓ' + (1 + β) * σ := by
  have h₁ := h.abs_mass_sub_add_norm_termNumerator_sub_le
  have hA := mul_le_mul_of_nonneg_right hD (A.mass_nonneg ℓ)
  have hB := mul_le_mul_of_nonneg_right hD (B.mass_nonneg ℓ')
  have hB' := mul_le_mul_of_nonneg_right hd (B.mass_nonneg ℓ')
  linarith

end PairPresentation

/-! ### The all-small-field pair -/

/-- **The estimates of the all-small-field pair at the rate `θ`** ([WL] `sec:cauchy-proof`, with
`thm:lf-comparison` at `P = 0`, Supplement `S-prop:dressed-loops-two-runs` ("the trivial label is
included") and `prop:stopping-shells`): a presentation of the two terms `ℓ₀` in common variables
with the estimates of a pair (`PairPresentation.Estimate`) such that `(1 + β) D ≤ θ`, `d ≤ θ` and
`(1 + β) σ ≤ θ (Z_A + Z_B)`. -/
def TrivialPairEstimate (θ : ℝ) : Prop :=
  ∃ (p : A.PairPresentation B A.trivialTerm B.trivialTerm) (D β d σ : ℝ),
    p.Estimate D β d σ ∧ (1 + β) * D ≤ θ ∧ d ≤ θ ∧ (1 + β) * σ ≤ θ * (A.totalMass + B.totalMass)

variable {A B}

/-- The rate of the estimates of the all-small-field pair is nonnegative. -/
theorem TrivialPairEstimate.nonneg {θ : ℝ} (h : A.TrivialPairEstimate B θ) : 0 ≤ θ := by
  obtain ⟨p, D, β, d, σ, hp, -, hd, -⟩ := h
  exact hp.d_nonneg.trans hd

/-- **The bound of the all-small-field pair from its estimates** ([WL] `sec:cauchy-proof`): the
bound of one pair at the rate `θ`
(`PairPresentation.Estimate.abs_mass_sub_add_norm_termNumerator_sub_le_of_le`) is at most
`3 θ (Z_A + Z_B)`. -/
theorem TrivialPairEstimate.trivialPairBound {θ : ℝ} (h : A.TrivialPairEstimate B θ) :
    A.TrivialPairBound B (3 * θ) := by
  have hθ := h.nonneg
  obtain ⟨p, D, β, d, σ, hp, hD, hd, hσ⟩ := h
  have h₁ := hp.abs_mass_sub_add_norm_termNumerator_sub_le_of_le hD hd
  have hA := mul_le_mul_of_nonneg_left (A.mass_le_totalMass A.trivialTerm) hθ
  have hB := mul_le_mul_of_nonneg_left (B.mass_le_totalMass B.trivialTerm) hθ
  have hA₀ := mul_nonneg hθ A.totalMass_nonneg
  unfold TrivialPairBound
  linarith

/-! ### The other young pairs -/

namespace Matching

variable {B : StoppingTerms W' L (K' + 1)} (M : A.Matching B)

/-- **The estimates of the nontrivial young pairs at the depth `m` and the rate `θ`, with the
history coefficient `b`** ([WL] `sec:cauchy-proof`, with `thm:lf-comparison` and Supplement
`S-prop:dressed-loops-two-runs`): numbers `D_ℓ`, `β_ℓ`, `d_ℓ`, `σ_ℓ` and, for every nontrivial young
pair `(ℓ, M ℓ)`, a presentation in common variables with the estimates of a pair
(`PairPresentation.Estimate`), such that `(1 + β_ℓ) D_ℓ` and `d_ℓ` are at most `θ` times the
history factor `e^{b P}` of the pair, and the excesses `(1 + β_ℓ) σ_ℓ`, summed, at most
`θ (Z_A + Z_B)` (the second statement of `thm:lf-comparison`).  The history factor is that of the
term `ℓ` of run A, which is that of the matched term `M ℓ` of run B
(`Matching.historyWeight_apply`). -/
def YoungPairEstimate (b : ℝ) (m : ℕ) (θ : ℝ) : Prop :=
  ∃ D β d σ : A.expansion.Index → ℝ,
    (∀ ℓ ∈ A.youngSet m, ∃ p : A.PairPresentation B ℓ (M ℓ), p.Estimate (D ℓ) (β ℓ) (d ℓ) (σ ℓ)) ∧
    (∀ ℓ ∈ A.youngSet m, (1 + β ℓ) * D ℓ ≤ θ * A.historyWeight b ℓ ∧
      d ℓ ≤ θ * A.historyWeight b ℓ) ∧
    Summable ((A.youngSet m).indicator fun ℓ ↦ (1 + β ℓ) * σ ℓ) ∧
    ∑' ℓ, (A.youngSet m).indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ ≤ θ * (A.totalMass + B.totalMass)

/-- The matched term of a nontrivial young pair is not `ℓ₀`. -/
theorem apply_ne_trivialTerm_of_mem_youngSet {m : ℕ} {ℓ : A.expansion.Index}
    (hℓ : ℓ ∈ A.youngSet m) : M ℓ ≠ B.trivialTerm := fun h ↦
  hℓ.2 (M.injective (h.trans M.map_trivialTerm.symm))

/-- **The estimates of the nontrivial young pairs of a history** at the depth `m` and the rate
`θ`, with the history coefficient `b` ([WL] `sec:cauchy-proof`, with `thm:lf-comparison` and
Supplement `S-prop:dressed-loops-two-runs`): `YoungPairEstimate` with the young terms
(`ComponentHistory.youngSet`, [WL] `eq:young-old`) and the history factors
(`ComponentHistory.historyWeight`) of the history `HA` of the components of run A. -/
def YoungPairEstimateWith (HA : A.ComponentHistory) (b : ℝ) (m : ℕ) (θ : ℝ) : Prop :=
  ∃ D β d σ : A.expansion.Index → ℝ,
    (∀ ℓ ∈ HA.youngSet m, ∃ p : A.PairPresentation B ℓ (M ℓ),
      p.Estimate (D ℓ) (β ℓ) (d ℓ) (σ ℓ)) ∧
    (∀ ℓ ∈ HA.youngSet m, (1 + β ℓ) * D ℓ ≤ θ * HA.historyWeight b ℓ ∧
      d ℓ ≤ θ * HA.historyWeight b ℓ) ∧
    Summable ((HA.youngSet m).indicator fun ℓ ↦ (1 + β ℓ) * σ ℓ) ∧
    ∑' ℓ, (HA.youngSet m).indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ ≤
      θ * (A.totalMass + B.totalMass)

variable {M}

/-- The estimates of the young pairs of the history read from the labels are
`YoungPairEstimate`. -/
@[simp]
theorem youngPairEstimateWith_labelHistory_iff {b θ : ℝ} {m : ℕ} :
    M.YoungPairEstimateWith A.labelHistory b m θ ↔ M.YoungPairEstimate b m θ := by
  rw [YoungPairEstimateWith, ComponentHistory.youngSet_labelHistory]
  rfl

/-- **The bound of a pair from its estimates, with the history factors** ([WL] `sec:cauchy-proof`,
`thm:lf-comparison`): for a pair `(ℓ, M ℓ)` presented with the estimates `(D, β, d, σ)` and
`(1 + β) D`, `d` at most `θ` times the history factor of `ℓ`,
`|Z_B - Z_A| + |N_B - N_A| ≤ θ Z_A e^{b P_A} + 2 θ Z_B e^{b P_B} + (1 + β) σ`, for a matching which
keeps the histories (the two terms of the pair have the same history factor). -/
theorem PreservesHistory.abs_mass_sub_add_norm_termNumerator_sub_le {HA : A.ComponentHistory}
    {HB : B.ComponentHistory} (hM : M.PreservesHistory HA HB)
    (hC : A.cubeSystem.IsShift B.cubeSystem) {ℓ : A.expansion.Index}
    {p : A.PairPresentation B ℓ (M ℓ)} {D β d σ b θ : ℝ} (hp : p.Estimate D β d σ)
    (hD : (1 + β) * D ≤ θ * HA.historyWeight b ℓ) (hd : d ≤ θ * HA.historyWeight b ℓ) :
    |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖ ≤
      θ * (A.mass ℓ * HA.historyWeight b ℓ) +
        2 * θ * (B.mass (M ℓ) * HB.historyWeight b (M ℓ)) + (1 + β) * σ := by
  have h := hp.abs_mass_sub_add_norm_termNumerator_sub_le_of_le hD hd
  rw [hM.historyWeight_apply hC]
  linarith

/-- **The bound of the nontrivial young pairs of a history from their estimates** ([WL]
`sec:cauchy-proof`): the bounds of the pairs
(`PairPresentation.Estimate.abs_mass_sub_add_norm_termNumerator_sub_le`), summed with the history
factors `e^{b P}` by `prop:large-field-weight` in each run with the volumes of the histories
(`b ≤ B_h`; `ComponentHistory.summable_and_tsum_indicator_mass_mul_historyWeight_le`), are at most
`θ (1 + 2 max(δ_A, δ_B)) (Z_A + Z_B)`, for a matching which keeps the histories `HA`, `HB` (so that
the two terms of a pair have the same history factor, `PreservesHistory.historyWeight_apply`). -/
theorem YoungPairEstimateWith.youngPairBoundWith {HA : A.ComponentHistory}
    {HB : B.ComponentHistory} {b Bh δA δB θ : ℝ} {m : ℕ} (h : M.YoungPairEstimateWith HA b m θ)
    (hM : M.PreservesHistory HA HB) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (hA : A.LargeFieldWeightWith HA.volume Bh δA) (hB : B.LargeFieldWeightWith HB.volume Bh δB)
    (hb : 0 ≤ b) (hbh : b ≤ Bh) (hθ : 0 ≤ θ) :
    M.YoungPairBoundWith HA m (θ * (1 + 2 * max δA δB)) := by
  classical
  obtain ⟨D, β, d, σ, hp, hrate, hsσ, hσ⟩ := h
  set Y := HA.youngSet m
  have hδA := hA.nonneg (hb.trans hbh)
  have hδB := hB.nonneg (hb.trans hbh)
  -- the sums of the masses with their history factors in each run
  obtain ⟨hsA, hA'⟩ := HA.summable_and_tsum_indicator_mass_mul_historyWeight_le hA hb hbh
  obtain ⟨hsB, hB'⟩ := HB.summable_and_tsum_indicator_mass_mul_historyWeight_le hB hb hbh
  set fA : A.expansion.Index → ℝ := fun ℓ ↦ A.mass ℓ * HA.historyWeight b ℓ
  set gB : B.expansion.Index → ℝ :=
    ({B.trivialTerm}ᶜ : Set B.expansion.Index).indicator fun ℓ ↦ B.mass ℓ * HB.historyWeight b ℓ
  have hfA₀ : ∀ ℓ, 0 ≤ fA ℓ := fun ℓ ↦ mul_nonneg (A.mass_nonneg ℓ) (HA.historyWeight_pos b ℓ).le
  have hgB₀ : ∀ ℓ, 0 ≤ gB ℓ := fun ℓ ↦
    indicator_nonneg (fun ℓ _ ↦ mul_nonneg (B.mass_nonneg ℓ) (HB.historyWeight_pos b ℓ).le) ℓ
  have hsgB : Summable gB := hsB.indicator _
  have hYA : Summable (Y.indicator fA) ∧ ∑' ℓ, Y.indicator fA ℓ ≤ δA * A.totalMass := by
    have hle : ∀ ℓ, Y.indicator fA ℓ ≤
        ({A.trivialTerm}ᶜ : Set A.expansion.Index).indicator fA ℓ :=
      indicator_le_indicator_of_subset (fun ℓ hℓ ↦ hℓ.2) hfA₀
    have hs := hsA.indicator ({A.trivialTerm}ᶜ : Set A.expansion.Index)
    have hsY := hs.of_nonneg_of_le (indicator_nonneg fun ℓ _ ↦ hfA₀ ℓ) hle
    exact ⟨hsY, (hsY.tsum_le_tsum hle hs).trans (hA'.trans
      (mul_le_mul_of_nonneg_left (A.mass_le_totalMass _) hδA))⟩
  have hYB : Summable (fun ℓ ↦ gB (M ℓ)) ∧ ∑' ℓ, gB (M ℓ) ≤ δB * B.totalMass :=
    ⟨hsgB.comp_injective M.injective, (tsum_comp_le_tsum_of_inj hsgB hgB₀ M.injective).trans
      (hB'.trans (mul_le_mul_of_nonneg_left (B.mass_le_totalMass _) hδB))⟩
  -- the bound of each young pair
  have hpair : ∀ ℓ, Y.indicator (fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ℓ ≤
      θ * Y.indicator fA ℓ + 2 * θ * gB (M ℓ) +
        Y.indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ := fun ℓ ↦ by
    by_cases hℓ : ℓ ∈ Y
    · obtain ⟨p, hpℓ⟩ := hp ℓ hℓ
      have hM₀ : M ℓ ∈ ({B.trivialTerm}ᶜ : Set B.expansion.Index) :=
        M.apply_ne_trivialTerm_of_mem_youngSet (HA.youngSet_subset m hℓ)
      simp only [indicator_of_mem hℓ, gB, indicator_of_mem hM₀, fA]
      exact hM.abs_mass_sub_add_norm_termNumerator_sub_le hC hpℓ (hrate ℓ hℓ).1 (hrate ℓ hℓ).2
    · simp only [indicator_of_notMem hℓ]
      have := hgB₀ (M ℓ)
      have : 0 ≤ (1 : ℝ) := zero_le_one
      positivity
  have hmaj : Summable fun ℓ ↦ θ * Y.indicator fA ℓ + 2 * θ * gB (M ℓ) +
      Y.indicator (fun ℓ ↦ (1 + β ℓ) * σ ℓ) ℓ :=
    ((hYA.1.mul_left θ).add (hYB.1.mul_left (2 * θ))).add hsσ
  have hlhs₀ : ∀ ℓ, 0 ≤ Y.indicator (fun ℓ ↦
      |B.mass (M ℓ) - A.mass ℓ| + ‖B.termNumerator (M ℓ) - A.termNumerator ℓ‖) ℓ :=
    indicator_nonneg fun ℓ _ ↦ by positivity
  refine ((hmaj.of_nonneg_of_le hlhs₀ hpair).tsum_le_tsum hpair hmaj).trans ?_
  rw [(((hYA.1.mul_left θ).add (hYB.1.mul_left (2 * θ)))).tsum_add hsσ,
    (hYA.1.mul_left θ).tsum_add (hYB.1.mul_left (2 * θ)), tsum_mul_left, tsum_mul_left]
  have hA₁ := mul_le_mul_of_nonneg_left hYA.2 hθ
  have hB₁ := mul_le_mul_of_nonneg_left hYB.2 (by positivity : (0 : ℝ) ≤ 2 * θ)
  have hmax₁ : δA ≤ max δA δB := le_max_left _ _
  have hmax₂ : δB ≤ max δA δB := le_max_right _ _
  have hZA := A.totalMass_nonneg
  have hZB := B.totalMass_nonneg
  have k₁ : θ * (δA * A.totalMass) ≤ θ * (max δA δB * A.totalMass) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax₁ hZA) hθ
  have k₂ : 2 * θ * (δB * B.totalMass) ≤ 2 * θ * (max δA δB * B.totalMass) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmax₂ hZB) (by positivity)
  have k₃ : 0 ≤ θ * (max δA δB * A.totalMass) :=
    mul_nonneg hθ (mul_nonneg (hδA.trans hmax₁) hZA)
  nlinarith


/-- **The bound of the nontrivial young pairs from their estimates** ([WL] `sec:cauchy-proof`): the
bounds of the pairs (`PairPresentation.Estimate.abs_mass_sub_add_norm_termNumerator_sub_le`),
summed with the history factors `e^{b P}` by `prop:large-field-weight` in each run (`b ≤ B_h`;
`LargeFieldWeight.summable_and_tsum_indicator_mass_mul_historyWeight_le`), are at most
`θ (1 + 2 max(δ_A, δ_B)) (Z_A + Z_B)`, for the cube system of run B a shift of that of run A (so
that the two terms of a pair have the same history factor, `Matching.historyWeight_apply`): the
case of `YoungPairEstimateWith.youngPairBoundWith` for the histories read from the labels. -/
theorem YoungPairEstimate.youngPairBound {b Bh δA δB θ : ℝ} {m : ℕ}
    (h : M.YoungPairEstimate b m θ) (hC : A.cubeSystem.IsShift B.cubeSystem)
    (hA : A.LargeFieldWeight Bh δA)
    (hB : B.LargeFieldWeight Bh δB) (hb : 0 ≤ b) (hbh : b ≤ Bh) (hθ : 0 ≤ θ) :
    M.YoungPairBound m (θ * (1 + 2 * max δA δB)) :=
  youngPairBoundWith_labelHistory_iff.1 <|
    (youngPairEstimateWith_labelHistory_iff.2 h).youngPairBoundWith
      (M.labelHistory_preservesHistory hC) hC (largeFieldWeightWith_iff.2 hA)
      (largeFieldWeightWith_iff.2 hB) hb hbh hθ

end Matching

end StoppingTerms

end WilsonLoop

end CoreLean
