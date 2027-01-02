module

public import CoreLean.WilsonLoop.Proof.PairPhysicalMeasure
public import CoreLean.WilsonLoop.Proof.PairSoftShells
public import CoreLean.WilsonLoop.Proof.StoppedComparison
public import CoreLean.WilsonLoop.Proof.StoppedPairEstimate
import CoreLean.WilsonLoop.Proof.HistoryExcess
import CoreLean.WilsonLoop.Proof.PairMixedShells
import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates

/-!
# Layer, word and shell estimates for a stopped matching

## Main result

`StoppingTerms.eventually_hasStoppedComparison_of_presented` combines local estimates on
matched terms at orders `n` and `n + 1` for [WL] `sec:cauchy-proof`. It is conditional on
`Matching.HasPresentedComparison`, which asks for the masses and numerators of each young pair
as integrals on one measure space and for a bound on the integral of its excess.
`StoppingTerms.eventually_hasStoppedComparison_of_layers` is the special case
`Matching.HasLayerComparison`, where the integrals come from maps of the fields of the two
terms to physical variables and the excess is bounded by the two shell estimates.

## Implementation notes

`PairPresentation.HasLayerBounds` extends `HasLocalBounds` with the two shell cases of
[WL] `eq:three-piece`. The exponent difference on the common positive tests is subject to
`ComponentHistory.HasLayerCosts`. The shells give the integral bound for the same pair.
The trivial term uses a product of soft tests. On the other young terms the mixed tests
are charged to the two runs separately before summing with the history weight.

## References

* Supplement `lem:matched-terms`, `eq:excess-tests`, `prop:two-run-stopping`,
  `prop:dressed-loops-two-runs`.
* [WL] `lem:matched-decomposition`, `eq:young-old`, `thm:lf-comparison`, `prop:stopping-shells`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped NNReal ENNReal

namespace CoreLean.WilsonLoop

namespace StoppingTerms

variable {W W' : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
variable {i : A.expansion.Index} {i' : B.expansion.Index}

/-- Local data assumed for [WL] `lem:soft-shells` and `prop:stopping-shells`. Both tests
use the same threshold and at most `N ^ 4` positions. We assume a uniform relative error
`e` where either argument is below the enlarged threshold, and an integrable majorant
on each run's own positive test with integral at most `exp (2 * U)` times its term mass. -/
def PairPresentation.HasSoftShell (p : A.PairPresentation B i i')
    (κ U : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (t : ℝ≥0∞) (δ : ℝ≥0) (f g : p.Ω → ι → ℝ≥0∞) (u v : p.Ω → ℝ),
    (δ : ℝ) = e ∧ t ≠ 0 ∧ t ≠ ∞ ∧ s.card ≤ N ^ 4 ∧
    (∀ᵐ x ∂p.μ, p.testA x = softProduct κ t (f x) s) ∧
    (∀ᵐ x ∂p.μ, p.testB x = softProduct κ t (g x) s) ∧
    (∀ᵐ x ∂p.μ, ∀ l ∈ s, min (f x l) (g x l) < (1 + ENNReal.ofReal κ) * t →
      absDiff (f x l) (g x l) ≤ δ * t) ∧
    Integrable u p.μ ∧ Integrable v p.μ ∧
    (∀ᵐ x ∂p.μ, 0 ≤ u x ∧ (0 < p.testA x → p.restA x ≤ u x)) ∧
    (∀ᵐ x ∂p.μ, 0 ≤ v x ∧ (0 < p.testB x → p.restB x ≤ v x)) ∧
    (∫ x, u x ∂p.μ) ≤ Real.exp (2 * U) * A.mass i ∧
    (∫ x, v x ∂p.μ) ≤ Real.exp (2 * U) * B.mass i'

/-- The two excesses of [WL] `eq:three-piece` together fit the rate of `prop:stopping-shells`
times the sum of the total masses, given the soft tests and majorants above. -/
theorem PairPresentation.HasSoftShell.integral_le {p : A.PairPresentation B i i'}
    {κ U e : ℝ} {N : ℕ} (h : p.HasSoftShell κ U N e) (hκ : 0 < κ) :
    (∫ x, p.excess x ∂p.μ) ≤ stoppingShellRate κ U N e * (A.totalMass + B.totalMass) := by
  obtain ⟨ι, s, t, δ, f, g, u, v, rfl, ht₀, ht, hcard, htests⟩ := h
  obtain ⟨ha, hb, hδ, hu, hv, hu', hv', hA, hB⟩ := htests
  refine (p.integral_excess_le_of_softProduct hκ ht₀ ht hcard f g ha hb hδ
    u v hu hv hu' hv' hA hB).trans ?_
  have hr : 0 ≤ stoppingShellRate κ U N δ := stoppingShellRate_nonneg hκ.le N δ.coe_nonneg
  exact mul_le_mul (div_le_self hr (by norm_num))
    (add_le_add (A.mass_le_totalMass i) (B.mass_le_totalMass i'))
    (add_nonneg (A.mass_nonneg i) (B.mass_nonneg i')) hr

/-- Local data assumed for the nontrivial pairs of [WL] `thm:lf-comparison`. We assume
factorisations into soft and sharp parts and four integrable majorants with combined cost
at most `r`. The soft changes have a common coefficient `d`. Each sharp change has its own
allowance (expected from Supplement `eq:excess-tests` after propagation). -/
def PairPresentation.HasMixedShell (p : A.PairPresentation B i i') (r : ℝ) : Prop :=
  ∃ (a b f g sA sB eA eB : p.Ω → ℝ) (d : ℝ),
    (∀ᵐ x ∂p.μ, p.testA x = a x * f x ∧ 0 ≤ a x ∧ 0 ≤ f x) ∧
    (∀ᵐ x ∂p.μ, p.testB x = b x * g x ∧ 0 ≤ b x ∧ 0 ≤ g x) ∧
    (∀ᵐ x ∂p.μ, (a x - b x)⁺ * f x * p.restA x ≤ d * sA x) ∧
    (∀ᵐ x ∂p.μ, (b x - a x)⁺ * g x * p.restB x ≤ d * sB x) ∧
    (∀ᵐ x ∂p.μ, a x * (f x - g x)⁺ * p.restA x ≤ eA x) ∧
    (∀ᵐ x ∂p.μ, b x * (g x - f x)⁺ * p.restB x ≤ eB x) ∧
    Integrable sA p.μ ∧ Integrable sB p.μ ∧ Integrable eA p.μ ∧ Integrable eB p.μ ∧
    d * ((∫ x, sA x ∂p.μ) + ∫ x, sB x ∂p.μ) +
      ((∫ x, eA x ∂p.μ) + ∫ x, eB x ∂p.μ) ≤ r

/-- The assumed mixed-test estimates bound the sum of the two excess integrals in
[WL] `eq:three-piece` by their combined allowance. -/
theorem PairPresentation.HasMixedShell.integral_le {p : A.PairPresentation B i i'}
    {r : ℝ} (h : p.HasMixedShell r) : (∫ x, p.excess x ∂p.μ) ≤ r := by
  obtain ⟨a, b, f, g, sA, sB, eA, eB, d, htests⟩ := h
  obtain ⟨ha, hb, hsA, hsB, heA, heB, hiA, hiB, hjA, hjB, hcost⟩ := htests
  exact (p.integral_excess_le_of_mixed_tests a b f g sA sB eA eB ha hb hsA hsB heA heB
    hiA hiB hjA hjB).trans hcost

/-- The marked charges of one run are assumed nonnegative and summable on its nontrivial
young set with the indicated mass bound (expected from [WL] `prop:large-field-weight`
with one marked position in `thm:lf-comparison`). The extra unit in the weight absorbs
`1 + P` in `sec:cauchy-proof`. -/
def ComponentHistory.HasYoungCharges (H : A.ComponentHistory) (m : ℕ) (Cw : ℝ)
    (u : A.expansion.Index → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧
  Summable ((H.youngSet m).indicator fun i ↦ H.historyWeight (Cw + 1) i * u i) ∧
  ∑' i, (H.youngSet m).indicator (fun l ↦ H.historyWeight (Cw + 1) l * u l) i ≤ A.totalMass

/-- Exponential rests and costs assumed on the common positive tests (expected from
Supplement `prop:two-run-stopping`). The reference order for the layer costs is
`K - S.intervalLength K` as in `eq:comparison-scales`. -/
abbrev PairPresentation.HasLayerCosts (p : A.PairPresentation B i i') (H : A.ComponentHistory)
    (S : ComparisonScales) (K : ℕ) (c F : ℝ) (f g : p.Ω → ℝ) : Prop :=
  ∀ᵐ x ∂p.μ, 0 < p.testA x → 0 < p.testB x →
    p.restA x = Real.exp (f x) ∧ p.restB x = Real.exp (g x) ∧
    H.HasLayerCosts i S K (K - S.intervalLength K) c F (g x - f x)

/-- Assumptions on a young pair for [WL] `thm:lf-comparison` and `prop:stopping-shells`.
We assume the local bounds with layer costs on the common positive tests (expected from
Supplement `prop:two-run-stopping`, `eq:stopped-density`). Each word uses A's history weight
on its own density support (expected from [WL] `lem:term-bound` and preservation of histories).
On the overlap we assume the comparison with A's constant exponent (expected from Supplement
`prop:dressed-loops-two-runs` and [WL] `eq:leading-word-difference`). The excess of
[WL] `eq:three-piece` is assumed a.e. strongly measurable. For `0 < κ` the two shell cases
give its integral bound. -/
structure PairPresentation.HasLayerBounds (p : A.PairPresentation B i i') (H : A.ComponentHistory)
    (S : ComparisonScales) (K : ℕ) (c F R C b Cw lam κ U : ℝ) (N : ℕ) (e uA vB : ℝ)
    (z : ℂ) (f g : p.Ω → ℝ) : Prop extends
    p.HasLocalBounds f g (H.HasLayerCosts i S K (K - S.intervalLength K) c F) z
      (b * H.historyWeight Cw i)
      (R * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam)) where
  ofLocalBounds ::
  /-- Soft tests and majorants assumed at the trivial key (expected from [WL]
  `lem:soft-shells` and `prop:stopping-shells`). -/
  soft : i = A.trivialTerm → p.HasSoftShell κ U N e
  /-- Mixed tests and majorants assumed at each other key (expected from [WL]
  `thm:lf-comparison` and Supplement `eq:excess-tests`). -/
  mixed : i ≠ A.trivialTerm → p.HasMixedShell
    (C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
      (1 + H.totalVolume i) * (uA + vB))

namespace PairPresentation.HasLayerBounds

variable {p : A.PairPresentation B i i'} {H : A.ComponentHistory} {S : ComparisonScales}
    {K : ℕ} {c F R C b Cw lam κ U : ℝ} {N : ℕ} {e uA vB : ℝ} {z : ℂ} {f g : p.Ω → ℝ}

/-- Separate assumptions for [WL] `thm:lf-comparison` and `prop:stopping-shells`,
equivalent to the local bounds and the two shell cases of `HasLayerBounds`. -/
theorem mk (layers : p.HasLayerCosts H S K c F f g)
    (wordA_le : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → ‖p.wordA x‖ ≤ b * H.historyWeight Cw i)
    (wordB_le : ∀ᵐ x ∂p.μ, p.testB x * p.restB x ≠ 0 → ‖p.wordB x‖ ≤ b * H.historyWeight Cw i)
    (diff_le : ∀ᵐ x ∂p.μ, p.testA x * p.restA x ≠ 0 → p.testB x * p.restB x ≠ 0 →
      ‖Complex.exp (-z) * p.wordB x - p.wordA x‖ ≤
        R * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam))
    (measurable : AEStronglyMeasurable p.excess p.μ)
    (soft : i = A.trivialTerm → p.HasSoftShell κ U N e)
    (mixed : i ≠ A.trivialTerm → p.HasMixedShell
      (C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
        (1 + H.totalVolume i) * (uA + vB))) :
    p.HasLayerBounds H S K c F R C b Cw lam κ U N e uA vB z f g :=
  .ofLocalBounds (.mk layers wordA_le wordB_le diff_le measurable) soft mixed

variable (self : p.HasLayerBounds H S K c F R C b Cw lam κ U N e uA vB z f g)

include self in
/-- Exponential rests and costs assumed here (expected from Supplement `prop:two-run-stopping`). -/
theorem layers : p.HasLayerCosts H S K c F f g := self.exponents

-- Keep the qualified projection names for the fields now inherited from `HasLocalBounds`.
namespace Projections

/-- A's word bound, assumed here (expected from [WL] `lem:term-bound`). -/
abbrev wordA_le := self.toHasLocalBounds.wordA_le

/-- B's word bound, assumed here (expected from [WL] `lem:term-bound`). -/
abbrev wordB_le := self.toHasLocalBounds.wordB_le

/-- Comparison assumed on the overlap (expected from Supplement `prop:dressed-loops-two-runs`). -/
abbrev diff_le := self.toHasLocalBounds.diff_le

/-- A.e. strong measurability assumed for the excess of [WL] `eq:three-piece`. -/
abbrev measurable := self.toHasLocalBounds.measurable

end Projections

export Projections (wordA_le wordB_le diff_le measurable)

end PairPresentation.HasLayerBounds

attribute [deprecated "Use `HasLocalBounds.exponents` with `ComponentHistory.HasLayerCosts`."
  (since := "2027-01-02")] PairPresentation.HasLayerCosts

/-- Local comparison data assumed on a matching of [WL] `lem:matched-decomposition`.
For each young key, including the trivial key, we assume both weighted map laws and
numerator identities on one measure space (expected from Supplement `def:matched-terms`,
`lem:matched-terms` and [WL] `sec:cauchy-proof`). The charges belong to the separate runs.
A single exponent difference `z` works for every key at this cutoff, with the bound
expected from Supplement `prop:dressed-loops-two-runs`, `eq:loop-numbers`. -/
def Matching.HasLayerComparison (M : A.Matching B) (H : A.ComponentHistory) (J : B.ComponentHistory)
    (S : ComparisonScales) (K : ℕ) (c F R D C b Cw lam κ U : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ (u : A.expansion.Index → ℝ) (v : B.expansion.Index → ℝ) (z : ℂ),
    H.HasYoungCharges (S.youngDepth K) Cw u ∧ J.HasYoungCharges (S.youngDepth K) Cw v ∧
    ‖z‖ ≤ D * S.loopNumber K ∧
    ∀ i, H.IsYoung (n - S.youngDepth K) i →
      ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
        (a : A.WeightedPushforward i μ) (d : B.WeightedPushforward (M i) μ) (f g : Ω → ℝ),
        (PairPresentation.ofWeightedPushforward a d).HasLayerBounds H S K c F R C b Cw lam κ U N e
          (u i) (v (M i)) z f g

/-- Local comparison data assumed on a matching of [WL] `lem:matched-decomposition`, read from
the masses and numerators of the terms only. For each young key, including the trivial key, we
assume a presentation of both terms by integrals on one measure space with local bounds (expected
from Supplement `prop:two-run-stopping`, `prop:dressed-loops-two-runs`). The integral of the excess
in [WL] `eq:three-piece` is assumed bounded by the rate of `prop:stopping-shells` at the trivial
key and by the two charges at each other key (expected from `thm:lf-comparison`). The charges
belong to the separate runs, and a single exponent difference `z` works for every key at this
cutoff. Neither a map from the fields of a term nor the form of the shells is asked for. For
`0 < κ` the data of `Matching.HasLayerComparison` are a special case
(`Matching.HasLayerComparison.hasPresentedComparison`). -/
def Matching.HasPresentedComparison (M : A.Matching B) (H : A.ComponentHistory)
    (J : B.ComponentHistory) (S : ComparisonScales) (K : ℕ) (c F R D C b Cw lam κ U : ℝ)
    (N : ℕ) (e : ℝ) : Prop :=
  ∃ (u : A.expansion.Index → ℝ) (v : B.expansion.Index → ℝ) (z : ℂ),
    H.HasYoungCharges (S.youngDepth K) Cw u ∧ J.HasYoungCharges (S.youngDepth K) Cw v ∧
    ‖z‖ ≤ D * S.loopNumber K ∧
    ∀ i, H.IsYoung (n - S.youngDepth K) i →
      ∃ (p : A.PairPresentation B i (M i)) (f g : p.Ω → ℝ),
        p.HasLocalBounds f g (H.HasLayerCosts i S K (K - S.intervalLength K) c F) z
          (b * H.historyWeight Cw i)
          (R * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam)) ∧
        (i = A.trivialTerm →
          (∫ x, p.excess x ∂p.μ) ≤ stoppingShellRate κ U N e * (A.totalMass + B.totalMass)) ∧
        (i ≠ A.trivialTerm → (∫ x, p.excess x ∂p.μ) ≤
          C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
            (1 + H.totalVolume i) * (u i + v (M i)))

/-- The two weighted pushforwards of each young pair give its integrals, and the soft and mixed
shells of [WL] `prop:stopping-shells` and `thm:lf-comparison` bound the integral of its excess.
The soft width `κ` must be positive. -/
theorem Matching.HasLayerComparison.hasPresentedComparison {M : A.Matching B}
    {H : A.ComponentHistory} {J : B.ComponentHistory} {S : ComparisonScales} {K : ℕ}
    {c F R D C b Cw lam κ U : ℝ} {N : ℕ} {e : ℝ}
    (h : M.HasLayerComparison H J S K c F R D C b Cw lam κ U N e) (hκ : 0 < κ) :
    M.HasPresentedComparison H J S K c F R D C b Cw lam κ U N e := by
  obtain ⟨u, v, z, hu, hv, hz, hp⟩ := h
  refine ⟨u, v, z, hu, hv, hz, fun i hi ↦ ?_⟩
  obtain ⟨Ω, _, μ, a, d, f, g, bounds⟩ := hp i hi
  exact ⟨.ofWeightedPushforward a d, f, g, bounds.toHasLocalBounds,
    fun hi' ↦ (bounds.soft hi').integral_le hκ, fun hi' ↦ (bounds.mixed hi').integral_le⟩

/-- For all sufficiently large cutoffs, the assumed local data give the stopped comparison
of [WL] `sec:cauchy-proof` on every history-preserving matching on shifted grids.
The coefficients cover the layer sum of Supplement `eq:stopped-density` and restoration
of the constant exponent of B in `prop:dressed-loops-two-runs`. The trivial shell is
bounded separately from the weighted sum of [WL] `thm:lf-comparison`. Only the integrals
of `Matching.HasPresentedComparison` are used. -/
theorem eventually_hasStoppedComparison_of_presented
    (S : ComparisonScales) (j : ℕ) {c F R D b C Cw : ℝ}
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hC : 2 * F ≤ C) (hR : R + 2 * D * b ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ {W W' : ℂ} {L n : ℕ}
      {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)} {M : A.Matching B}
      {H : A.ComponentHistory} {J : B.ComponentHistory}, n + j = K →
      M.PreservesHistory H J → A.cubeSystem.IsShift B.cubeSystem →
      ∀ {lam V κ U : ℝ} {N : ℕ} {e : ℝ}, 0 ≤ lam →
      (A.cubeSystem.cellNum n : ℝ) ^ 4 ≤ V →
      M.HasPresentedComparison H J S K c F R D C b Cw lam κ U N e →
      M.HasStoppedComparison H S K c C V b Cw lam (stoppingShellRate κ U N e) := by
  classical
  filter_upwards [S.eventually_pair_estimate_of_localBounds j (Cw := Cw) hc hF hD hb hC hR]
    with K hpair
  have hl : K - S.intervalLength K + S.intervalLength K = K := by
    have := S.eight_mul_intervalLength_le K
    omega
  intro W W' L n A B M H J hK hM hshift lam V κ U N e hlam hV h
  obtain ⟨u, v, z, hu, hv, hz, hp⟩ := h
  obtain ⟨hu₀, hsu, htu⟩ := hu
  obtain ⟨hv₀, hsv, htv⟩ := hv
  let r := C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K)
  have hr : 0 ≤ r := mul_nonneg ((mul_nonneg zero_le_two hF).trans hC)
    (add_nonneg (Real.exp_pos _).le (S.comparisonRate_nonneg K))
  let σ (i : A.expansion.Index) :=
    if i = A.trivialTerm then stoppingShellRate κ U N e * (A.totalMass + B.totalMass)
    else r * (1 + H.totalVolume i) * (u i + v (M i))
  -- The weighted sum excludes the trivial key. Each charge uses its own run's history.
  have hσ (i : A.expansion.Index) (hi : i ∈ H.youngSet (S.youngDepth K)) :
      0 ≤ σ i ∧ σ i ≤ r * (1 + H.totalVolume i) * (u i + v (M i)) := by
    simp only [σ, ite_eq_right (H.mem_youngSet.mp hi).2]
    exact ⟨mul_nonneg (mul_nonneg hr (add_nonneg zero_le_one (H.totalVolume_nonneg i)))
      (add_nonneg (hu₀ i) (hv₀ _)), le_rfl⟩
  have hsum := hM.summable_and_tsum_weight_mul_excess_le hshift (S.youngDepth K)
    (b := Cw) hr u v σ hu₀ hv₀ hσ hsu hsv htu htv
  refine ⟨σ, ?_, by simp [σ], hsum⟩
  intro i hi
  obtain ⟨p, f, g, bounds, htriv, hnontriv⟩ := hp i hi
  refine ⟨p, hpair H p _ hK hl hi f g z lam (σ i) V hlam hV hz bounds ?_⟩
  by_cases hi' : i = A.trivialTerm
  · simpa only [σ, ite_eq_left hi'] using htriv hi'
  · simpa only [σ, ite_eq_right hi'] using hnontriv hi'

/-- The special case of `eventually_hasStoppedComparison_of_presented` in which each young pair
is given by two weighted pushforwards with the layer, word and shell estimates of
`Matching.HasLayerComparison` ([WL] `sec:cauchy-proof`). -/
theorem eventually_hasStoppedComparison_of_layers
    (S : ComparisonScales) (j : ℕ) {c F R D b C Cw : ℝ}
    (hc : 0 ≤ c) (hF : 0 ≤ F) (hD : 0 ≤ D) (hb : 0 ≤ b)
    (hC : 2 * F ≤ C) (hR : R + 2 * D * b ≤ C) :
    ∀ᶠ K : ℕ in atTop, ∀ {W W' : ℂ} {L n : ℕ}
      {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)} {M : A.Matching B}
      {H : A.ComponentHistory} {J : B.ComponentHistory}, n + j = K →
      M.PreservesHistory H J → A.cubeSystem.IsShift B.cubeSystem →
      ∀ {lam V κ U : ℝ} {N : ℕ} {e : ℝ}, 0 ≤ lam → 0 < κ →
      (A.cubeSystem.cellNum n : ℝ) ^ 4 ≤ V →
      M.HasLayerComparison H J S K c F R D C b Cw lam κ U N e →
      M.HasStoppedComparison H S K c C V b Cw lam (stoppingShellRate κ U N e) := by
  filter_upwards [eventually_hasStoppedComparison_of_presented S j (Cw := Cw) hc hF hD hb hC hR]
    with K hK
  intro W W' L n A B M H J hn hM hshift lam V κ U N e hlam hκ hV h
  exact hK hn hM hshift hlam hV (h.hasPresentedComparison hκ)

end StoppingTerms

end CoreLean.WilsonLoop
