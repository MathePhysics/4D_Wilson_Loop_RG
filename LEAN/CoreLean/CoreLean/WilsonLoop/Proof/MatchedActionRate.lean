module

public import CoreLean.WilsonLoop.Proof.BackwardCouplingFlow
public import CoreLean.WilsonLoop.Proof.StoppedActionRate
public import CoreLean.WilsonLoop.Proof.StoppedLayerAction
import CoreLean.WilsonLoop.Proof.ComparisonStrip

/-!
# The action difference of matched terms at the running couplings

In the proof of Supplement `prop:two-run-stopping`, cancellation of the counterterms leaves
the actions of the two fields with the inverse squared couplings at the last common order
`l = K - H`: order `l` in run A and order `l + 1` in run B. This file bounds their difference
by a multiple of `V (1 + H) w`, where `V = N_q⁴ + P` is the volume of the matched term of run A.

## Main statements

* `ComparisonScales.eventually_abs_matched_action_sub_le` assumes a bound on the difference of
  the inverse squared couplings at the order `l`.
* `ComparisonScales.exists_eventually_abs_matched_action_sub_le_of_flowCoeff` takes the running
  couplings of a construction and derives this bound from the comparison of the coefficients.

## Implementation notes

Here `H = S.intervalLength K` and `w = S.comparisonRate K`. The volume is that of run A for both
runs, by `StoppingTerms.Matching.norm_action_apply_le`. The fields `U` and `U'` are arbitrary
subject to the displayed hypotheses. The exponential bound on the difference of their actions is
assumed (expected from Supplement `prop:two-minima` at the minimisers of the two runs, for young
terms).

## References

* Supplement `eq:affine-two-runs`, `eq:comparison-scales`, `lem:young-constants`,
  `eq:coupling-backward`, `prop:two-minima`, `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:tube-couplings`, `def:construction`, `eq:beta-definition`, `eq:data-parameter`,
  `eq:coupling-differences`, `eq:recursion-solution`.
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop.ComparisonScales

/-- The action contribution to Supplement `eq:stopped-density` for a matched term, at the last
common order `l = K - H`: the actions of `U'` and `U`, with the inverse squared couplings
`y (l + 1)` of run B and `x l` of run A, differ by at most `(1 + F) C V (1 + H) w`, where
`V = N_q⁴ + P` is read in run A.

The threshold for `K` precedes the tube, the terms, the fields and the constants. Assumed here are
the bound on `y (l + 1) - x l` (expected from [WL] `eq:recursion-solution`), the bound `ε` on the
plaquettes of `U'` in the layers of the label and its smallness (expected from regularity with
[WL] `eq:data-parameter`), and the exponential bound on the difference of the two actions
(expected from Supplement `prop:two-minima` for young terms). -/
theorem eventually_abs_matched_action_sub_le
    (S : ComparisonScales) {c t b : ℝ}
    (hc : 0 < c) (ht : 0 ≤ t) (ht' : t < 1) (_hb : 0 ≤ b) :
    ∀ᶠ K : ℕ in atTop, ∀ {𝔠 : TubeClass} (R : Tube 𝔠) {x : ℕ → ℝ},
      R.t ≤ K → R.b' ≤ b → R.IsHistory K K x →
      ∀ l : ℕ, l + S.intervalLength K = K →
      ∀ {W W' : ℂ} {L n N : ℕ} [NeZero N] {G : GaugeGroup N}
        {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
        (M : A.Matching B), A.cubeSystem.IsShift B.cubeSystem →
      ∀ (H : A.ComponentHistory) (i : A.expansion.Index)
        (U : Config N A.cubeSystem.size) (U' : GField G B.cubeSystem.size)
        (y : ℕ → ℝ) (ε F C : ℝ), 0 ≤ F → 0 ≤ C →
        (B.label (M i)).LayerPlaquettesLE U' (fun _ ↦ ε) →
        Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε) ≤ 1 / 2 →
        6 * (Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε)) ^ 2 ≤ C →
        |y (l + 1) - x l| ≤ F * (S.logFactor K * (l + 2) * t ^ (l + 1) +
          ((K : ℝ) - l) * S.comparisonRate K) →
        |(action U'.toConfig).re - (action U).re| ≤ C * Real.exp (-c * K) *
          ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) →
        |(-(y (l + 1) : ℂ) * action U'.toConfig).re - (-(x l : ℂ) * action U).re| ≤
          (1 + F) * C * ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) *
            ((1 + S.intervalLength K) * S.comparisonRate K) := by
  filter_upwards [S.eventually_abs_action_sub_le hc ht ht'] with K hK
  intro 𝔠 R x hcut hslope hx l hl W W' L n N _ G A B M hshift H i U U' y ε F C hF hC
    hU' hs hεC hδ hdiff
  have hV : 0 ≤ (A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i :=
    add_nonneg (by positivity) (H.totalVolume_nonneg i)
  have haction : |(action U'.toConfig).re| ≤
      C * ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) :=
    (Complex.abs_re_le_norm _).trans <| (M.norm_action_apply_le hshift H i hU' hs).trans <|
      mul_le_mul_of_nonneg_right hεC hV
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    neg_mul, neg_mul, neg_sub_neg, abs_sub_comm]
  exact hK R hcut hslope hx l hl _ _ _ F C _ hF hC hV hδ haction hdiff

/-- The action contribution to Supplement `eq:stopped-density` for a matched term at the running
couplings of a construction, with the targets `(K, g)` in run A and `(K + 1, g)` in run B. At the
last common order `l = K - H` the two action terms differ by at most
`(1 + F (1 + E + Z)) C V (1 + H) w`, where `V = N_q⁴ + P` is read in run A.

The constant `F` and the threshold for `K` precede the construction, the target `g`, the trial
constants `E` and `Z`, the terms and the fields. The cutoff is uniform over the targets whose tube
satisfies the two displayed bounds. Assumed here are:
* the comparison of the coefficients of the two runs (expected from Supplement
  `eq:affine-two-runs`);
* the bounds on `e_i`, and on `z_j` for `J ≤ j ≤ K` (expected from `lem:young-constants`);
* the individual bounds `HasSecondComparisonBounds` (expected from `sec:family-comparison`) and
  the slope of the reference couplings `ĝ`;
* the bound `ε` on the plaquettes of `U'` in the layers of the label and its smallness (expected
  from regularity with [WL] `eq:data-parameter`);
* the exponential bound on the difference of the two actions (expected from `prop:two-minima` for
  young terms). -/
theorem exists_eventually_abs_matched_action_sub_le_of_flowCoeff
    (S : ComparisonScales) (hS : 0 ≤ S.logPower) {c a t b Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (ha : 0 < a) (ht : 0 < t) (ht' : t < 1) (hb : 0 ≤ b)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ F : ℝ, 0 ≤ F ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
        {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
        {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀),
        (ConstructionConstants.tube hg (w.le_γ₀ hle)).t ≤ K →
        (ConstructionConstants.tube hg (w.le_γ₀ hle)).b' ≤ b →
      ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
      ∀ {J : ℕ} {ĝ : ℕ → ℝ} {gbar : ℝ} {u z e : ℕ → ℝ},
        IsCouplingSlope ĝ K a gbar → 2 * J ≤ K →
        HasSecondComparisonBounds ĝ J K S.aStar Cu Cz u z →
        (∀ i, 0 < i → i ≤ K →
          e i ≤ E * comparisonWeight (S.logFactor K) t (S.comparisonRate K) ĝ i) →
        (∀ j ∈ Icc J K, z j ≤ Z * S.comparisonRate K) →
        (∀ i ∈ Ioc 0 K,
          |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
            w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ Cδ * (E₀ * e i + u i * z i)) →
      ∀ l : ℕ, l + S.intervalLength K = K →
      ∀ {W W' : ℂ} {n : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}
        (M : A.Matching B), A.cubeSystem.IsShift B.cubeSystem →
      ∀ (H : A.ComponentHistory) (i : A.expansion.Index)
        (U : Config N A.cubeSystem.size) (U' : GField G B.cubeSystem.size)
        (ε C : ℝ), 0 ≤ C →
        (B.label (M i)).LayerPlaquettesLE U' (fun _ ↦ ε) →
        Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε) ≤ 1 / 2 →
        6 * (Real.sqrt N * ((B.cubeSystem.L : ℝ) ^ 2 * ε)) ^ 2 ≤ C →
        |(action U'.toConfig).re - (action U).re| ≤ C * Real.exp (-c * K) *
          ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) →
        |(-(w.rg.invSq (K + 1) g (l + 1) : ℂ) * action U'.toConfig).re -
          (-(w.rg.invSq K g l : ℂ) * action U).re| ≤
          (1 + F * (1 + E + Z)) * C * ((A.cubeSystem.cellNum n : ℝ) ^ 4 + H.totalVolume i) *
            ((1 + S.intervalLength K) * S.comparisonRate K) := by
  obtain ⟨F, hF, hflow⟩ :=
    ZeroCouplingSetting.WLConstruction.exists_abs_invSq_succ_sub_le_of_secondBounds
      ha S.two_lt_aStar ht ht' hu hz hd h₀
  refine ⟨F, hF, ?_⟩
  filter_upwards [S.eventually_abs_matched_action_sub_le hc ht.le ht' hb,
    S.tendsto_intervalLength.eventually_gt_atTop 0] with K hK hH
  intro N L _ _ G _ P T w g hg hle hcut hslope E Z hE hZ J ĝ gbar u z e hĝ hJ hX he hlate hcoeff
    l hl W W' n A B M hshift H i U U' ε C hC hU' hs hεC hdiff
  have hδ := (hflow w hg hle hE hZ hĝ hJ (S.logFactor_nonneg K) (S.rpow_le_comparisonRate hS K)
    hX he hlate hcoeff l (by omega)).2
  exact hK _ hcut hslope (w.isWLConstruction.isHistory g hg (w.le_γ₀ hle) K) l hl M hshift H i
    U U' (w.rg.invSq (K + 1) g) ε _ C (by positivity) hC hU' hs hεC hδ hdiff

end CoreLean.WilsonLoop.ComparisonScales
