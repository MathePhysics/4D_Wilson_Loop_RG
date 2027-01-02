module

public import CoreLean.WilsonLoop.Proof.BackwardCoupling
public import CoreLean.WilsonLoop.Proof.FlowCoefficientDifference

/-!
# The coupling difference of two runs from the comparison of their coefficients

Run A has target `(K, g)` and run B has target `(K + 1, g)`. The difference
`δ_n = (g^B_{n+1})⁻² - (g^A_n)⁻²` of their inverse squared couplings is a sum of differences of
coefficients of the flow. A bound of these summands by `C_δ (E₀ e_i + u_i z_i)` gives the backward
sum of Supplement `eq:coupling-backward`, and the sums over the orders give the bound
[WL] `eq:recursion-solution`.

## Main statements

* `ZeroCouplingSetting.WLConstruction.exists_abs_invSq_succ_sub_le_of_secondBounds` gives
  both bounds for the inverse squared couplings from the individual second-family estimates.
* `ZeroCouplingSetting.WLConstruction.exists_abs_invSq_succ_sub_le` specialises this to
  `HasForwardComparisonBounds`.

## References

* [WL] `eq:beta-definition`, `eq:coupling-differences`, `eq:recursion-solution`.
* Supplement `eq:affine-two-runs`, `lem:young-constants`, `eq:coupling-backward`.
-/

public section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

open Finset

/-- [WL] `eq:recursion-solution` for the difference `(g^B_{n+1})⁻² - (g^A_n)⁻²` of the runs with the
targets `(K + 1, g)` and `(K, g)`, at the orders `n < K`: with the square root of the distance
from `K`, and with the distance itself as in the source. At `n = K` the difference is zero
(`invSq_succ_sub_eq_sum_flowCoeff_sub`).

The constant `B` precedes the construction `w`, the target, the reference couplings `ĝ`, the
scales `Λ` and `s` (the number `w` of the source), and the trial constants `E` and `Z`. Assumed
here are the comparison of the coefficients of the two runs at the orders `0 < i ≤ K` (expected from
Supplement `eq:affine-two-runs`), the bounds on `e_i` for `0 < i ≤ K` and on `z_j` for `J ≤ j ≤ K`
(expected from `lem:young-constants`), and the individual bounds on `u` and on `z` below `J`
in `HasSecondComparisonBounds` (expected from Supplement `sec:family-comparison`). -/
theorem exists_abs_invSq_succ_sub_le_of_secondBounds {c a t Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (ha : 2 < a) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
      (w : P.WLConstruction T) {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀),
    ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
    ∀ {K J : ℕ} {ĝ : ℕ → ℝ} {gbar Λ s : ℝ} {u z e : ℕ → ℝ},
      IsCouplingSlope ĝ K c gbar → 2 * J ≤ K → 0 ≤ Λ → (K : ℝ) ^ (1 - a) ≤ s →
      HasSecondComparisonBounds ĝ J K a Cu Cz u z →
      (∀ i, 0 < i → i ≤ K → e i ≤ E * comparisonWeight Λ t s ĝ i) →
      (∀ j ∈ Icc J K, z j ≤ Z * s) →
      (∀ i ∈ Ioc 0 K,
        |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
          w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ Cδ * (E₀ * e i + u i * z i)) →
      ∀ n < K,
        |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤
          B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + (1 + √(((K : ℝ) - n) / c)) * s) ∧
        |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤
          B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + ((K : ℝ) - n) * s) := by
  obtain ⟨B, hB, hbound⟩ := exists_abs_coupling_sub_le_of_secondBounds hc ha ht ht' hu hz hd h₀
  refine ⟨B, hB, ?_⟩
  intro N _ G _ L _ P T w g hg hle E Z hE hZ K J ĝ gbar Λ s u z e
    hslope hJ hΛ hs hX he hlate hF
  refine hbound hE hZ hslope hJ hΛ hs hX he hlate fun n hn ↦ ?_
  exact w.abs_invSq_succ_sub_le_sum hg hle hn.le fun i hi ↦
    hF i (Ioc_subset_Ioc_left n.zero_le hi)

/-- [WL] `eq:recursion-solution` under the forward comparison bounds of Supplement
`eq:first-comparison`. Only their second-family bounds enter the backward sum. -/
theorem exists_abs_invSq_succ_sub_le {c a t Cu Cz Cδ E₀ : ℝ}
    (hc : 0 < c) (ha : 2 < a) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ Cu) (hz : 0 ≤ Cz) (hd : 0 ≤ Cδ) (h₀ : 0 ≤ E₀) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
      (w : P.WLConstruction T) {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀),
    ∀ {E Z : ℝ}, 0 ≤ E → 0 ≤ Z →
    ∀ {K J : ℕ} {ĝ : ℕ → ℝ} {gbar Λ s Bp ag Cf : ℝ}
      {θ : ℕ → ℕ → ℝ} {γ u z f e : ℕ → ℝ},
      IsCouplingSlope ĝ K c gbar → 2 * J ≤ K → 0 ≤ Λ → (K : ℝ) ^ (1 - a) ≤ s →
      HasForwardComparisonBounds ĝ J K Λ t s a Bp ag Cu Cz Cf θ γ u z f →
      (∀ i, 0 < i → i ≤ K → e i ≤ E * comparisonWeight Λ t s ĝ i) →
      (∀ j ∈ Icc J K, z j ≤ Z * s) →
      (∀ i ∈ Ioc 0 K,
        |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
          w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ Cδ * (E₀ * e i + u i * z i)) →
      ∀ n < K,
        |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤
          B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + (1 + √(((K : ℝ) - n) / c)) * s) ∧
        |w.rg.invSq (K + 1) g (n + 1) - w.rg.invSq K g n| ≤
          B * (1 + E + Z) * (Λ * (n + 2) * t ^ (n + 1) + ((K : ℝ) - n) * s) := by
  obtain ⟨B, hB, hbound⟩ := exists_abs_invSq_succ_sub_le_of_secondBounds hc ha ht ht' hu hz hd h₀
  refine ⟨B, hB, ?_⟩
  intro N _ G _ L _ P T w g hg hle E Z hE hZ K J ĝ gbar Λ s Bp ag Cf θ γ u z f e
    hslope hJ hΛ hs hX
  exact hbound w hg hle hE hZ hslope hJ hΛ hs hX.secondBounds

end CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction
