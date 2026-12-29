module

public import CoreLean.WilsonLoop.Core.TopVertexBounds
public import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand

/-!
# Uniform integrability of the majorant in the top-level split

## Main statements

* `isBigO_topIntegralWeight` bounds the weight of `S-eq:top-integral` by the sum of
  three inverse squares, locally uniformly in the external momentum away from zero.
* `IsUniformInfiniteVolumeIntegrand.of_topIntegralWeight` applies this to a family.

## Implementation notes

Each product pairs the central line with just one of the shifted lines. Their separation
is `d(p)` in both cases. The two shifted lines can therefore coincide.

## References

Supplement `S-eq:top-integral`, `S-prop:top-level` (e), `S-lem:infinite-volume`.
-/

@[expose] public section

open Asymptotics EuclideanSpace Filter Function Set
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {L : Set (EuclideanSpace ℝ ι)}

/-- The degree of the majorant in `S-eq:top-integral` is at most two even at `2p ≡ 0`.
The estimate is uniform on compact sets of `p ≢ 0` in any dimension. -/
theorem isBigO_topIntegralWeight (hL : IsCompact L) (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
    uncurry topIntegralWeight =O[𝓟 (regularPairs {-1, 0, 1} L)]
      fun x ↦ ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (x.1 + k • x.2) ^ (-2 : ℝ) := by
  have h₀ : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ) := by simp
  have hpair := fun (k : ℤ) (hk : k ∈ ({-1, 0, 1} : Finset ℤ))
    (h : ∀ p ∈ L, 0 < momentumDist ((0 - k) • p)) ↦
      isBigO_rpow_neg_mul_rpow_neg_sum h₀ hk (le_refl (2 : ℝ)) le_rfl hL h
  have hp := hpair 1 (by simp) (by simpa [momentumDist_neg] using hL₀)
  have hm := hpair (-1) (by simp) (by simpa using hL₀)
  have h := isBigO_rpow_neg_momentumDist_sum h₀ (le_refl (2 : ℝ)) L
  unfold Function.uncurry topIntegralWeight
  simpa only [topVertexWeight, mul_add, mul_one, zero_smul,
    add_zero, one_smul, neg_smul, sub_eq_add_neg] using (h.add hp).add hm

/-- A uniform `S-eq:top-integral` bound and joint continuity off the singular points give
the hypotheses of `S-lem:infinite-volume` uniformly on any set of momenta away from zero.
Neither the individual estimates nor the uniform one require `2p ≢ 0`. -/
theorem IsUniformInfiniteVolumeIntegrand.of_topIntegralWeight
    {E J : Type*} [NormedAddCommGroup E] {A : Set (EuclideanSpace ℝ ι)}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hA : ∀ p ∈ A, 0 < momentumDist p)
    (hc : ∀ j, ContinuousOn (uncurry (M j)) (torusSymbolRegularSet {-1, 0, 1}))
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ j q p, (q, p) ∈ torusSymbolRegularSet {-1, 0, 1} →
      ‖M j q p‖ ≤ C * topIntegralWeight q p) :
    IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2 A M := by
  have bound (L : Set (EuclideanSpace ℝ ι)) (hL : IsCompact L)
      (hL₀ : ∀ p ∈ L, 0 < momentumDist p) :
      ∃ D, ∀ j, ∀ p ∈ L, ∀ q, (∀ k ∈ ({-1, 0, 1} : Finset ℤ), 0 < momentumDist (q + k • p)) →
        ‖M j q p‖ ≤ D * ∑ k ∈ ({-1, 0, 1} : Finset ℤ), momentumDist (q + k • p) ^ (-2 : ℝ) := by
    obtain ⟨B, hB⟩ := isBigO_principal.1 (isBigO_topIntegralWeight hL hL₀)
    refine ⟨C * B, fun j p hp q hq ↦ (hb j q p ⟨hL₀ p hp, hq⟩).trans ?_⟩
    have hw := hB (q, p) ⟨hp, hq⟩
    rw [uncurry_apply_pair, Real.norm_of_nonneg (topIntegralWeight_nonneg _ _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (momentumDist_nonneg _) _)] at hw
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hC
  constructor
  · intro j
    refine ⟨hc j, fun L hL hL₀ ↦ ?_⟩
    obtain ⟨D, hD⟩ := bound L hL hL₀
    exact ⟨D, fun p hp q _ ↦ hD j p hp q⟩
  · intro L hLA hL
    obtain ⟨D, hD⟩ := bound L hL fun p hp ↦ hA p (hLA hp)
    exact ⟨D, fun j p hp q _ ↦ hD j p hp q⟩

end CoreLean.WilsonLoop
