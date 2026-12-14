import CoreLean.WilsonLoop.Core.InfiniteVolume

/-!
# Families of integrands of the infinite-volume limit with uniform bounds

The integrals `∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι` of `S-lem:infinite-volume` are bounded by the
bound on the integrand alone: if `‖𝓜(p', p)‖ ≤ C Σ_{k ∈ K} d(p' + kp)^{-s}` off the singular
points, then the integral has the norm at most `C #K (2π)^{-#ι} ∫_{[-π, π]^ι} |q|^{-s} dq`, a bound
which does not depend on `p`, since by the periodicity of `d` the integral of `d(p' + kp)^{-s}`
over the Brillouin zone is that of `|q|^{-s}` (`norm_infiniteVolumeIntegral_le`).

So the integrals of a family of integrands are bounded uniformly in the family and in `p ∈ L` once
the constants `C_L` of the bounds are (`IsUniformInfiniteVolumeIntegrand`,
`IsUniformInfiniteVolumeIntegrand.exists_norm_infiniteVolumeIntegral_le`).  This is the last step
of the proof of `S-prop:top-level` (e): "the constants `C` of (b)–(d) do not depend on `p₀`" nor on
`k`, and `‖Π_{F_k}(p₀)‖` "is at most the integral of `S-eq:top-integral` over `[-π, π]^4` …, which
is finite and independent of `k`".  The uniform bounds are asked on the compact subsets of a set
`A` of admissible momenta, `{p | p ≢ 0, 2p ≢ 0}` in the source.

A momentum given by its coordinates is not a period, `p ≢ 0` modulo `2π`, exactly when
`d(p) > 0` (`momentumDist_toLp_pos_iff`).

## Main definitions

* `IsUniformInfiniteVolumeIntegrand K s A M`: a family of integrands of `S-lem:infinite-volume`
  whose bounds are uniform in the family on the compact subsets of `A`.

## Main statements

* `norm_infiniteVolumeIntegral_le`: the integral is bounded by the bound of the integrand,
  uniformly in `p`.
* `IsUniformInfiniteVolumeIntegrand.exists_norm_infiniteVolumeIntegral_le`: the integrals of a
  uniform family are bounded uniformly in the family and on the compact subsets of `A`.
* `momentumDist_toLp_pos_iff`: `d(p) > 0` iff `p ≢ 0` modulo `2π`.

## References

* Supplement `S-lem:infinite-volume`, `S-prop:top-level` (e).
-/

open Set MeasureTheory EuclideanSpace
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Finset ℤ} {s : ℝ}

/-- **The integral of an integrand of `S-lem:infinite-volume` is bounded by its bound**, uniformly
in the external momentum: if `‖𝓜(p', p)‖ ≤ C Σ_{k ∈ K} d(p' + kp)^{-s}` for the `p'` of the
Brillouin zone off the singular points, `s < #ι`, then
`‖∫_{[-π, π]^ι} 𝓜(p', p) dp' / (2π)^#ι‖ ≤ C #K (2π)^{-#ι} ∫_{[-π, π]^ι} |q|^{-s} dq`, since the
integral of `d(p' + kp)^{-s}` over the Brillouin zone is that of `|q|^{-s}`
(`setIntegral_cube_comp_momentumDist_add`). -/
theorem norm_infiniteVolumeIntegral_le [Nonempty ι] (hs : s < Fintype.card ι)
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} {p : EuclideanSpace ℝ ι} {C : ℝ}
    (hb : ∀ q ∈ cube ι π, (∀ k ∈ K, 0 < momentumDist (q + k • p)) →
      ‖M q p‖ ≤ C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s)) :
    ‖infiniteVolumeIntegral M p‖ ≤
      C * K.card * (((2 * π) ^ Fintype.card ι)⁻¹ * ∫ q in cube ι π, ‖q‖ ^ (-s)) := by
  have hint : IntegrableOn (fun q ↦ C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s)) (cube ι π) :=
    ((locallyIntegrable_sum_rpow_neg_momentumDist_add hs K (· • p)).integrableOn_isCompact
      isCompact_cube).const_mul C
  have hle : ‖∫ q in cube ι π, M q p‖ ≤
      ∫ q in cube ι π, C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_cube,
      ae_restrict_of_ae (ae_momentumDist_add_zsmul_pos K p)] with q hq hqK
    exact hb q hq hqK
  have heq : ∫ q in cube ι π, C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s) =
      C * K.card * ∫ q in cube ι π, ‖q‖ ^ (-s) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦
      (locallyIntegrable_rpow_neg_momentumDist_add hs (k • p)).integrableOn_isCompact
        isCompact_cube]
    simp only [setIntegral_cube_comp_momentumDist_add (fun r : ℝ ↦ r ^ (-s)),
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [infiniteVolumeIntegral, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * π)]
  calc ((2 * π) ^ Fintype.card ι)⁻¹ * ‖∫ q in cube ι π, M q p‖
      ≤ ((2 * π) ^ Fintype.card ι)⁻¹ * (C * K.card * ∫ q in cube ι π, ‖q‖ ^ (-s)) :=
        mul_le_mul_of_nonneg_left (hle.trans heq.le) (by positivity)
    _ = _ := by ring

variable (K s) in
/-- **A family of integrands of `S-lem:infinite-volume` with uniform bounds** (Supplement
`S-prop:top-level` (e): "the constants `C` of (b)–(d) do not depend on `p₀`", nor on `k`): each
`𝓜_j` has singularities of degree at most `s` at the points `p' ≡ -kp`, `k ∈ K`
(`IsInfiniteVolumeIntegrand`), and on every compact set `L` of admissible momenta `p ∈ A` the
bound `‖𝓜_j(p', p)‖ ≤ C_L Σ_{k ∈ K} d(p' + kp)^{-s}` holds with one constant for all `j`.  The
admissible momenta are a parameter: in the source they are those with `p ≢ 0`, `2p ≢ 0`. -/
structure IsUniformInfiniteVolumeIntegrand (A : Set (EuclideanSpace ℝ ι)) {J : Type*}
    (M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- Each member is an integrand of `S-lem:infinite-volume`. -/
  isInfiniteVolumeIntegrand (j : J) : IsInfiniteVolumeIntegrand K s (M j)
  /-- The bounds are uniform in the family on the compact sets of admissible momenta. -/
  exists_norm_le : ∀ L ⊆ A, IsCompact L → ∃ C, ∀ j, ∀ p ∈ L, ∀ q ∈ cube ι π,
    (∀ k ∈ K, 0 < momentumDist (q + k • p)) →
      ‖M j q p‖ ≤ C * ∑ k ∈ K, momentumDist (q + k • p) ^ (-s)

/-- **The integrals of a uniform family are bounded uniformly** in the family and on every compact
set of admissible momenta (`norm_infiniteVolumeIntegral_le`; Supplement `S-prop:top-level` (e)). -/
theorem IsUniformInfiniteVolumeIntegrand.exists_norm_infiniteVolumeIntegral_le [Nonempty ι]
    {A : Set (EuclideanSpace ℝ ι)} {J : Type*}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : IsUniformInfiniteVolumeIntegrand K s A M) (hs : s < Fintype.card ι)
    {L : Set (EuclideanSpace ℝ ι)} (hLA : L ⊆ A) (hL : IsCompact L) :
    ∃ C, ∀ j, ∀ p ∈ L, ‖infiniteVolumeIntegral (M j) p‖ ≤ C := by
  obtain ⟨C, hC⟩ := hM.exists_norm_le L hLA hL
  exact ⟨_, fun j p hp ↦ norm_infiniteVolumeIntegral_le hs (hC j p hp)⟩

/-! ### Momenta which are not periods -/

/-- **`d(p) > 0` iff `p ≢ 0` modulo `2π`**, for a momentum given by its coordinates. -/
theorem momentumDist_toLp_pos_iff {p : ι → ℝ} :
    0 < momentumDist (WithLp.toLp 2 p) ↔ (fun i ↦ (p i : Real.Angle)) ≠ 0 := by
  rw [momentumDist_pos_iff, not_iff_not, mem_cubicLattice, funext_iff]
  simp only [Pi.zero_apply, Real.Angle.coe_eq_zero_iff, zsmul_eq_mul]

end CoreLean.WilsonLoop
