module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.CubeLineDeriv
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrals over the Brillouin zone which are `O(|ξ|²)`: the inner and the outer region

Supplement `S-prop:bare-polarisation`, Step 3: the integral `∫_{[-π, π]^d} I(ℓ, ξ) d^dℓ` of an
integrand with singularities at the points `ℓ = -kξ`, `k` in a finite set `K ⊆ ℤ` (the source's
`ℓ = 0` and `ℓ = -ξ`, `K = {0, 1}`), is `O(|ξ|²)` as `ξ → 0` when

* in the inner region around `0` of size `2|ξ|` the integrand is bounded by
  `C |ξ|^{s + 2 - d} Σ_{k ∈ K} |ℓ + kξ|^{-s}` with `s < d`: the inner region contributes
  `O(|ξ|²)` by scaling;
* in the outer region the integrand is a remainder bounded by `C |ξ|^{t + 2 - d} |ℓ|^{-t}` with
  `t > d`, which contributes `O(|ξ|²)` since `|ℓ| ≥ 2|ξ|` there, plus a sum of total derivatives
  `∂_μ Φ_μ(ξ, ℓ)` of periodic functions with `|Φ_μ(ξ, ℓ)| ≤ C |ξ|² |ℓ|^{1-d}`, whose integrals are
  boundary terms, bounded by `C |ξ|²` uniformly in the size of the inner region
  (`EuclideanSpace.norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt`).

This is the analytic content of Step 3 of the source, with `d = 4`, `s = 3` and `t = 5`: the
five terms of `I(ℓ, ξ)` (Step 2) in the inner region, `I_quad = O(|ξ|⁴ a⁻⁶)` and
`θ₁(ℓ, ξ) - θ₁(ℓ, 0) = O(|ξ| a⁻⁵)` against `|Ĵ₁| ≤ C|ξ|²` in the outer region, and the total
derivative `θ₁(ℓ, 0)[b̂, Ĵ₁] = Σ C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)`.  The data of such a splitting are bundled
in `QuadraticInfraredSplitting`, and `QuadraticInfraredSplitting.isBigO_infiniteVolumeIntegral`
gives the bound.

## Main definitions

* `QuadraticInfraredSplitting K M`: the splitting of an integrand `M(ℓ, ξ)` at small `ξ` into an
  inner part, an outer remainder and total derivatives, with the bounds of Step 3.

## Main statements

* `QuadraticInfraredSplitting.mono`: a splitting with the singular points `-kξ`, `k ∈ K`, is one
  with the singular points `-kξ`, `k ∈ K'`, for `K ⊆ K'`.
* `QuadraticInfraredSplitting.exists_norm_setIntegral_inner_le`,
  `QuadraticInfraredSplitting.exists_norm_setIntegral_rem_le`,
  `QuadraticInfraredSplitting.norm_setIntegral_potDeriv_le`: the inner part, the remainder and the
  total derivatives contribute `O(|ξ|²)`.
* `QuadraticInfraredSplitting.isBigO_infiniteVolumeIntegral`: the integral of an integrand with
  such a splitting is `O(|ξ|²)` as `ξ → 0`, `ξ ≠ 0`.

## Implementation notes

The inner region is the cube `[-2|ξ|, 2|ξ|]^d` rather than the ball `|ℓ| < 2|ξ|` of the source:
off the small cube the total derivatives integrate to boundary terms on its faces by Fubini and
the fundamental theorem of calculus, without the divergence theorem on the sphere.  The bounds
of the source hold on the whole zone, so the choice of the region changes nothing.  The inner
bounds of the source, `C (a + a')^m a^{-p} a'^{-q}` with `a + a' ≤ C|ξ|`, take the single form
`C |ξ|^{s + 2 - d} (|ℓ|^{-s} + |ℓ + ξ|^{-s})` (`K = {0, 1}`) since `max(a, a') ≥ |ξ|/2` and, on
the inner cube, `a + a' ≤ C|ξ|` (to trade the factors `(a + a')^m` and the regular one of `a^{-p}`,
`a'^{-q}` for powers of `|ξ|`); similarly
`|ξ|⁴ a⁻⁶ ≤ |ξ|³ a⁻⁵ / 2` on the outer region.

The singular points are `ℓ = -kξ` for `k` in a finite set `K` of integers, as in
`IsInfiniteVolumeIntegrand`: the trace formula of a one-loop integrand read off a symmetric vertex
has, besides the source's `ℓ = 0` and `ℓ = -ξ`, the point `ℓ = ξ` of the products in which the
conjugate plane wave acts first (`K = {-1, 0, 1}`).

## References

* Supplement `S-prop:bare-polarisation`, Step 3.
-/

@[expose] public section

open Filter Set Metric Asymptotics MeasureTheory EuclideanSpace
open scoped Topology Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The splitting -/

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A splitting of an integrand at small external momenta which makes its integral
`O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Step 3, in dimension `d = n + 1`): for
`0 < |ξ| ≤ radius`,

* on the inner cube `[-2|ξ|, 2|ξ|]^d`, off the singular points `ℓ = -kξ`, `k ∈ K`,
  `‖M(ℓ, ξ)‖ ≤ C |ξ|^{s + 2 - d} Σ_{k ∈ K} |ℓ + kξ|^{-s}` with `s < d` (`innerExp`);
* on the rest of the Brillouin zone `[-π, π]^d`, `M(ℓ, ξ) = R(ℓ, ξ) + Σ_μ ∂_μ Φ_μ(ξ, ℓ)` with
  `‖R(ℓ, ξ)‖ ≤ C |ξ|^{t + 2 - d} |ℓ|^{-t}`, `t > d` (`outerExp`), and with `Φ_μ(ξ, ·)` periodic of
  period `2π` in the direction `e_μ`, with the partial derivative `∂_μ Φ_μ(ξ, ·)` off the open
  inner cube, integrable there, and `‖Φ_μ(ξ, ℓ)‖ ≤ C |ξ|² |ℓ|^{1-d}` for `|ℓ| ≥ 2|ξ|` in the
  zone.

In the source (`d = 4`, `s = 3`, `t = 5`) the inner bounds are those of the five terms of
`I(ℓ, ξ)` (Step 2), with `K = {0, 1}`, the remainder is
`I_quad + (θ₁(ℓ, ξ) - θ₁(ℓ, 0))[b̂, Ĵ₁]` plus the term of `J₂`, which vanishes, and the total
derivatives are `θ₁(ℓ, 0)[b̂, Ĵ₁] = Σ C_{μν} ∂_{ℓ_μ} Φ_ν(ℓ)` with `|C_{μν}| ≤ C |ξ|²`, absorbed
here into `Φ_μ(ξ, ℓ) = Σ_ν C_{μν}(ξ) Φ_ν(ℓ)`.  The inner region
is a cube rather than the ball of the source (see the implementation notes of the file). -/
structure QuadraticInfraredSplitting (K : Finset ℤ)
    (M : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V) where
  /-- The momenta `0 < |ξ| ≤ radius` at which the splitting holds. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant of the bounds. -/
  const : ℝ
  const_nonneg : 0 ≤ const
  /-- The degree `s` of the singularities in the inner region. -/
  innerExp : ℝ
  innerExp_lt : innerExp < n + 1
  /-- The decay exponent `t` of the remainder in the outer region. -/
  outerExp : ℝ
  lt_outerExp : (n : ℝ) + 1 < outerExp
  /-- The remainder `R(ℓ, ξ)` in the outer region. -/
  rem : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V
  /-- The potentials `Φ_μ(ξ, ℓ)` of the total derivatives in the outer region. -/
  pot : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V
  /-- The partial derivatives `∂_μ Φ_μ(ξ, ℓ)`. -/
  potDeriv : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V
  /-- The integrand is integrable on the Brillouin zone. -/
  integrableOn_cube (ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius → IntegrableOn (M · ξ) (cube (Fin (n + 1)) π)
  /-- The bound in the inner region. -/
  norm_le_inner (ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius → ∀ ℓ ∈ cube (Fin (n + 1)) (2 * ‖ξ‖),
    (∀ k ∈ K, ℓ + k • ξ ≠ 0) →
      ‖M ℓ ξ‖ ≤ const * ‖ξ‖ ^ (innerExp + 1 - n) * ∑ k ∈ K, ‖ℓ + k • ξ‖ ^ (-innerExp)
  /-- In the outer region the integrand is the remainder plus the total derivatives. -/
  eq_outer (ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius →
    ∀ ℓ ∈ cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖),
      M ℓ ξ = rem ℓ ξ + ∑ μ, potDeriv μ ξ ℓ
  /-- The bound of the remainder. -/
  norm_rem_le (ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius →
    ∀ ℓ ∈ cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖),
      ‖rem ℓ ξ‖ ≤ const * ‖ξ‖ ^ (outerExp + 1 - n) * ‖ℓ‖ ^ (-outerExp)
  /-- The potential `Φ_μ(ξ, ·)` is periodic in the direction `e_μ`. -/
  pot_add (μ ξ ℓ) : pot μ ξ (ℓ + (2 * π) • EuclideanSpace.single μ 1) = pot μ ξ ℓ
  /-- `∂_μ Φ_μ(ξ, ·)` is the partial derivative of `Φ_μ(ξ, ·)` off the open inner cube. -/
  hasLineDerivAt_pot (μ ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius → ∀ ℓ ∈ cube (Fin (n + 1)) π,
    (∃ j, 2 * ‖ξ‖ ≤ |ℓ j|) →
      HasLineDerivAt ℝ (pot μ ξ) (potDeriv μ ξ ℓ) ℓ (EuclideanSpace.single μ 1)
  /-- The partial derivatives are integrable in the outer region. -/
  integrableOn_potDeriv (μ ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius →
    IntegrableOn (potDeriv μ ξ) (cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖))
  /-- The bound of the potentials. -/
  norm_pot_le (μ ξ) : 0 < ‖ξ‖ → ‖ξ‖ ≤ radius → ∀ ℓ ∈ cube (Fin (n + 1)) π, 2 * ‖ξ‖ ≤ ‖ℓ‖ →
    ‖pot μ ξ ℓ‖ ≤ const * ‖ξ‖ ^ 2 * ‖ℓ‖ ^ (-(n : ℝ))

namespace QuadraticInfraredSplitting

variable {K K' : Finset ℤ}
  {M : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → V}

/-- **More singular points**: a splitting with the singular points `ℓ = -kξ`, `k ∈ K`, is a
splitting with the singular points `ℓ = -kξ`, `k ∈ K'`, for `K ⊆ K'`. -/
def mono (h : QuadraticInfraredSplitting K M) (hK : K ⊆ K') : QuadraticInfraredSplitting K' M where
  __ := h
  norm_le_inner ξ hξ hξr ℓ hℓ hℓK := by
    refine (h.norm_le_inner ξ hξ hξr ℓ hℓ fun k hk ↦ hℓK k (hK hk)).trans ?_
    have := h.const_nonneg
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hK
      fun _ _ _ ↦ by positivity) (by positivity)

variable [CompleteSpace V] (h : QuadraticInfraredSplitting K M)
include h

omit [CompleteSpace V] in
/-- **The inner region contributes `O(|ξ|²)`** (Supplement `S-prop:bare-polarisation`, Step 3,
"In the inner region"): by scaling,
`∫_{|ℓ| ≤ c|ξ|} |ℓ + kξ|^{-s} ≤ σ ((c + |k|)|ξ|)^{d-s} / (d - s)`
(`setIntegral_closedBall_norm_add_rpow_le`) for each singular point `-kξ`. -/
theorem exists_norm_setIntegral_inner_le :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ‖ξ‖ → ‖ξ‖ ≤ h.radius →
      ‖∫ ℓ in cube (Fin (n + 1)) (2 * ‖ξ‖), M ℓ ξ‖ ≤ C * ‖ξ‖ ^ 2 := by
  set s := h.innerExp
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ
  set c := 2 * √(n + 1 : ℕ)
  have hσ : 0 ≤ σ := measureReal_nonneg
  have hs : s < n + 1 := h.innerExp_lt
  have hd : 0 < -s + (n + 1) := by linarith
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) = n + 1 := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    ring
  have hp : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) < -s := by
    rw [hdim]
    linarith
  refine ⟨h.const * ∑ k ∈ K, σ * ((c + |(k : ℝ)|) ^ (-s + (n + 1)) / (-s + (n + 1))),
    fun ξ hξ hξr ↦ ?_⟩
  set R := c * ‖ξ‖
  have hR : 0 ≤ R := by positivity
  have hint (k : ℤ) : IntegrableOn (fun ℓ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖ℓ + k • ξ‖ ^ (-s))
      (closedBall 0 R) :=
    integrableOn_closedBall_norm_add_rpow volume hp _
  set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun ℓ ↦ h.const * ‖ξ‖ ^ (s + 1 - n) * ∑ k ∈ K, ‖ℓ + k • ξ‖ ^ (-s)
  have hg : IntegrableOn g (closedBall 0 R) :=
    (integrable_finsetSum K fun k _ ↦ hint k).const_mul _
  -- the cube lies in the ball of radius `2 √d |ξ|`
  have hcube : cube (Fin (n + 1)) (2 * ‖ξ‖) ⊆ closedBall 0 R := by
    refine cube_subset_closedBall.trans (closedBall_subset_closedBall ?_)
    rw [Fintype.card_fin]
    exact (mul_right_comm _ _ _).le
  -- the bound holds off the singular points `ℓ = -kξ`
  have hae : ∀ᵐ ℓ ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ k ∈ K, ℓ + k • ξ ≠ 0 := by
    refine (ae_ball_iff K.countable_toSet).2 fun k _ ↦ ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := volume) (-(k • ξ)))] with ℓ hℓ
    exact fun h₀ ↦ hℓ (eq_neg_of_add_eq_zero_left h₀)
  have hle := norm_integral_le_of_norm_le (hg.mono_set hcube) (by
    filter_upwards [ae_restrict_mem measurableSet_cube, ae_restrict_of_ae hae] with ℓ hℓ hℓ'
    exact h.norm_le_inner ξ hξ hξr ℓ hℓ hℓ')
  refine hle.trans ((setIntegral_mono_set hg (.of_forall fun ℓ ↦ by
    have := h.const_nonneg
    dsimp only [g]
    positivity) (.of_forall fun _ hℓ ↦ hcube hℓ)).trans ?_)
  -- each singular point contributes `σ ((c + |k|)|ξ|)^{d-s} / (d - s)`
  have hk (k : ℤ) : ∫ ℓ in closedBall 0 R, ‖ℓ + k • ξ‖ ^ (-s) ≤
      σ * ((c + |(k : ℝ)|) ^ (-s + (n + 1)) / (-s + (n + 1))) * ‖ξ‖ ^ (-s + (n + 1)) := by
    have := setIntegral_closedBall_norm_add_rpow_le (volume : Measure (EuclideanSpace ℝ
      (Fin (n + 1)))) hp hR (k • ξ)
    rw [hdim, norm_zsmul ℝ, Real.norm_eq_abs, show R + |(k : ℝ)| * ‖ξ‖ = (c + |(k : ℝ)|) * ‖ξ‖
      by ring, Real.mul_rpow (by positivity) hξ.le] at this
    exact this.trans_eq (by ring)
  have hξs : ‖ξ‖ ^ (s + 1 - n) * ‖ξ‖ ^ (-s + (n + 1)) = ‖ξ‖ ^ 2 := by
    rw [← Real.rpow_add hξ]
    norm_num [show s + 1 - n + (-s + (n + 1)) = 2 by ring]
  have hc := h.const_nonneg
  simp only [g]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hint k]
  calc h.const * ‖ξ‖ ^ (s + 1 - n) * ∑ k ∈ K, ∫ ℓ in closedBall 0 R, ‖ℓ + k • ξ‖ ^ (-s)
      ≤ h.const * ‖ξ‖ ^ (s + 1 - n) * ∑ k ∈ K,
          σ * ((c + |(k : ℝ)|) ^ (-s + (n + 1)) / (-s + (n + 1))) * ‖ξ‖ ^ (-s + (n + 1)) := by
        gcongr with k
        exact hk k
    _ = h.const * (∑ k ∈ K, σ * ((c + |(k : ℝ)|) ^ (-s + (n + 1)) / (-s + (n + 1)))) *
          (‖ξ‖ ^ (s + 1 - n) * ‖ξ‖ ^ (-s + (n + 1))) := by
        rw [← Finset.sum_mul]
        ring
    _ = _ := by rw [hξs]

omit [CompleteSpace V] in
/-- **The remainder of the outer region contributes `O(|ξ|²)`** (Supplement
`S-prop:bare-polarisation`, Step 3, "In the outer region"): `|ℓ| > 2|ξ|` there, and
`∫_{|ℓ| > r} |ℓ|^{-t} = σ r^{d-t} / (t - d)` (`setIntegral_preimage_norm_Ioi_rpow`). -/
theorem exists_norm_setIntegral_rem_le :
    ∃ C, ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), 0 < ‖ξ‖ → ‖ξ‖ ≤ h.radius →
      ‖∫ ℓ in cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖), h.rem ℓ ξ‖ ≤
        C * ‖ξ‖ ^ 2 := by
  set t := h.outerExp
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ
  have hσ : 0 ≤ σ := measureReal_nonneg
  have ht : (n : ℝ) + 1 < t := h.lt_outerExp
  refine ⟨h.const * (σ * (2 ^ (-t + (n + 1)) / (t - (n + 1)))), fun ξ hξ hξr ↦ ?_⟩
  set O := cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖)
  have hO : MeasurableSet O := measurableSet_cube.diff measurableSet_cube
  have hr : 0 < 2 * ‖ξ‖ := by positivity
  -- the outer region lies outside the ball of radius `2|ξ|`
  have hOI : O ⊆ norm ⁻¹' Ioi (2 * ‖ξ‖) := by
    rintro ℓ ⟨-, hℓ⟩
    obtain ⟨j, hj⟩ : ∃ j, 2 * ‖ξ‖ < |ℓ j| := by
      by_contra hc
      exact hℓ fun j ↦ not_lt.1 fun hj ↦ hc ⟨j, hj⟩
    exact hj.trans_le (PiLp.norm_apply_le ℓ j)
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ) = n + 1 := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    ring
  have hint : IntegrableOn (fun ℓ : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖ℓ‖ ^ (-t))
      (norm ⁻¹' Ioi (2 * ‖ξ‖)) :=
    integrableOn_preimage_norm_Ioi_rpow volume hr (by rw [hdim]; linarith)
  have hle := norm_integral_le_of_norm_le ((hint.mono_set hOI).const_mul
      (h.const * ‖ξ‖ ^ (t + 1 - n)))
    ((ae_restrict_iff' hO).2 (.of_forall (h.norm_rem_le ξ hξ hξr)))
  refine hle.trans ?_
  rw [integral_const_mul]
  have hI : ∫ ℓ in O, ‖ℓ‖ ^ (-t) ≤ σ * (-(2 * ‖ξ‖) ^ (-t + (n + 1)) / (-t + (n + 1))) := by
    have := setIntegral_preimage_norm_Ioi_rpow (volume : Measure (EuclideanSpace ℝ
      (Fin (n + 1)))) hr (p := -t) (by rw [hdim]; linarith)
    rw [hdim] at this
    rw [← this]
    exact setIntegral_mono_set hint (.of_forall fun _ ↦ by positivity)
      (.of_forall fun _ hℓ ↦ hOI hℓ)
  have hξ2 : ‖ξ‖ ^ (t + 1 - n) * (2 * ‖ξ‖) ^ (-t + (n + 1)) = 2 ^ (-t + (n + 1)) * ‖ξ‖ ^ 2 := by
    rw [Real.mul_rpow zero_le_two hξ.le, mul_left_comm, ← Real.rpow_add hξ]
    norm_num [show t + 1 - n + (-t + (n + 1)) = 2 by ring]
  have hc := h.const_nonneg
  calc h.const * ‖ξ‖ ^ (t + 1 - n) * ∫ ℓ in O, ‖ℓ‖ ^ (-t)
      ≤ h.const * ‖ξ‖ ^ (t + 1 - n) * (σ * (-(2 * ‖ξ‖) ^ (-t + (n + 1)) / (-t + (n + 1)))) := by
        gcongr
    _ = h.const * σ * (‖ξ‖ ^ (t + 1 - n) * (2 * ‖ξ‖) ^ (-t + (n + 1))) / (t - (n + 1)) := by
        rw [show -t + (n + 1) = -(t - (n + 1)) by ring, neg_div_neg_eq]
        ring
    _ = h.const * (σ * (2 ^ (-t + (n + 1)) / (t - (n + 1)))) * ‖ξ‖ ^ 2 := by
        rw [hξ2]
        ring

/-- **The total derivatives of the outer region contribute `O(|ξ|²)`** (Supplement
`S-prop:bare-polarisation`, Step 3: "the faces of `[-π, π]^4` cancel by periodicity, so that
`|∫_{a ≥ 2|ξ|} ∂_{ℓ_μ} Φ_ν| = |∫_{a = 2|ξ|} Φ_ν ω_μ dσ| ≤ C`"): the integral of `∂_μ Φ_μ(ξ, ·)`
off the inner cube is a boundary term on its faces
(`EuclideanSpace.norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt`), at most
`2^{d+1} C |ξ|²`, uniformly in the size `2|ξ|` of the cube. -/
theorem norm_setIntegral_potDeriv_le (μ : Fin (n + 1)) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : 0 < ‖ξ‖) (hξr : ‖ξ‖ ≤ h.radius) (hξπ : 2 * ‖ξ‖ ≤ π) :
    ‖∫ ℓ in cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖), h.potDeriv μ ξ ℓ‖ ≤
      2 ^ (n + 1) * h.const * ‖ξ‖ ^ 2 := by
  have hr : 0 < 2 * ‖ξ‖ := by positivity
  have hB : ∀ ℓ ∈ cube (Fin (n + 1)) (2 * ‖ξ‖), |ℓ μ| = 2 * ‖ξ‖ →
      ‖h.pot μ ξ ℓ‖ ≤ h.const * ‖ξ‖ ^ 2 * (2 * ‖ξ‖) ^ (-(n : ℝ)) := by
    intro ℓ hℓc hℓ
    have hℓ' : 2 * ‖ξ‖ ≤ ‖ℓ‖ := hℓ ▸ PiLp.norm_apply_le ℓ μ
    refine (h.norm_pot_le μ ξ hξ hξr ℓ (fun j ↦ (hℓc j).trans hξπ) hℓ').trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hℓ'
      (neg_nonpos.2 n.cast_nonneg)) (by have := h.const_nonneg; positivity)
  refine (norm_setIntegral_cube_diff_cube_le_of_hasLineDerivAt μ hr.le hξπ
    (fun ℓ _ _ ↦ h.pot_add μ ξ ℓ)
    (h.hasLineDerivAt_pot μ ξ hξ hξr) (h.integrableOn_potDeriv μ ξ hξ hξr) hB).trans_eq ?_
  have h2 : (2 * ‖ξ‖) ^ (-(n : ℝ)) * (2 * (2 * ‖ξ‖)) ^ n = 2 ^ n := by
    rw [mul_pow, mul_comm, mul_assoc, Real.rpow_neg hr.le, Real.rpow_natCast,
      mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), mul_one]
  calc 2 * (h.const * ‖ξ‖ ^ 2 * (2 * ‖ξ‖) ^ (-(n : ℝ))) * (2 * (2 * ‖ξ‖)) ^ n
      = 2 * h.const * ‖ξ‖ ^ 2 * ((2 * ‖ξ‖) ^ (-(n : ℝ)) * (2 * (2 * ‖ξ‖)) ^ n) := by ring
    _ = 2 ^ (n + 1) * h.const * ‖ξ‖ ^ 2 := by rw [h2]; ring

/-- **The integral of an integrand with a splitting is `O(|ξ|²)`** (Supplement
`S-prop:bare-polarisation`, Step 3: "So `Ψ_0 - Ψ_F = O(|ξ|²)` for `|ξ| ≤ ξ_0`"): the Brillouin
zone is the inner cube and the outer region, and each of the inner part, the remainder and the
total derivatives contributes `O(|ξ|²)`. -/
theorem isBigO_infiniteVolumeIntegral :
    (fun ξ ↦ infiniteVolumeIntegral M ξ) =O[𝓝[≠] 0] fun ξ ↦ ‖ξ‖ ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := h.exists_norm_setIntegral_inner_le
  obtain ⟨C₂, hC₂⟩ := h.exists_norm_setIntegral_rem_le
  set C₃ := 2 ^ (n + 1) * h.const
  set ρ := min h.radius (π / 2)
  have hρ : 0 < ρ := lt_min h.radius_pos (by positivity)
  have hev : ∀ᶠ ξ in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin (n + 1))), 0 < ‖ξ‖ ∧ ‖ξ‖ ≤ ρ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds 0 hρ)]
      with ξ h₁ h₂
    exact ⟨norm_pos_iff.2 h₁, mem_closedBall_zero_iff.1 h₂⟩
  refine .of_bound (((2 * π) ^ (n + 1))⁻¹ * (C₁ + C₂ + (n + 1) * C₃)) ?_
  filter_upwards [hev] with ξ ⟨hξ, hξρ⟩
  have hξr : ‖ξ‖ ≤ h.radius := hξρ.trans (min_le_left _ _)
  have hξπ : 2 * ‖ξ‖ ≤ π := by linarith [min_le_right h.radius (π / 2)]
  set O := cube (Fin (n + 1)) π \ cube (Fin (n + 1)) (2 * ‖ξ‖)
  have hO : MeasurableSet O := measurableSet_cube.diff measurableSet_cube
  have hM := h.integrableOn_cube ξ hξ hξr
  -- the Brillouin zone is the inner cube and the outer region
  have hsplit := integral_inter_add_sdiff (measurableSet_cube (a := 2 * ‖ξ‖)) hM
  have hsub : cube (Fin (n + 1)) (2 * ‖ξ‖) ⊆ cube (Fin (n + 1)) π :=
    fun ℓ hℓ j ↦ (hℓ j).trans hξπ
  rw [inter_eq_right.2 hsub] at hsplit
  -- in the outer region, `M` is the remainder plus the total derivatives
  have hD (μ : Fin (n + 1)) := h.integrableOn_potDeriv μ ξ hξ hξr
  have hrem : IntegrableOn (h.rem · ξ) O :=
    ((hM.mono_set sdiff_subset).sub (integrable_finsetSum Finset.univ fun μ _ ↦ hD μ)).congr_fun
      (fun ℓ hℓ ↦ by
        simp only [Pi.sub_apply, h.eq_outer ξ hξ hξr ℓ hℓ, add_sub_cancel_right])
      hO
  have hout : ∫ ℓ in O, M ℓ ξ = (∫ ℓ in O, h.rem ℓ ξ) + ∑ μ, ∫ ℓ in O, h.potDeriv μ ξ ℓ := by
    rw [setIntegral_congr_fun hO (h.eq_outer ξ hξ hξr), integral_add hrem
      (integrable_finsetSum Finset.univ fun μ _ ↦ hD μ), integral_finsetSum _ fun μ _ ↦ hD μ]
  have hsum : ‖∑ μ, ∫ ℓ in O, h.potDeriv μ ξ ℓ‖ ≤ (n + 1) * C₃ * ‖ξ‖ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun μ _ ↦ h.norm_setIntegral_potDeriv_le μ hξ hξr hξπ).trans ?_
    simp [C₃, mul_assoc]
  rw [infiniteVolumeIntegral, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ 2 * π), Fintype.card_fin, ← hsplit, hout, norm_pow, norm_norm,
    mul_assoc]
  gcongr
  calc ‖(∫ ℓ in cube (Fin (n + 1)) (2 * ‖ξ‖), M ℓ ξ) +
        ((∫ ℓ in O, h.rem ℓ ξ) + ∑ μ, ∫ ℓ in O, h.potDeriv μ ξ ℓ)‖
      ≤ ‖∫ ℓ in cube (Fin (n + 1)) (2 * ‖ξ‖), M ℓ ξ‖ +
          (‖∫ ℓ in O, h.rem ℓ ξ‖ + ‖∑ μ, ∫ ℓ in O, h.potDeriv μ ξ ℓ‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ C₁ * ‖ξ‖ ^ 2 + (C₂ * ‖ξ‖ ^ 2 + (n + 1) * C₃ * ‖ξ‖ ^ 2) := by
        gcongr
        exacts [hC₁ ξ hξ hξr, hC₂ ξ hξ hξr]
    _ = (C₁ + C₂ + (n + 1) * C₃) * ‖ξ‖ ^ 2 := by ring

end QuadraticInfraredSplitting

end CoreLean.WilsonLoop
