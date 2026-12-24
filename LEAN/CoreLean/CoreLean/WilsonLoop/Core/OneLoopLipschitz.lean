module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import CoreLean.WilsonLoop.Core.InfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.SphereMoments

@[expose] public section

/-!
# The one-loop Lipschitz bound

A one-loop integrand of the Balaban supplement is a function `f(q, p)` of the loop momentum `q`
and the external momentum `p`, a product of singular factors of the degrees `a` at `q` and `b` at
`q + p` and of regular factors:
`|f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b}` and
`|∂_p f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b} (1 + d(q + p)^{-1})`,
with `d` the distance to the lattice `2π ℤ^d` (`CoreLean.WilsonLoop.momentumDist`).
`lem:one-loop-lipschitz` of the supplement bounds the one-loop integral
`I(p) = ∫_{[-π, π]^d} f(q, p) dq` and its increment `I(p) - I(0)` when `a + b ≤ d - 2`.

## Main definitions

* `CoreLean.WilsonLoop.IsOneLoopIntegrand a b M f`: the hypotheses `eq:lipschitz-hypotheses` of
  the supplement on `f`, with the measurability in `q`.
* `CoreLean.WilsonLoop.oneLoopConst ι`: the constant `C_I = |S^{d-1}| (2R)^d (R + 5)`,
  `R = π √d`, `d = #ι`; for `d = 4` it is `2π² (4π)⁴ (2π + 5)` (`oneLoopConst_fin_four`).

## Main statements

For `h : IsOneLoopIntegrand a b M f`, `a, b ≥ 0`:

* `IsOneLoopIntegrand.integrableOn`: `q ↦ f(q, p)` is integrable on the Brillouin zone when
  `a + b < d`.
* `IsOneLoopIntegrand.norm_integral_le`: `|I(p)| ≤ C_I M` for all `p`, when `a + b ≤ d - 2`.
* `IsOneLoopIntegrand.norm_integral_sub_integral_le`: `|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π`,
  when `a + b ≤ d - 2`.
* `IsOneLoopIntegrand.norm_integral_sum_le`,
  `IsOneLoopIntegrand.norm_integral_sum_sub_integral_sum_le`: for a sum of such functions
  `f_j`, with `(a_j, b_j, M_j)` varying, the bounds hold with `C_I ∑_j M_j`; with the same `M`
  for the `n` terms this is `n C_I M` (`norm_integral_sum_le_card`,
  `norm_integral_sum_sub_integral_sum_le_card`).
* `IsOneLoopIntegrand.norm_le_add`: `|f(q, p)| ≤ M (d(q)^{-(a + b)} + d(q + p)^{-(a + b)})`.
* `IsOneLoopIntegrand.isInfiniteVolumeIntegrand`: a one-loop integrand which is jointly
  continuous off its singular points is an integrand of `S-lem:infinite-volume`
  (`CoreLean.WilsonLoop.IsInfiniteVolumeIntegrand`) with the singular points `{0, -p}` and the
  degree `max(a, b)`, as Step 2 of `prop:one-loop-window` uses it for the integrands of
  `prop:current-terms`.

## Implementation notes

* **Generality.**  The supplement has `d = 4` and `a + b ≤ 2`; here the dimension is the
  cardinality of any finite type `ι` and the condition is `a + b ≤ d - 2`.  The values of `f`
  are in any real normed space.  The supplement asks `f` to be `2π`-periodic in `q` and
  continuously differentiable in `p`; the proof uses neither the periodicity (only the values of
  `f(q, p)` for `q` in the Brillouin zone enter `I`) nor the continuity of the derivative, and they
  are not assumed.
* **Measurability.**  The supplement leaves the measurability of `q ↦ f(q, p)` implicit; it is a
  field of `IsOneLoopIntegrand`.  The integrability is proved.
* **The constant.**  `C_I` is explicit and depends on the dimension only.

## References

* Balaban supplement, `lem:one-loop-lipschitz`, `eq:lipschitz-hypotheses`,
  `lem:infinite-volume` and `prop:one-loop-window`.
-/

open Set Metric MeasureTheory EuclideanSpace Module
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The hypotheses `eq:lipschitz-hypotheses` on a one-loop integrand** `f(q, p)`
(Balaban supplement, `lem:one-loop-lipschitz`): for `q` in the Brillouin zone `[-π, π]^ι` and
`p` with `d(q) > 0` and `d(q + p) > 0`, `f(q, ·)` is differentiable at `p`,
`|f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b}` and
`|∂_p f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b} (1 + d(q + p)^{-1})`; and `q ↦ f(q, p)` is
almost everywhere strongly measurable on the Brillouin zone, which the supplement leaves
implicit. -/
structure IsOneLoopIntegrand (a b M : ℝ) (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F) :
    Prop where
  /-- `q ↦ f(q, p)` is almost everywhere strongly measurable on the Brillouin zone. -/
  aestronglyMeasurable : ∀ p, AEStronglyMeasurable (fun q ↦ f q p) (volume.restrict (cube ι π))
  /-- `f(q, ·)` is differentiable where `d(q) > 0` and `d(q + p) > 0`. -/
  differentiableAt : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) →
    DifferentiableAt ℝ (f q) p
  /-- `|f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b}`. -/
  norm_le : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) →
    ‖f q p‖ ≤ M * momentumDist q ^ (-a) * momentumDist (q + p) ^ (-b)
  /-- `|∂_p f(q, p)| ≤ M d(q)^{-a} d(q + p)^{-b} (1 + d(q + p)^{-1})`. -/
  norm_fderiv_le : ∀ q ∈ cube ι π, ∀ p, 0 < momentumDist q → 0 < momentumDist (q + p) →
    ‖fderiv ℝ (f q) p‖ ≤
      M * momentumDist q ^ (-a) * momentumDist (q + p) ^ (-b) * (1 + (momentumDist (q + p))⁻¹)

variable (ι) in
/-- **The constant `C_I` of the one-loop Lipschitz bound** (Balaban supplement,
`lem:one-loop-lipschitz`): `C_I = |S^{d-1}| (2R)^d (R + 5)` with `d = #ι` and `R = π √d` the
radius of a ball containing the Brillouin zone `[-π, π]^ι`.  It depends on the dimension only. -/
def oneLoopConst : ℝ :=
  (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
    (2 * (π * √(Fintype.card ι))) ^ Fintype.card ι * (π * √(Fintype.card ι) + 5)

theorem oneLoopConst_nonneg : 0 ≤ oneLoopConst ι := by
  unfold oneLoopConst
  positivity

/-- In dimension `4`, `C_I = 2π² (4π)⁴ (2π + 5)`: the area of `S³` is `2π²`, and the Brillouin
zone `[-π, π]⁴` lies in the ball of radius `R = 2π`. -/
theorem oneLoopConst_fin_four : oneLoopConst (Fin 4) = 2 * π ^ 2 * (4 * π) ^ 4 * (2 * π + 5) := by
  have h4 : √((Fintype.card (Fin 4) : ℕ) : ℝ) = 2 := by
    rw [Fintype.card_fin, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [oneLoopConst, InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four (by simp), h4,
    Fintype.card_fin]
  ring

/-! ### Inequalities between powers -/

/-- `x^{-a} y^{-b} ≤ min(x, y)^{-(a + b)}` for `x, y > 0` and `a, b ≥ 0`. -/
private theorem rpow_neg_mul_rpow_neg_le {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 ≤ a)
    (hb : 0 ≤ b) : x ^ (-a) * y ^ (-b) ≤ min x y ^ (-(a + b)) := by
  rw [neg_add, Real.rpow_add (lt_min hx hy)]
  exact mul_le_mul
    (Real.rpow_le_rpow_of_nonpos (lt_min hx hy) (min_le_left x y) (neg_nonpos.2 ha))
    (Real.rpow_le_rpow_of_nonpos (lt_min hx hy) (min_le_right x y) (neg_nonpos.2 hb))
    (Real.rpow_nonneg hy.le _) (Real.rpow_nonneg (lt_min hx hy).le _)

/-- `x^{-a} (x/2)^{-b} (1 + (x/2)^{-1}) ≤ 2^b (R + 2) x^{-(a + b + 1)}` for `0 < x ≤ R`. -/
private theorem rpow_neg_mul_rpow_neg_half_le {x a b R : ℝ} (hx : 0 < x) (hxR : x ≤ R) :
    x ^ (-a) * (x / 2) ^ (-b) * (1 + (x / 2)⁻¹) ≤ 2 ^ b * (R + 2) * x ^ (-(a + b + 1)) := by
  have e₁ : (x / 2) ^ (-b) = x ^ (-b) * 2 ^ b := by
    rw [Real.div_rpow hx.le zero_le_two, Real.rpow_neg zero_le_two b, div_inv_eq_mul]
  have e₂ : x ^ (-(a + b + 1)) = x ^ (-a) * x ^ (-b) * x⁻¹ := by
    rw [show -(a + b + 1) = -a + -b + -1 by ring, Real.rpow_add hx, Real.rpow_add hx,
      Real.rpow_neg_one]
  have e₃ : 1 + (x / 2)⁻¹ = (x + 2) * x⁻¹ := by
    field_simp
  rw [e₁, e₂, e₃]
  have h₀ : 0 ≤ x ^ (-a) * x ^ (-b) * 2 ^ b * x⁻¹ := by positivity
  calc x ^ (-a) * (x ^ (-b) * 2 ^ b) * ((x + 2) * x⁻¹)
      = x ^ (-a) * x ^ (-b) * 2 ^ b * x⁻¹ * (x + 2) := by ring
    _ ≤ x ^ (-a) * x ^ (-b) * 2 ^ b * x⁻¹ * (R + 2) := by gcongr
    _ = 2 ^ b * (R + 2) * (x ^ (-a) * x ^ (-b) * x⁻¹) := by ring

/-- `R^{D - s} / (D - s) ≤ R^D / 2` for `R ≥ 1` and `0 ≤ s ≤ D - 2`. -/
private theorem rpow_sub_div_le {R D s : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) (hsD : s ≤ D - 2) :
    R ^ (D - s) / (D - s) ≤ R ^ D / 2 := by
  have h₁ : R ^ (D - s) ≤ R ^ D := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h₀ : 0 ≤ R ^ D := Real.rpow_nonneg (by linarith) _
  calc R ^ (D - s) / (D - s) ≤ R ^ D / (D - s) := by gcongr; linarith
    _ ≤ R ^ D / 2 := by gcongr; linarith

/-- `R^{D - (s + 1)} / (D - (s + 1)) ≤ R^D` for `R ≥ 1` and `0 ≤ s ≤ D - 2`. -/
private theorem rpow_sub_one_div_le {R D s : ℝ} (hR : 1 ≤ R) (hs : 0 ≤ s) (hsD : s ≤ D - 2) :
    R ^ (D - (s + 1)) / (D - (s + 1)) ≤ R ^ D := by
  have h₁ : R ^ (D - (s + 1)) ≤ R ^ D := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h₀ : 0 ≤ R ^ (D - (s + 1)) := Real.rpow_nonneg (by linarith) _
  exact (div_le_self h₀ (by linarith)).trans h₁

/-- `x^{D - s} / (D - s) ≤ x R^D / 2` for `0 < x ≤ R`, `R ≥ 1` and `0 ≤ s ≤ D - 2`. -/
private theorem rpow_sub_div_le_mul {x R D s : ℝ} (hx : 0 < x) (hxR : x ≤ R) (hR : 1 ≤ R)
    (hs : 0 ≤ s) (hsD : s ≤ D - 2) : x ^ (D - s) / (D - s) ≤ x * R ^ D / 2 := by
  have h₁ : x ^ (D - s) = x * x ^ (D - s - 1) := by
    rw [Real.rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne']
  have h₂ : x ^ (D - s - 1) ≤ R ^ D :=
    (Real.rpow_le_rpow hx.le hxR (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
  have h₀ : 0 ≤ x * R ^ D := mul_nonneg hx.le (Real.rpow_nonneg (by linarith) _)
  calc x ^ (D - s) / (D - s) ≤ x * R ^ D / (D - s) := by
        rw [h₁]
        gcongr
        linarith
    _ ≤ x * R ^ D / 2 := by gcongr; linarith

/-! ### The integrals of the truncated powers of the norm over the Brillouin zone -/

section Integrals

variable [Nonempty ι]

omit [Nonempty ι] in
/-- The power `|q|^{-s}` cut off at `|q| ≤ ϱ`, as a function of `q`. -/
private theorem indicator_Iic_rpow_norm (s ϱ : ℝ) :
    (fun q : EuclideanSpace ℝ ι ↦ (Iic ϱ).indicator (fun r : ℝ ↦ r ^ (-s)) ‖q‖) =
      (closedBall 0 ϱ).indicator fun q ↦ ‖q‖ ^ (-s) := by
  funext q
  by_cases hq : ‖q‖ ≤ ϱ
  · rw [indicator_of_mem (mem_Iic.2 hq), indicator_of_mem (mem_closedBall_zero_iff.2 hq)]
  · rw [indicator_of_notMem (by simpa using hq),
      indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hq)]

omit [Nonempty ι] in
/-- The power `|q|^{-s}` cut off at `|q| ≤ ϱ` is integrable, for `s < d`. -/
private theorem integrable_indicator_rpow_norm {s : ℝ} (hs : s < Fintype.card ι) (ϱ : ℝ) :
    Integrable fun q : EuclideanSpace ℝ ι ↦ (Iic ϱ).indicator (fun r : ℝ ↦ r ^ (-s)) ‖q‖ := by
  rw [indicator_Iic_rpow_norm]
  exact ((locallyIntegrable_rpow_neg_norm (by simpa using hs)).integrableOn_isCompact
    (isCompact_closedBall 0 ϱ)).integrable_indicator measurableSet_closedBall

/-- `∫_{[-π, π]^ι} 1_{|q| ≤ ϱ} |q|^{-s} dq ≤ |S^{d-1}| ϱ^{d-s} / (d - s)` for `s < d`
(Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
private theorem setIntegral_cube_indicator_rpow_norm_le {s ϱ : ℝ} (hs : s < Fintype.card ι)
    (hϱ : 0 ≤ ϱ) :
    ∫ q in cube ι π, (Iic ϱ).indicator (fun r : ℝ ↦ r ^ (-s)) ‖q‖ ≤
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
        (ϱ ^ (Fintype.card ι - s) / (Fintype.card ι - s)) := by
  refine (setIntegral_le_integral (integrable_indicator_rpow_norm hs ϱ) (.of_forall fun q ↦
    indicator_apply_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg q) _)).trans_eq ?_
  rw [indicator_Iic_rpow_norm, integral_indicator measurableSet_closedBall,
    setIntegral_closedBall_norm_rpow volume (by rw [finrank_euclideanSpace]; linarith) hϱ,
    finrank_euclideanSpace, neg_add_eq_sub]

omit [Nonempty ι] in
/-- The same for the translate: `q ↦ 1_{d(q + p) ≤ ϱ} d(q + p)^{-s}` is integrable on the
Brillouin zone, for `s < d`. -/
private theorem integrableOn_cube_indicator_rpow_momentumDist {s : ℝ} (hs : s < Fintype.card ι)
    (ϱ : ℝ) (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun q ↦ (Iic ϱ).indicator (fun r : ℝ ↦ r ^ (-s)) (momentumDist (q + p)))
      (cube ι π) :=
  (integrableOn_cube_comp_momentumDist_add_iff _ p).2
    (integrable_indicator_rpow_norm hs ϱ).integrableOn

/-- `∫_{[-π, π]^ι} 1_{d(q + p) ≤ ϱ} d(q + p)^{-s} dq ≤ |S^{d-1}| ϱ^{d-s} / (d - s)` for `s < d`:
"by periodicity the integral of `d(q + p)^{-s}` over a set on which `d(q + p) < ϱ` is at most the
same" (Balaban supplement, proof of `lem:one-loop-lipschitz`). -/
private theorem setIntegral_cube_indicator_rpow_momentumDist_le {s ϱ : ℝ}
    (hs : s < Fintype.card ι) (hϱ : 0 ≤ ϱ) (p : EuclideanSpace ℝ ι) :
    ∫ q in cube ι π, (Iic ϱ).indicator (fun r : ℝ ↦ r ^ (-s)) (momentumDist (q + p)) ≤
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
        (ϱ ^ (Fintype.card ι - s) / (Fintype.card ι - s)) := by
  rw [setIntegral_cube_comp_momentumDist_add]
  exact setIntegral_cube_indicator_rpow_norm_le hs hϱ

omit [Nonempty ι] in
/-- On the Brillouin zone the cutoff at `|q| ≤ π √d` is no cutoff. -/
private theorem indicator_Iic_rpow_norm_of_mem_cube (s : ℝ) {q : EuclideanSpace ℝ ι}
    (hq : q ∈ cube ι π) :
    (Iic (π * √(Fintype.card ι))).indicator (fun r : ℝ ↦ r ^ (-s)) ‖q‖ = ‖q‖ ^ (-s) :=
  indicator_of_mem (mem_Iic.2 (mem_closedBall_zero_iff.1 (cube_subset_closedBall hq))) _

omit [Nonempty ι] in
/-- `q ↦ |q|^{-s}` is integrable on the Brillouin zone, for `s < d`. -/
private theorem integrableOn_cube_rpow_norm {s : ℝ} (hs : s < Fintype.card ι) :
    IntegrableOn (fun q : EuclideanSpace ℝ ι ↦ ‖q‖ ^ (-s)) (cube ι π) :=
  (locallyIntegrable_rpow_neg_norm (by simpa using hs)).integrableOn_isCompact isCompact_cube

/-- `∫_{[-π, π]^ι} |q|^{-s} dq ≤ |S^{d-1}| R^{d-s} / (d - s)` for `s < d`, `R = π √d`. -/
private theorem setIntegral_cube_rpow_norm_le {s : ℝ} (hs : s < Fintype.card ι) :
    ∫ q : EuclideanSpace ℝ ι in cube ι π, ‖q‖ ^ (-s) ≤
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
        ((π * √(Fintype.card ι)) ^ (Fintype.card ι - s) / (Fintype.card ι - s)) := by
  rw [← setIntegral_congr_fun measurableSet_cube fun q hq ↦
    indicator_Iic_rpow_norm_of_mem_cube s hq]
  exact setIntegral_cube_indicator_rpow_norm_le hs (by positivity)

end Integrals

namespace IsOneLoopIntegrand

variable {a b M : ℝ} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- The constant `M` of a one-loop integrand is nonnegative. -/
theorem nonneg [Nonempty ι] (h : IsOneLoopIntegrand a b M f) : 0 ≤ M := by
  set q : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ π with hq
  have hmem : q ∈ cube ι π := fun i ↦ by simp [hq, abs_of_pos Real.pi_pos]
  have hpos : 0 < momentumDist q := by
    rw [momentumDist_of_mem_cube hmem, norm_pos_iff]
    intro h0
    have h1 := congrArg (fun x : EuclideanSpace ℝ ι ↦ x (Classical.arbitrary ι)) h0
    simp [hq, Real.pi_ne_zero] at h1
  have hle := h.norm_le q hmem 0 hpos (by rwa [add_zero])
  rw [add_zero, mul_assoc] at hle
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle)
    (mul_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos hpos _))

/-- For almost every `q` of the Brillouin zone, `q` is in the zone, `q ≠ 0` and
`d(q + p) > 0`. -/
private theorem ae_mem_and_pos [Nonempty ι] (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q ∂volume.restrict (cube ι π), q ∈ cube ι π ∧ 0 < ‖q‖ ∧ 0 < momentumDist (q + p) := by
  filter_upwards [ae_restrict_mem measurableSet_cube, ae_restrict_cube_momentumDist_add_pos 0,
    ae_restrict_cube_momentumDist_add_pos p] with q hq hq₀ hqp
  rw [add_zero, momentumDist_of_mem_cube hq] at hq₀
  exact ⟨hq, hq₀, hqp⟩

/-- `|f(q, p)| ≤ M min(|q|, d(q + p))^{-(a + b)}`: "where `d(q + p) ≥ |q|` the integrand is at
most `M|q|^{-a-b}`, and elsewhere at most `M d(q + p)^{-a-b}`" (Balaban supplement, proof of
`lem:one-loop-lipschitz`). -/
private theorem norm_le_min [Nonempty ι] (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {q p : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) (hq₀ : 0 < ‖q‖)
    (hqp : 0 < momentumDist (q + p)) :
    ‖f q p‖ ≤ M * min ‖q‖ (momentumDist (q + p)) ^ (-(a + b)) := by
  have hle := h.norm_le q hq p (by rwa [momentumDist_of_mem_cube hq]) hqp
  rw [momentumDist_of_mem_cube hq, mul_assoc] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (rpow_neg_mul_rpow_neg_le hq₀ hqp ha hb) h.nonneg)

/-- **`|f(q, p)| ≤ M (d(q)^{-(a + b)} + d(q + p)^{-(a + b)})`**: the singularities of degrees
`a` at `q ≡ 0` and `b` at `q ≡ -p` have the degree `a + b` each. -/
theorem norm_le_add (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {q p : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) (hq₀ : 0 < momentumDist q)
    (hqp : 0 < momentumDist (q + p)) :
    ‖f q p‖ ≤ M * (momentumDist q ^ (-(a + b)) + momentumDist (q + p) ^ (-(a + b))) := by
  have := nonempty_of_momentumDist_pos hq₀
  have hle := h.norm_le_min ha hb hq (by rwa [← momentumDist_of_mem_cube hq]) hqp
  rw [← momentumDist_of_mem_cube hq] at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ h.nonneg)
  rcases min_choice (momentumDist q) (momentumDist (q + p)) with hm | hm <;> rw [hm]
  · exact le_add_of_nonneg_right (Real.rpow_nonneg hqp.le _)
  · exact le_add_of_nonneg_left (Real.rpow_nonneg hq₀.le _)

/-- The bound of `|f(q, p)|` by an integrable function, almost everywhere on the Brillouin
zone. -/
private theorem ae_norm_le [Nonempty ι] (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (p : EuclideanSpace ℝ ι) :
    ∀ᵐ q ∂volume.restrict (cube ι π),
      ‖f q p‖ ≤ M * (‖q‖ ^ (-(a + b)) + momentumDist (q + p) ^ (-(a + b))) := by
  filter_upwards [ae_mem_and_pos p] with q ⟨hq, hq₀, hqp⟩
  have hle := h.norm_le_add ha hb hq (by rwa [momentumDist_of_mem_cube hq]) hqp
  rwa [momentumDist_of_mem_cube hq] at hle

/-- The dominating function of `ae_norm_le` is integrable on the Brillouin zone. -/
private theorem integrableOn_bound [Nonempty ι] {s : ℝ} (hs : s < Fintype.card ι) (M : ℝ)
    (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun q ↦ M * (‖q‖ ^ (-s) + momentumDist (q + p) ^ (-s))) (cube ι π) :=
  (((locallyIntegrable_rpow_neg_norm (by simpa using hs)).add
    (locallyIntegrable_rpow_neg_momentumDist_add hs p)).integrableOn_isCompact isCompact_cube
      ).const_mul M

/-- **A one-loop integrand is integrable on the Brillouin zone** when `a + b < d`: the
integrability of `q ↦ f(q, p)` follows from the bound `eq:lipschitz-hypotheses` (Balaban
supplement, `lem:one-loop-lipschitz`). -/
theorem integrableOn (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < Fintype.card ι) (p : EuclideanSpace ℝ ι) :
    IntegrableOn (fun q ↦ f q p) (cube ι π) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by exact_mod_cast (add_nonneg ha hb).trans_lt hab)
  exact (integrableOn_bound hab M p).mono' (h.aestronglyMeasurable p) (h.ae_norm_le ha hb p)

/-- The radius `R = π √d` of the ball containing the Brillouin zone is at least `π`. -/
private theorem pi_le_radius [Nonempty ι] : π ≤ π * √(Fintype.card ι) :=
  le_mul_of_one_le_right Real.pi_pos.le
    (Real.one_le_sqrt.2 (by exact_mod_cast Fintype.card_pos (α := ι)))

/-- `|S^{d-1}| R^d ≤ C_I`. -/
private theorem toSphere_mul_rpow_le_oneLoopConst [Nonempty ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
      (π * √(Fintype.card ι)) ^ (Fintype.card ι : ℝ) ≤ oneLoopConst ι := by
  have hR : 1 ≤ π * √(Fintype.card ι) := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans
    pi_le_radius
  rw [Real.rpow_natCast, oneLoopConst, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  calc (π * √(Fintype.card ι)) ^ Fintype.card ι
      ≤ (2 * (π * √(Fintype.card ι))) ^ Fintype.card ι * 1 := by
        rw [mul_one]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (2 * (π * √(Fintype.card ι))) ^ Fintype.card ι * (π * √(Fintype.card ι) + 5) := by
        gcongr
        linarith

/-- **`lem:one-loop-lipschitz`, the uniform bound**: for a one-loop integrand `f` with
`a, b ≥ 0` and `a + b ≤ d - 2`, the one-loop integral `I(p) = ∫_{[-π, π]^ι} f(q, p) dq` satisfies
`|I(p)| ≤ C_I M` for all `p` (Balaban supplement, `lem:one-loop-lipschitz`, where `d = 4`). -/
theorem norm_integral_le (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Fintype.card ι - 2) (p : EuclideanSpace ℝ ι) :
    ‖∫ q in cube ι π, f q p‖ ≤ oneLoopConst ι * M := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by
    exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card ι))
  have hs : a + b < Fintype.card ι := by linarith
  have hM := h.nonneg
  have hR : 1 ≤ π * √(Fintype.card ι) := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans
    pi_le_radius
  have hint := (integrableOn_cube_comp_momentumDist_add_iff (fun r : ℝ ↦ r ^ (-(a + b))) p).2
    (integrableOn_cube_rpow_norm hs)
  have hσ : 0 ≤ (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ := measureReal_nonneg
  calc ‖∫ q in cube ι π, f q p‖
      ≤ ∫ q in cube ι π, M * (‖q‖ ^ (-(a + b)) + momentumDist (q + p) ^ (-(a + b))) :=
        norm_integral_le_of_norm_le (integrableOn_bound hs M p) (h.ae_norm_le ha hb p)
    _ = M * (2 * ∫ q : EuclideanSpace ℝ ι in cube ι π, ‖q‖ ^ (-(a + b))) := by
        rw [integral_const_mul, integral_add (integrableOn_cube_rpow_norm hs) hint,
          setIntegral_cube_comp_momentumDist_add (fun r : ℝ ↦ r ^ (-(a + b))) p, two_mul]
    _ ≤ M * (2 * ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
          ((π * √(Fintype.card ι)) ^ (Fintype.card ι - (a + b)) /
            (Fintype.card ι - (a + b))))) := by
        gcongr
        exact setIntegral_cube_rpow_norm_le hs
    _ ≤ M * ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
          (π * √(Fintype.card ι)) ^ (Fintype.card ι : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have := mul_le_mul_of_nonneg_left (rpow_sub_div_le hR (add_nonneg ha hb) hab) hσ
        linarith
    _ ≤ oneLoopConst ι * M := by
        rw [mul_comm]
        gcongr
        exact toSphere_mul_rpow_le_oneLoopConst

/-- The mean value theorem where `|q| ≥ 2|p|`: there `d(q + tp) ≥ |q|/2` for `t ∈ [0, 1]`, so
that `|f(q, p) - f(q, 0)| ≤ 2^b (R + 2) M |p| |q|^{-a-b-1}`, `R = π √d` (Balaban supplement,
proof of `lem:one-loop-lipschitz`, where `R = 2π`). -/
private theorem norm_sub_le_of_two_mul_norm_le [Nonempty ι] (h : IsOneLoopIntegrand a b M f)
    (hb : 0 ≤ b) {q p : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) (hq₀ : 0 < ‖q‖)
    (hpq : 2 * ‖p‖ ≤ ‖q‖) :
    ‖f q p - f q 0‖ ≤
      M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1))) := by
  have hM := h.nonneg
  have hdq : momentumDist q = ‖q‖ := momentumDist_of_mem_cube hq
  have hdq₀ : 0 < momentumDist q := hdq ▸ hq₀
  -- on the ball `|p'| ≤ |p|`, `d(q + p') ≥ |q| / 2`
  have hd : ∀ p' ∈ closedBall (0 : EuclideanSpace ℝ ι) ‖p‖,
      ‖q‖ / 2 ≤ momentumDist (q + p') := fun p' hp' ↦ by
    have h₁ := momentumDist_sub_norm_le q p'
    have h₂ := mem_closedBall_zero_iff.1 hp'
    rw [hdq] at h₁
    linarith
  have hbound : ∀ p' ∈ closedBall (0 : EuclideanSpace ℝ ι) ‖p‖, ‖fderiv ℝ (f q) p'‖ ≤
      M * (‖q‖ ^ (-a) * ((‖q‖ / 2) ^ (-b) * (1 + (‖q‖ / 2)⁻¹))) := fun p' hp' ↦ by
    have hd' := hd p' hp'
    have hd₀ : 0 < momentumDist (q + p') := by linarith
    have h₁ : momentumDist (q + p') ^ (-b) ≤ (‖q‖ / 2) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hd' (neg_nonpos.2 hb)
    have h₂ : (momentumDist (q + p'))⁻¹ ≤ (‖q‖ / 2)⁻¹ := inv_anti₀ (by positivity) hd'
    refine (h.norm_fderiv_le q hq p' hdq₀ hd₀).trans ?_
    rw [hdq, mul_assoc, mul_assoc]
    gcongr
  have hmv := (convex_closedBall (0 : EuclideanSpace ℝ ι) ‖p‖).norm_image_sub_le_of_norm_fderiv_le
    (fun p' hp' ↦ h.differentiableAt q hq p' hdq₀ (by linarith [hd p' hp'])) hbound
    (mem_closedBall_self (norm_nonneg p)) (mem_closedBall_zero_iff.2 le_rfl)
  calc ‖f q p - f q 0‖
      ≤ M * (‖q‖ ^ (-a) * ((‖q‖ / 2) ^ (-b) * (1 + (‖q‖ / 2)⁻¹))) * ‖p - 0‖ := hmv
    _ ≤ M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖q‖ ^ (-(a + b + 1))) * ‖p‖ := by
        rw [sub_zero, ← mul_assoc (‖q‖ ^ (-a))]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_neg_mul_rpow_neg_half_le hq₀
            (mem_closedBall_zero_iff.1 (cube_subset_closedBall hq))) hM) (norm_nonneg p)
    _ = _ := by ring

/-- The bound of `|f(q, p) - f(q, 0)|` at a point `q ≠ 0` of the Brillouin zone with
`d(q + p) > 0`: by the mean value theorem where `|q| ≥ 2|p|`, and by the bounds of `f(q, p)` and
`f(q, 0)` where `|q| < 2|p|`, "on sets on which `|q|` or `d(q + p)` is less than `2|p|`" (Balaban
supplement, proof of `lem:one-loop-lipschitz`). -/
private theorem norm_sub_le_bound [Nonempty ι] (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a)
    (hb : 0 ≤ b) {q p : EuclideanSpace ℝ ι} (hq : q ∈ cube ι π) (hq₀ : 0 < ‖q‖)
    (hqp : 0 < momentumDist (q + p)) :
    ‖f q p - f q 0‖ ≤ M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1)) +
      2 * (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ +
      (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p))) := by
  have hM := h.nonneg
  have hφq : 0 ≤ (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ :=
    indicator_apply_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg q) _
  have hφd : 0 ≤ (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b)))
      (momentumDist (q + p)) :=
    indicator_apply_nonneg fun _ ↦ Real.rpow_nonneg (momentumDist_nonneg _) _
  have hA₀ : 0 ≤ 2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1)) := by
    positivity
  have hdq : momentumDist q = ‖q‖ := momentumDist_of_mem_cube hq
  rcases le_or_gt (2 * ‖p‖) ‖q‖ with hA | hB
  · exact (h.norm_sub_le_of_two_mul_norm_le hb hq hq₀ hA).trans
      (mul_le_mul_of_nonneg_left (by linarith) hM)
  · have h₁ := h.norm_le_min ha hb hq hq₀ hqp
    have h₀ := h.norm_le_min ha hb hq hq₀ (p := 0) (by rwa [add_zero, hdq])
    rw [add_zero, hdq, min_self] at h₀
    have hq' : (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ = ‖q‖ ^ (-(a + b)) :=
      indicator_of_mem (mem_Iic.2 hB.le) _
    have hmin : min ‖q‖ (momentumDist (q + p)) ^ (-(a + b)) ≤
        (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ +
          (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p)) := by
      rcases le_total ‖q‖ (momentumDist (q + p)) with hle | hle
      · rw [min_eq_left hle, hq']
        exact le_add_of_nonneg_right hφd
      · rw [min_eq_right hle, indicator_of_mem (mem_Iic.2 (hle.trans hB.le))]
        exact le_add_of_nonneg_left hφq
    rw [← hq'] at h₀
    calc ‖f q p - f q 0‖ ≤ ‖f q p‖ + ‖f q 0‖ := norm_sub_le _ _
      _ ≤ M * ((Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ +
            (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p))) +
          M * (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ :=
          add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hmin hM)) h₀
      _ ≤ _ := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith) hM

/-- **`lem:one-loop-lipschitz`, the Lipschitz bound**: for a one-loop integrand `f` with
`a, b ≥ 0` and `a + b ≤ d - 2`, the one-loop integral `I(p) = ∫_{[-π, π]^ι} f(q, p) dq` satisfies
`|I(p) - I(0)| ≤ C_I M |p|` for `|p| ≤ π` (Balaban supplement, `lem:one-loop-lipschitz`, where
`d = 4`). -/
theorem norm_integral_sub_integral_le (h : IsOneLoopIntegrand a b M f) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖(∫ q in cube ι π, f q p) - ∫ q in cube ι π, f q 0‖ ≤ oneLoopConst ι * M * ‖p‖ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp
  have hp₁ : 0 < ‖p‖ := norm_pos_iff.2 hp₀
  have : Nonempty ι := Fintype.card_pos_iff.1 (by
    exact_mod_cast (by linarith : (0 : ℝ) < Fintype.card ι))
  have hs : a + b < Fintype.card ι := by linarith
  have hs₁ : a + b + 1 < Fintype.card ι := by linarith
  have hM := h.nonneg
  have hπR : π ≤ π * √(Fintype.card ι) := pi_le_radius
  have hR : 1 ≤ π * √(Fintype.card ι) := (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans hπR
  have hσ : 0 ≤ (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ := measureReal_nonneg
  -- the three integrals of the dominating function
  have hi₁ := (integrableOn_cube_rpow_norm (ι := ι) hs₁).const_mul
    (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖)
  have hi₂ := ((integrable_indicator_rpow_norm (ι := ι) hs (2 * ‖p‖)).integrableOn
    (s := cube ι π)).const_mul 2
  have hi₃ := integrableOn_cube_indicator_rpow_momentumDist hs (2 * ‖p‖) p
  have hi₁₂ : IntegrableOn (fun q : EuclideanSpace ℝ ι ↦
      2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1)) +
        2 * (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖) (cube ι π) := hi₁.add hi₂
  have hi : IntegrableOn (fun q : EuclideanSpace ℝ ι ↦
      M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1)) +
        2 * (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ +
        (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p))))
      (cube ι π) := (hi₁₂.add hi₃).const_mul M
  have hJ := (setIntegral_cube_rpow_norm_le (ι := ι) hs₁).trans (mul_le_mul_of_nonneg_left
    (rpow_sub_one_div_le hR (add_nonneg ha hb) hab) hσ)
  have hX := rpow_sub_div_le_mul (D := Fintype.card ι) (by positivity : 0 < 2 * ‖p‖)
    (by linarith : 2 * ‖p‖ ≤ 2 * (π * √(Fintype.card ι))) (by linarith) (add_nonneg ha hb) hab
  have hK := (setIntegral_cube_indicator_rpow_norm_le (ι := ι) hs
    (by positivity : 0 ≤ 2 * ‖p‖)).trans (mul_le_mul_of_nonneg_left hX hσ)
  have hK' := (setIntegral_cube_indicator_rpow_momentumDist_le hs
    (by positivity : 0 ≤ 2 * ‖p‖) p).trans (mul_le_mul_of_nonneg_left hX hσ)
  have h2b : (2 : ℝ) ^ b * (π * √(Fintype.card ι)) ^ (Fintype.card ι : ℝ) ≤
      (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ) := by
    rw [Real.mul_rpow zero_le_two (by positivity)]
    gcongr
    · norm_num
    · linarith
  rw [← integral_sub (h.integrableOn ha hb hs p) (h.integrableOn ha hb hs 0)]
  have hae : ∀ᵐ q ∂volume.restrict (cube ι π), ‖f q p - f q 0‖ ≤
      M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ * ‖q‖ ^ (-(a + b + 1)) +
        2 * (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖ +
        (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p))) := by
    filter_upwards [ae_mem_and_pos p] with q ⟨hq, hq₀, hqp⟩
    exact h.norm_sub_le_bound ha hb hq hq₀ hqp
  refine (norm_integral_le_of_norm_le hi hae).trans ?_
  rw [integral_const_mul, integral_add hi₁₂ hi₃, integral_add hi₁ hi₂,
    integral_const_mul, integral_const_mul]
  calc M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ *
          (∫ q : EuclideanSpace ℝ ι in cube ι π, ‖q‖ ^ (-(a + b + 1))) +
        2 * (∫ q : EuclideanSpace ℝ ι in cube ι π,
          (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) ‖q‖) +
        ∫ q in cube ι π,
          (Iic (2 * ‖p‖)).indicator (fun r : ℝ ↦ r ^ (-(a + b))) (momentumDist (q + p)))
      ≤ M * (2 ^ b * (π * √(Fintype.card ι) + 2) * ‖p‖ *
            ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
              (π * √(Fintype.card ι)) ^ (Fintype.card ι : ℝ)) +
          2 * ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
            (2 * ‖p‖ * (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ) / 2)) +
          (volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
            (2 * ‖p‖ * (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ) / 2)) := by
        gcongr
    _ = M * ‖p‖ * ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
          ((π * √(Fintype.card ι) + 2) *
              (2 ^ b * (π * √(Fintype.card ι)) ^ (Fintype.card ι : ℝ)) +
            3 * (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ))) := by ring
    _ ≤ M * ‖p‖ * ((volume : Measure (EuclideanSpace ℝ ι)).toSphere.real univ *
          ((π * √(Fintype.card ι) + 2) * (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ) +
            3 * (2 * (π * √(Fintype.card ι))) ^ (Fintype.card ι : ℝ))) := by
        gcongr
    _ = oneLoopConst ι * M * ‖p‖ := by
        rw [oneLoopConst, Real.rpow_natCast]
        ring

/-! ### Sums of one-loop integrands -/

section Sum

variable {κ : Type*} {s : Finset κ} {a b M : κ → ℝ}
  {f : κ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

/-- **`lem:one-loop-lipschitz` for a sum, the uniform bound**: for a sum of one-loop integrands
`f_j`, with `(a_j, b_j, M_j)` varying, `|I(p)| ≤ C_I ∑_j M_j`. -/
theorem norm_integral_sum_le (h : ∀ j ∈ s, IsOneLoopIntegrand (a j) (b j) (M j) (f j))
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hab : ∀ j ∈ s, a j + b j ≤ Fintype.card ι - 2) (p : EuclideanSpace ℝ ι) :
    ‖∫ q in cube ι π, ∑ j ∈ s, f j q p‖ ≤ oneLoopConst ι * ∑ j ∈ s, M j := by
  rw [integral_finsetSum s fun j hj ↦ (h j hj).integrableOn (ha j hj) (hb j hj)
    (by linarith [hab j hj]) p, Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
    (h j hj).norm_integral_le (ha j hj) (hb j hj) (hab j hj) p)

/-- **`lem:one-loop-lipschitz` for a sum, the Lipschitz bound**: for a sum of one-loop
integrands `f_j`, with `(a_j, b_j, M_j)` varying, `|I(p) - I(0)| ≤ C_I (∑_j M_j) |p|` for
`|p| ≤ π`. -/
theorem norm_integral_sum_sub_integral_sum_le
    (h : ∀ j ∈ s, IsOneLoopIntegrand (a j) (b j) (M j) (f j))
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hab : ∀ j ∈ s, a j + b j ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖(∫ q in cube ι π, ∑ j ∈ s, f j q p) - ∫ q in cube ι π, ∑ j ∈ s, f j q 0‖ ≤
      oneLoopConst ι * (∑ j ∈ s, M j) * ‖p‖ := by
  have hint (p : EuclideanSpace ℝ ι) : ∀ j ∈ s, IntegrableOn (fun q ↦ f j q p) (cube ι π) :=
    fun j hj ↦ (h j hj).integrableOn (ha j hj) (hb j hj) (by linarith [hab j hj]) p
  rw [integral_finsetSum s (hint p), integral_finsetSum s (hint 0), ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦
    (h j hj).norm_integral_sub_integral_le (ha j hj) (hb j hj) (hab j hj) hp)

/-- **`lem:one-loop-lipschitz` for a sum of `n` functions**: "for a sum of `n` such functions,
with `(a, b)` varying, the bounds hold with `n C_I` in place of `C_I`"; the uniform bound. -/
theorem norm_integral_sum_le_card {M : ℝ}
    (h : ∀ j ∈ s, IsOneLoopIntegrand (a j) (b j) M (f j))
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hab : ∀ j ∈ s, a j + b j ≤ Fintype.card ι - 2) (p : EuclideanSpace ℝ ι) :
    ‖∫ q in cube ι π, ∑ j ∈ s, f j q p‖ ≤ s.card * oneLoopConst ι * M := by
  refine (norm_integral_sum_le h ha hb hab p).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **`lem:one-loop-lipschitz` for a sum of `n` functions**, the Lipschitz bound with `n C_I` in
place of `C_I`. -/
theorem norm_integral_sum_sub_integral_sum_le_card {M : ℝ}
    (h : ∀ j ∈ s, IsOneLoopIntegrand (a j) (b j) M (f j))
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j)
    (hab : ∀ j ∈ s, a j + b j ≤ Fintype.card ι - 2) {p : EuclideanSpace ℝ ι} (hp : ‖p‖ ≤ π) :
    ‖(∫ q in cube ι π, ∑ j ∈ s, f j q p) - ∫ q in cube ι π, ∑ j ∈ s, f j q 0‖ ≤
      s.card * oneLoopConst ι * M * ‖p‖ := by
  refine (norm_integral_sum_sub_integral_sum_le h ha hb hab hp).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

end Sum

/-- **A one-loop integrand which is jointly continuous off its singular points is an integrand of
`S-lem:infinite-volume`**, with the singular points `{0, -p}` and the degree `max(a, b)`
(`IsInfiniteVolumeIntegrand.of_pair_rpow`).  Step 2 of `prop:one-loop-window` of the Balaban
supplement applies `lem:infinite-volume` to the integrands of `prop:current-terms`, which satisfy
`eq:lipschitz-hypotheses` with `a + b ≤ 2`.  (The symbols of `prop:bare-polarisation`, with terms
`d^{-a} d'^{-b}`, `a, b ≤ 3`, `a + b = 4`, do not satisfy them; they are integrands of degree `3`
by `IsInfiniteVolumeIntegrand.of_pair_rpow` directly.)  The joint continuity is a hypothesis of
`lem:infinite-volume` which `eq:lipschitz-hypotheses` does not contain ("the symbols to which the
lemma is applied are products of the singular and the regular factors, which are jointly
continuous away from the singular points"). -/
theorem isInfiniteVolumeIntegrand (h : IsOneLoopIntegrand a b M f)
    (hc : ContinuousOn (Function.uncurry f)
      {x | 0 < momentumDist x.1 ∧ 0 < momentumDist (x.1 + x.2) ∧ 0 < momentumDist x.2}) :
    IsInfiniteVolumeIntegrand {0, 1} (max a b) f :=
  .of_pair_rpow (le_max_left a b) (le_max_right a b) hc fun _ _ _ ↦
    ⟨M, fun _ _ q hq hq₀ hqp ↦ (h.norm_le q hq _ hq₀ hqp).trans_eq (mul_assoc _ _ _)⟩

end IsOneLoopIntegrand

end CoreLean.WilsonLoop
