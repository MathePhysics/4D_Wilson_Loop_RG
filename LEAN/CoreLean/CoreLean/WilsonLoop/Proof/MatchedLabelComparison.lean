module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSub
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.Weighted
public import CoreLean.WilsonLoop.Proof.SoftShells

/-!
# Integrating the comparison on a matched label

## Main results

* `min_mul_abs_exp_sub_exp_le` gives [WL] `eq:lf-comparison` from the estimate of the
  exponents in Supplement `S-prop:two-run-stopping`.
* `matched_label_comparison` bounds the mass and numerator differences in the proof of
  [WL] `thm:cauchy` (`sec:cauchy-proof`) before summing over the labels.

## Implementation notes

The two runs are already in common physical coordinates. The functions `a` and `b` are
the test products, `r` and `s` the remaining densities. Only nonnegativity of the tests
is needed here. The shell majorant `S` can be the sum of the two excesses themselves,
or one can apply `soft_shell_bound` of `lem:soft-shells` to each run separately. For
that bound it suffices to compare tests on `min(fᴬ, fᴮ) < (1 + κ)t`. A comparison
on the larger region `min(fᴬ, fᴮ) < (1 + 2κ)t` in [WL] restricts to this one by
`(1 + κ)t ≤ (1 + 2κ)t`.
The factor `D` in `eq:lf-comparison` can depend on the label. The comparison of the
words is needed only on the intersection, even if the two supports differ.
-/

@[expose] public section

open MeasureTheory Real

namespace CoreLean.WilsonLoop

/-- [WL] `eq:lf-comparison` for given logarithms on the common support.
Values of the logarithms elsewhere need no comparison. -/
theorem min_mul_abs_exp_sub_exp_le {a b x y D : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h : 0 < a → 0 < b → |y - x| ≤ D) :
    min a b * |exp y - exp x| ≤ D * (a * exp x + b * exp y) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [min_eq_left hb, zero_mul]
    positivity
  rcases hb.eq_or_lt with rfl | hb
  · rw [min_eq_right ha.le, zero_mul]
    positivity
  rw [abs_sub_comm]
  calc
    _ ≤ min a b * (|x - y| * (exp x + exp y)) :=
      mul_le_mul_of_nonneg_left (abs_exp_sub_exp_le x y) (le_min ha.le hb.le)
    _ = |y - x| * (min a b * exp x + min a b * exp y) := by rw [abs_sub_comm]; ring
    _ ≤ _ := by
      gcongr
      · exact h ha hb
      · exact min_le_left _ _
      · exact min_le_right _ _

/-- The common part and the two excesses of [WL] `eq:three-piece`, in absolute value. -/
theorem abs_mul_sub_mul_le_shells {a b r s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |b * s - a * r| ≤ min a b * |s - r| + ((a - b)⁺ * r + (b - a)⁺ * s) := by
  have h := smul_sub_smul_eq_min_smul_add_posPart a b r s
  simp only [smul_eq_mul] at h
  rw [abs_sub_comm, h, ← add_assoc]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl |>.trans ?_)
  rw [abs_mul, abs_of_nonneg (le_min ha hb), abs_sub_comm r,
    abs_of_nonneg (mul_nonneg (posPart_nonneg _) hr),
    abs_of_nonneg (mul_nonneg (posPart_nonneg _) hs)]

/-- Integrated comparison on one label, [WL] `thm:lf-comparison` and `sec:cauchy-proof`.
The hypotheses `hρ` and `hexcess` are `eq:lf-comparison` and the pointwise estimates for
the two shells. The bounds hold for observables in any real normed space. -/
theorem matched_label_comparison {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b r s S : Ω → ℝ} {u v : Ω → E} {B d D : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hb : ∀ᵐ x ∂μ, 0 ≤ b x)
    (hr : ∀ᵐ x ∂μ, 0 ≤ r x) (hs : ∀ᵐ x ∂μ, 0 ≤ s x)
    (hA : Integrable (fun x ↦ a x * r x) μ) (hB : Integrable (fun x ↦ b x * s x) μ)
    (hu : Integrable (fun x ↦ (a x * r x) • u x) μ)
    (hv : Integrable (fun x ↦ (b x * s x) • v x) μ)
    (hρ : ∀ᵐ x ∂μ, min (a x) (b x) * |s x - r x| ≤ D * (a x * r x + b x * s x))
    (hS : Integrable S μ)
    (hexcess : ∀ᵐ x ∂μ, (a x - b x)⁺ * r x + (b x - a x)⁺ * s x ≤ S x)
    (hB₀ : 0 ≤ B) (huB : ∀ᵐ x ∂μ, a x * r x ≠ 0 → ‖u x‖ ≤ B)
    (hvB : ∀ᵐ x ∂μ, b x * s x ≠ 0 → ‖v x‖ ≤ B)
    (hd : 0 ≤ d) (huv : ∀ᵐ x ∂μ, a x * r x ≠ 0 → b x * s x ≠ 0 → ‖v x - u x‖ ≤ d) :
    let zA := ∫ x, a x * r x ∂μ
    let zB := ∫ x, b x * s x ∂μ
    let cost := D * (zA + zB) + ∫ x, S x ∂μ
    |zB - zA| ≤ cost ∧
      ‖(∫ x, (b x * s x) • v x ∂μ) - ∫ x, (a x * r x) • u x ∂μ‖ ≤ B * cost + d * zB := by
  intro zA zB cost
  have h : (∫ x, |b x * s x - a x * r x| ∂μ) ≤ cost := by
    dsimp only [cost, zA, zB]
    have hi : Integrable (fun x ↦ D * (a x * r x + b x * s x)) μ := (hA.add hB).const_mul D
    rw [← integral_add hA hB, ← integral_const_mul, ← integral_add hi hS]
    refine integral_mono_ae (hB.sub hA).abs (hi.add hS) ?_
    filter_upwards [ha, hb, hr, hs, hρ, hexcess] with x hax hbx hrx hsx hρx hx
    exact (abs_mul_sub_mul_le_shells hax hbx hrx hsx).trans (add_le_add hρx hx)
  constructor
  · dsimp only [zA, zB]
    rw [← integral_sub hB hA, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using h)
  have hz : (∫ x, |b x * s x| ∂μ) = zB := by
    apply integral_congr_ae
    filter_upwards [hb, hs] with x hbx hsx
    exact abs_of_nonneg (mul_nonneg hbx hsx)
  refine (norm_integral_smul_sub_le hA hB hu hv huB hvB hd huv).trans ?_
  rw [hz]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h hB₀) _

end CoreLean.WilsonLoop
