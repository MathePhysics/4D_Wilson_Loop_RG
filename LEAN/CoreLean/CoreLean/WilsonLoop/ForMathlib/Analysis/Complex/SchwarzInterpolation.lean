module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The lemma of Schwarz along an affine interpolation

Let `L` be a function on a complex vector space which is holomorphic and bounded by `B` along the
complex line through two points `a` and `b`, on the disc of radius `η⁻¹ ≥ 1` of the parameter
`t ↦ a + t (b - a)`.  By the lemma of Schwarz, `‖L b - L a‖ ≤ 2 η B`: a relative distance `η` of the
data costs the factor `2 η` in the bound of `L`, whatever `L` is.

For families `a, b` with `‖b i - a i‖ ≤ η (w i - ‖a i‖)`, the interpolation stays in the polydisc
`‖H i‖ ≤ w i` on this disc.  This is the tool "expanding" of the comparison of two runs in the
Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:quantitative-tools`(iii)):
there `L` is the map from the activities to a term of the logarithm of their polymer sum, `w i` is
the bound `ε e^{-κ d(Z)}` of the Core's `thm:polymer-logarithm`, and the hypotheses
`‖a i‖ ≤ w i / 2`, `‖b i - a i‖ ≤ η w i / 2` of the source give `‖b i - a i‖ ≤ η (w i - ‖a i‖)`.

## Main statements

* `Complex.norm_sub_le_two_mul_mul_of_differentiableOn_lineMap`: the bound for a function on a
  vector space.
* `Complex.norm_sub_le_two_mul_mul_of_differentiableOn`: the same for a function of `t` on the
  disc `η‖t‖ < 1`, also for `η = 0` (Liouville).
* `Complex.norm_lineMap_le_of_norm_sub_le`: the interpolation stays in the ball `‖x‖ ≤ w`.
* `Complex.norm_sub_le_two_mul_mul_of_forall_norm_sub_le`: the bound for a function bounded on a
  polydisc.

## Implementation notes

The vector space carries no topology: only the restriction of `L` to the line enters.  The first
statement also serves the second half of `lem:quantitative-tools`(iii), where the data of an
exponentiation over seeds are interpolated and the bound along the disc is a hypothesis.

A Mathlib candidate, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

public section

open Metric Set AffineMap

namespace Complex

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {η B : ℝ}

/-- **The lemma of Schwarz along an affine interpolation** (Supplement, the proof of
`lem:quantitative-tools`(iii)): if `t ↦ L (a + t (b - a))` is holomorphic on the disc `|t| < η⁻¹`,
`0 < η ≤ 1`, and bounded by `B` there and at `t = 1`, then `‖L b - L a‖ ≤ 2 η B`.  The bound at
`t = 1` is a separate hypothesis for the case `η = 1`, where this point is on the boundary. -/
theorem norm_sub_le_two_mul_mul_of_differentiableOn_lineMap {V : Type*} [AddCommGroup V]
    [Module ℂ V] {L : V → F} {a b : V} (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hL : DifferentiableOn ℂ (fun t : ℂ ↦ L (lineMap a b t)) (ball 0 η⁻¹))
    (hB : ∀ t ∈ ball (0 : ℂ) η⁻¹, ‖L (lineMap a b t)‖ ≤ B) (hb : ‖L b‖ ≤ B) :
    ‖L b - L a‖ ≤ 2 * η * B := by
  have h1 : (1 : ℂ) ∈ closedBall 0 η⁻¹ := by simpa using (one_le_inv₀ hη₀).2 hη₁
  have h := norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hL (inv_pos.2 hη₀) hB h1 (by simpa)
  simp only [lineMap_apply_one, lineMap_apply_zero, sub_zero, norm_one, mul_one,
    div_inv_eq_mul] at h
  linarith

/-- **The lemma of Schwarz on the disc `η‖t‖ < 1`**: if `Φ` is holomorphic on this disc,
`0 ≤ η ≤ 1`, and bounded by `B` there and at `t = 1`, then `‖Φ 1 - Φ 0‖ ≤ 2 η B`. For `η = 0` the
disc is the plane, and `Φ` is constant by Liouville's theorem. -/
theorem norm_sub_le_two_mul_mul_of_differentiableOn {Φ : ℂ → F} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hΦ : DifferentiableOn ℂ Φ {t | η * ‖t‖ < 1}) (hB : ∀ t, η * ‖t‖ < 1 → ‖Φ t‖ ≤ B)
    (h1 : ‖Φ 1‖ ≤ B) : ‖Φ 1 - Φ 0‖ ≤ 2 * η * B := by
  rcases hη₀.eq_or_lt with rfl | hη
  · have hu : {t : ℂ | 0 * ‖t‖ < 1} = univ := by ext; simp
    rw [hu, differentiableOn_univ] at hΦ
    have hb : Bornology.IsBounded (range Φ) :=
      isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t (by simp)⟩
    simp [hΦ.apply_eq_apply_of_bounded hb 1 0]
  have hd : {t : ℂ | η * ‖t‖ < 1} = ball 0 η⁻¹ := by
    ext t
    rw [mem_ofPred_eq, mem_ball_zero_iff, mul_comm, ← lt_div_iff₀ hη, one_div]
  have hl (t : ℂ) : lineMap (0 : ℂ) 1 t = t := by simp [lineMap_apply_ring]
  have h := norm_sub_le_two_mul_mul_of_differentiableOn_lineMap (L := Φ) (a := 0) (b := 1) hη hη₁
    (by simpa only [hl, hd] using hΦ) (fun t ht ↦ by
      rw [hl]
      exact hB t (by rwa [← hd] at ht)) h1
  simpa using h

/-- If `‖b - a‖ ≤ η (w - ‖a‖)`, the interpolation `a + t (b - a)` has norm at most `w` for all
complex `t` with `|t| ≤ η⁻¹` (Supplement, the proof of `lem:quantitative-tools`(iii)). -/
theorem norm_lineMap_le_of_norm_sub_le {a b : F} {w : ℝ} {t : ℂ} (hη : 0 < η)
    (hab : ‖b - a‖ ≤ η * (w - ‖a‖)) (ht : ‖t‖ ≤ η⁻¹) : ‖lineMap a b t‖ ≤ w := by
  rw [lineMap_apply_module']
  calc ‖t • (b - a) + a‖ ≤ ‖t‖ * ‖b - a‖ + ‖a‖ := by
        simpa only [norm_smul] using norm_add_le (t • (b - a)) a
    _ ≤ η⁻¹ * (η * (w - ‖a‖)) + ‖a‖ := by gcongr
    _ = w := by rw [inv_mul_cancel_left₀ hη.ne', sub_add_cancel]

/-- **Expanding** (Supplement, `lem:quantitative-tools`(iii), for an arbitrary function of the
activities): let `L` be bounded by `B` on the families `H` with `‖H i‖ ≤ w i`, let
`‖b i - a i‖ ≤ η (w i - ‖a i‖)` for all `i`, `0 ≤ η ≤ 1`, and let `L` be holomorphic along the
interpolation of `a` and `b` on the disc `|t| < η⁻¹`.  Then `‖L b - L a‖ ≤ 2 η B`. -/
theorem norm_sub_le_two_mul_mul_of_forall_norm_sub_le {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] {L : (∀ i, E i) → F}
    {a b : ∀ i, E i} {w : ι → ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hab : ∀ i, ‖b i - a i‖ ≤ η * (w i - ‖a i‖))
    (hL : DifferentiableOn ℂ (fun t : ℂ ↦ L (lineMap a b t)) (ball 0 η⁻¹))
    (hB : ∀ H : ∀ i, E i, (∀ i, ‖H i‖ ≤ w i) → ‖L H‖ ≤ B) :
    ‖L b - L a‖ ≤ 2 * η * B := by
  rcases hη₀.eq_or_lt with rfl | hη₀
  · have : b = a := funext fun i ↦ sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using hab i))
    simp [this]
  have hline : ∀ {t : ℂ}, ‖t‖ ≤ η⁻¹ → ∀ i, ‖lineMap a b t i‖ ≤ w i := fun ht i ↦ by
    rw [pi_lineMap_apply]
    exact norm_lineMap_le_of_norm_sub_le hη₀ (hab i) ht
  refine norm_sub_le_two_mul_mul_of_differentiableOn_lineMap hη₀ hη₁ hL
    (fun t ht ↦ hB _ (hline (mem_ball_zero_iff.1 ht).le)) (hB _ ?_)
  simpa using hline (t := 1) (by simpa using (one_le_inv₀ hη₀).2 hη₁)

end Complex
