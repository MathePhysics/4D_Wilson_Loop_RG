module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The inequality of Schwarz and Pick at the centre of a ball

A holomorphic map `f` from the ball of radius `r` of a complex normed space to the ball of radius
`R` of another satisfies `artanh (‖f v‖ / R) ≤ artanh (‖v‖ / r) + artanh (‖f 0‖ / R)`.  Unlike the
lemma of Schwarz, this does not ask that `f` vanish at the centre, and it can be iterated along a
chain of maps (Supplement, the paragraph before `eq:boundary-radius`).

## Main statements

* `Complex.norm_sub_le_mul_norm_one_sub_of_mapsTo_ball`: for a holomorphic map `g` of the unit disc
  to itself, `‖g z - g 0‖ ≤ ‖z‖ * ‖1 - conj (g 0) * g z‖`.
* `Complex.norm_le_div_of_mapsTo_ball_one`: its consequence
  `‖g z‖ ≤ (‖z‖ + ‖g 0‖) / (1 + ‖z‖ * ‖g 0‖)`.
* `Complex.norm_div_le_div_of_mapsTo_ball`: the same between balls of normed spaces.
* `Complex.artanh_norm_le_add_of_mapsTo_ball`: the form with `artanh`.

## Implementation notes

The case of normed spaces follows from the disc on the line through `v`, composed with a norming
functional of `f v`.  The spaces need not be complete.

Mathlib candidates, for `Mathlib/Analysis/Complex/Schwarz.lean`.
-/

public section

open Metric Set
open scoped ComplexConjugate

namespace Complex

/-- The identity behind the automorphisms of the unit disc:
`|1 - ā w|² = |w - a|² + (1 - |a|²) (1 - |w|²)`. -/
theorem sq_norm_one_sub_conj_mul (a w : ℂ) :
    ‖1 - conj a * w‖ ^ 2 = ‖w - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    one_re, one_im]
  ring

section Disc

variable {g : ℂ → ℂ} {z : ℂ}

/-- **Schwarz–Pick on the unit disc**, for the pair of points `z` and `0`: a holomorphic map `g` of
the unit disc to itself satisfies `‖g z - g 0‖ ≤ ‖z‖ * ‖1 - conj (g 0) * g z‖`. -/
theorem norm_sub_le_mul_norm_one_sub_of_mapsTo_ball (hd : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hz : z ∈ ball 0 1) :
    ‖g z - g 0‖ ≤ ‖z‖ * ‖1 - conj (g 0) * g z‖ := by
  have hlt {w : ℂ} (hw : w ∈ ball 0 1) : ‖g w‖ < 1 := mem_ball_zero_iff.1 (hm hw)
  have h₀ : ‖g 0‖ < 1 := hlt (mem_ball_self one_pos)
  have hne {w : ℂ} (hw : w ∈ ball 0 1) : 0 < ‖1 - conj (g 0) * g w‖ := by
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
    have h₁ : ‖conj (g 0) * g w‖ = 1 := by rw [← h, norm_one]
    rw [norm_mul, norm_conj] at h₁
    nlinarith [hlt hw, norm_nonneg (g 0), norm_nonneg (g w)]
  -- the composition with the automorphism of the disc which sends `g 0` to `0`
  have hmaps : MapsTo (fun w ↦ (g w - g 0) / (1 - conj (g 0) * g w)) (ball 0 1)
      (closedBall 0 1) := fun w hw ↦ by
    rw [mem_closedBall_zero_iff, norm_div, div_le_one (hne hw)]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sq_norm_one_sub_conj_mul]
    have h₁ : 0 ≤ 1 - ‖g 0‖ ^ 2 := by nlinarith [norm_nonneg (g 0)]
    have h₂ : 0 ≤ 1 - ‖g w‖ ^ 2 := by nlinarith [norm_nonneg (g w), hlt hw]
    exact le_add_of_nonneg_right (mul_nonneg h₁ h₂)
  have hdiff : DifferentiableOn ℂ (fun w ↦ (g w - g 0) / (1 - conj (g 0) * g w)) (ball 0 1) :=
    (hd.sub_const _).fun_div ((hd.const_mul _).const_sub _) fun w hw ↦ norm_pos_iff.1 (hne hw)
  have h := norm_le_norm_of_mapsTo_ball hdiff hmaps (by simp) (mem_ball_zero_iff.1 hz)
  rwa [norm_div, div_le_iff₀ (hne hz)] at h

/-- **Schwarz–Pick on the unit disc**, for the moduli: a holomorphic map `g` of the unit disc to
itself satisfies `‖g z‖ ≤ (‖z‖ + ‖g 0‖) / (1 + ‖z‖ * ‖g 0‖)`. -/
theorem norm_le_div_of_mapsTo_ball_one (hd : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hz : z ∈ ball 0 1) :
    ‖g z‖ ≤ (‖z‖ + ‖g 0‖) / (1 + ‖z‖ * ‖g 0‖) := by
  have hpick := norm_sub_le_mul_norm_one_sub_of_mapsTo_ball hd hm hz
  have hid := sq_norm_one_sub_conj_mul (g 0) (g z)
  have hw : ‖g z‖ < 1 := mem_ball_zero_iff.1 (hm hz)
  have ha : ‖g 0‖ < 1 := mem_ball_zero_iff.1 (hm (mem_ball_self one_pos))
  have hz₁ : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hlow : 1 - ‖g 0‖ * ‖g z‖ ≤ ‖1 - conj (g 0) * g z‖ := by
    simpa using norm_sub_norm_le 1 (conj (g 0) * g z)
  have hpos : 0 < 1 - ‖g 0‖ * ‖g z‖ := by nlinarith [norm_nonneg (g 0), norm_nonneg (g z)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hpick 2
  have hlowsq := pow_le_pow_left₀ hpos.le hlow 2
  -- eliminate `‖1 - conj (g 0) * g z‖`, whose coefficient `1 - ‖z‖ ^ 2` is nonnegative
  have key : (‖g z‖ - ‖g 0‖) ^ 2 ≤ (‖z‖ * (1 - ‖g 0‖ * ‖g z‖)) ^ 2 := by
    have hc : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left hlowsq hc]
  have := le_of_sq_le_sq key (mul_nonneg (norm_nonneg _) hpos.le)
  rw [le_div_iff₀ (by positivity)]
  linarith

end Disc

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {r R : ℝ} {v : E}

/-- **Schwarz–Pick between balls of normed spaces**: a holomorphic map `f` from the ball of radius
`r` to the ball of radius `R` satisfies
`‖f v‖ / R ≤ (‖v‖ / r + ‖f 0‖ / R) / (1 + ‖v‖ / r * (‖f 0‖ / R))`. -/
theorem norm_div_le_div_of_mapsTo_ball (hd : DifferentiableOn ℂ f (ball 0 r))
    (hm : MapsTo f (ball 0 r) (ball 0 R)) (hv : v ∈ ball 0 r) :
    ‖f v‖ / R ≤ (‖v‖ / r + ‖f 0‖ / R) / (1 + ‖v‖ / r * (‖f 0‖ / R)) := by
  have hr : 0 < r := pos_of_mem_ball hv
  have hR : 0 < R := pos_of_mem_ball (hm hv)
  rcases eq_or_ne v 0 with rfl | hv₀
  · simp
  have hv₀ : 0 < ‖v‖ := norm_pos_iff.2 hv₀
  obtain ⟨ℓ, hℓ, hℓv⟩ := exists_dual_vector'' ℂ (f v)
  have hℓle (w : F) : ‖ℓ w‖ ≤ ‖w‖ := (ℓ.le_of_opNorm_le hℓ w).trans_eq (one_mul _)
  -- the restriction to the line through `v`, in the units of the two balls
  set c : ℂ := ((r / ‖v‖ : ℝ) : ℂ) with hc
  have hline : MapsTo (fun ζ : ℂ ↦ ζ • c • v) (ball 0 1) (ball 0 r) := fun ζ hζ ↦ by
    have hcv : ‖c • v‖ = r := by
      rw [norm_smul, hc, norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv₀.ne']
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_smul, hcv]
    exact mul_lt_of_lt_one_left hr hζ
  set g : ℂ → ℂ := fun ζ ↦ ℓ (f (ζ • c • v)) / R with hg
  have hnorm (ζ : ℂ) : ‖g ζ‖ = ‖ℓ (f (ζ • c • v))‖ / R := by
    rw [hg, norm_div, norm_real, Real.norm_of_nonneg hR.le]
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (ℓ.differentiable.comp_differentiableOn
      (hd.comp (differentiable_id.smul_const _).differentiableOn hline)).div_const _
  have hgm : MapsTo g (ball 0 1) (ball 0 1) := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff, hnorm, div_lt_one hR]
    exact (hℓle _).trans_lt (mem_ball_zero_iff.1 (hm (hline hζ)))
  have hzn : ‖((‖v‖ / r : ℝ) : ℂ)‖ = ‖v‖ / r := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have ht : ‖v‖ / r < 1 := (div_lt_one hr).2 (mem_ball_zero_iff.1 hv)
  have hz : ((‖v‖ / r : ℝ) : ℂ) ∈ ball 0 1 := by rwa [mem_ball_zero_iff, hzn]
  have hend : ((‖v‖ / r : ℝ) : ℂ) • c • v = v := by
    rw [smul_smul, hc, ← ofReal_mul, div_mul_div_cancel₀ hr.ne', div_self hv₀.ne', ofReal_one,
      one_smul]
  have h := norm_le_div_of_mapsTo_ball_one hgd hgm hz
  have hgv : ‖g ((‖v‖ / r : ℝ) : ℂ)‖ = ‖f v‖ / R := by
    rw [hnorm, hend, hℓv, RCLike.norm_ofReal, abs_norm]
  have hg₀ : ‖g 0‖ ≤ ‖f 0‖ / R := by
    rw [hnorm, zero_smul]
    exact div_le_div_of_nonneg_right (hℓle _) hR.le
  rw [hgv, hzn] at h
  -- the bound increases with the modulus at the centre
  refine h.trans ?_
  have ht₀ : 0 ≤ ‖v‖ / r := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsq : 0 ≤ 1 - (‖v‖ / r) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hg₀ hsq]

/-- **Schwarz–Pick with `artanh`** (Supplement, the inequality before `eq:boundary-radius`): a
holomorphic map `f` from the ball of radius `r` to the ball of radius `R` satisfies
`artanh (‖f v‖ / R) ≤ artanh (‖v‖ / r) + artanh (‖f 0‖ / R)`. -/
theorem artanh_norm_le_add_of_mapsTo_ball (hd : DifferentiableOn ℂ f (ball 0 r))
    (hm : MapsTo f (ball 0 r) (ball 0 R)) (hv : v ∈ ball 0 r) :
    Real.artanh (‖f v‖ / R) ≤ Real.artanh (‖v‖ / r) + Real.artanh (‖f 0‖ / R) := by
  have hr : 0 < r := pos_of_mem_ball hv
  have hR : 0 < R := pos_of_mem_ball (hm hv)
  have hx₀ : 0 ≤ ‖v‖ / r := by positivity
  have hy₀ : 0 ≤ ‖f 0‖ / R := by positivity
  have hx₁ : ‖v‖ / r < 1 := (div_lt_one hr).2 (mem_ball_zero_iff.1 hv)
  have hy₁ : ‖f 0‖ / R < 1 := (div_lt_one hR).2 (mem_ball_zero_iff.1 (hm (mem_ball_self hr)))
  rw [Real.artanh_add_artanh ⟨by linarith, hx₁⟩ ⟨by linarith, hy₁⟩]
  refine Real.artanh_le_artanh (neg_one_lt_zero.trans_le (by positivity)) ?_
    (norm_div_le_div_of_mapsTo_ball hd hm hv)
  rw [div_lt_one (by positivity)]
  nlinarith

end Complex
