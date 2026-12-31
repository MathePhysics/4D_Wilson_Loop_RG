module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.BoxFrames

/-!
# Frames of a box in a larger unit

The bounds of a frame `IsBoxFrame` in the unit `a_n` in the form in which the comparison of two runs
uses them: the Hölder bound of the first differences for sites at any distance, and the passage to
the unit `a_{n+1}`.

## Main statements

* `CoreLean.WilsonLoop.IsBoxFrame.norm_gradU_le`,
  `CoreLean.WilsonLoop.IsBoxFrame.norm_gradU_sub_le`:
  the bounds of the first differences, the second one for sites at any distance.
* `CoreLean.WilsonLoop.IsBoxFrame.succ`: a frame in the unit `a_n` is one in the unit `a_{n+1}`;
  `CoreLean.WilsonLoop.IsBoxFrame.of_pred` starts from `a_{j-1}`.

## References

* Core, `prop:second-configuration`(b), `lem:box-gauge`; Supplement, `lem:minimiser-near-point`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports

variable {N : ℕ}

/-! ### The Hölder bound of a frame at any distance, and the next unit -/

section Frame

variable {S : Scales} {G : GaugeGroup N} {n : ℕ} {β t : ℝ} {Λ : Finset (Site S.size)}
  {U : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}
  {x z : Site S.size}

/-- The increment of the first differences at the trivial gauge field. -/
theorem gradIncrement_one (γ : List (Bond S.size)) :
    gradIncrement 1 A x z γ = ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z -
      gradU (S.spacing 0 : ℂ) 1 A i x‖ := by
  have h : (1 : Config N S.size).hol γ = 1 := RelativeAverage.hol_oneC γ
  simp only [gradIncrement, h, Ad_one]

namespace IsBoxFrame

variable (h : IsBoxFrame S G n β t Λ U v A)
include h

/-- `a_n² ‖∇A‖ ≤ t` at the inner sites. -/
theorem norm_gradU_le (hx : IsInnerSite Λ x) :
    S.spacing n ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ t := by
  have := h.unitNorm_le x hx
  have h₀ := mul_nonneg (S.spacing_pos n).le (norm_nonneg fun μ ↦ A μ x)
  rw [unitNorm] at this
  linarith

/-- **The Hölder bound of the first differences at any distance**: beyond the distance `a_n` it
holds with the factor `2`, by the bound of the first differences. -/
theorem norm_gradU_sub_le (hβ : 0 ≤ β) (hx : IsInnerSite Λ x) (hz : IsInnerSite Λ z) :
    S.spacing n ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z -
      gradU (S.spacing 0 : ℂ) 1 A i x‖ ≤ 2 * t * ((d1 x z : ℝ) / S.L ^ n) ^ β := by
  have hLn : (0 : ℝ) < S.L ^ n := pow_pos (by exact_mod_cast S.L_pos) n
  have ht : 0 ≤ t := le_trans (by positivity) (h.norm_gradU_le hx)
  rcases le_or_gt (d1 x z) (S.L ^ n) with hd | hd
  · obtain ⟨γ, hγ⟩ := exists_shortest x z
    have := h.gradIncrement_le x z γ hx hz hγ hd
    rw [gradIncrement_one] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have h₁ : 1 ≤ ((d1 x z : ℝ) / S.L ^ n) ^ β :=
      Real.one_le_rpow ((one_le_div hLn).2 (by exact_mod_cast hd.le)) hβ
    have h₂ := mul_le_mul_of_nonneg_left
      (norm_sub_le (fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i z)
        fun i ↦ gradU (S.spacing 0 : ℂ) 1 A i x)
      (sq_nonneg (S.spacing n))
    have h₃ := h.norm_gradU_le hx
    have h₄ := h.norm_gradU_le hz
    calc _ ≤ 2 * t := h₂.trans (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h₁

/-- **A frame in the unit `a_n` is one in the unit `a_{n+1} = L a_n`**, with the constant
`2 L³ t`. -/
theorem succ (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) :
    IsBoxFrame S G (n + 1) β (2 * S.L ^ 3 * t) Λ U v A := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hL₀ : (0 : ℝ) < S.L := by linarith
  have hs := S.spacing_succ n
  have hL₁ : (S.L : ℝ) ≤ 2 * S.L ^ 3 := by nlinarith [pow_le_pow_right₀ hL (show 1 ≤ 3 by norm_num)]
  have hL₂ : (S.L : ℝ) ^ 2 ≤ 2 * S.L ^ 3 := by
    nlinarith [pow_le_pow_right₀ hL (show 2 ≤ 3 by norm_num)]
  refine ⟨h.gauge_mem, h.form_mem, h.gauge_eq, fun b hb ↦ ?_, fun x hx ↦ ?_,
    fun x z γ hx hz _ _ ↦ ?_⟩
  · rw [hs, mul_assoc]
    exact mul_le_mul hL₁ (h.norm_le b hb) (mul_nonneg (S.spacing_pos n).le (norm_nonneg _))
      (by positivity)
  · refine le_trans ?_ (mul_le_mul hL₂ (h.unitNorm_le x hx)
      (unitNorm_nonneg (S.spacing_pos n).le) (by positivity))
    rw [unitNorm, unitNorm, hs, mul_add, mul_pow, ← mul_assoc, ← mul_assoc]
    have : (S.L : ℝ) ≤ S.L ^ 2 := by nlinarith
    have := S.spacing_pos n
    gcongr
  · have hp : ((d1 x z : ℝ) / S.L ^ n) ^ β ≤ S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) ^ β := by
      have e : (d1 x z : ℝ) / S.L ^ n = S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) := by
        rw [pow_succ]; field_simp
      rw [e, Real.mul_rpow hL₀.le (by positivity)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le hL hβ₁
    rw [gradIncrement_one, hs, mul_pow, mul_assoc]
    calc _ ≤ (S.L : ℝ) ^ 2 * (2 * t * (S.L * ((d1 x z : ℝ) / S.L ^ (n + 1)) ^ β)) := by
          refine mul_le_mul_of_nonneg_left ((h.norm_gradU_sub_le hβ hx hz).trans ?_) (by positivity)
          gcongr
      _ = _ := by ring

/-- A frame with a constant is one with every larger constant. -/
theorem mono_const {t' : ℝ} (ht : t ≤ t') : IsBoxFrame S G n β t' Λ U v A :=
  { h with
    norm_le := fun b hb ↦ (h.norm_le b hb).trans ht
    unitNorm_le := fun x hx ↦ (h.unitNorm_le x hx).trans ht
    gradIncrement_le := fun x z γ hx hz hγ hd ↦ (h.gradIncrement_le x z γ hx hz hγ hd).trans
      (mul_le_mul_of_nonneg_right ht (by positivity)) }

omit h in
/-- A frame in the unit `a_{j-1}`, or `a_0` for `j = 0`, is one in the unit `a_j`. -/
theorem of_pred {j : ℕ} (h : IsBoxFrame S G (j - 1) β t Λ U v A) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (ht : 0 ≤ t) : IsBoxFrame S G j β (2 * S.L ^ 3 * t) Λ U v A := by
  cases j with
  | zero =>
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
    exact h.mono_const (le_mul_of_one_le_left ht (by nlinarith [one_le_pow₀ hL (n := 3)]))
  | succ j => exact h.succ hβ hβ₁ ht

end IsBoxFrame

end Frame

end CoreLean.WilsonLoop
