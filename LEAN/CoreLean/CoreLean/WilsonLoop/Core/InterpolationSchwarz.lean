/-
# A Holomorphic Family against Its Linear Interpolation

Let `f` be holomorphic on the disc of radius `R > 2` about `0`, with `f(0) = 0` and `‖f‖ ≤ M`. For `0 ≤ t ≤ 1` the value `f(t)` differs from `t f(1)` by at most `4 t (1 - t) M / R²`.

The estimate is applied at one site to the form of the minimiser at the data `e^{izB}V` (Core, `eq:moved-minimiser`), which is holomorphic in `z`. The bound `M` at the site is of the size `R` times the size of the form there, so that the error is `1/R` times this size on every layer.

* `norm_sub_smul_apply_one_le`: **the estimate**.
-/
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

open Metric Set
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A holomorphic family against its linear interpolation** (the lemma of Schwarz, applied to `f(z)/z` about `1`). -/
theorem norm_sub_smul_apply_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {R M : ℝ} (hR : 2 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (h0 : f 0 = 0) (hM : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ M) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖f (t : ℂ) - (t : ℂ) • f 1‖ ≤ 4 * (t * (1 - t)) * (M / R ^ 2) := by
  have hR₀ : 0 < R := by linarith only [hR]
  have hR₁ : 0 < R - 1 := by linarith only [hR]
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (mem_ball_self hR₀))
  have hmaps : MapsTo f (ball (0 : ℂ) R) (closedBall (f 0) M) := fun z hz ↦ by
    rw [h0, mem_closedBall_zero_iff]
    exact hM z hz
  have hg : DifferentiableOn ℂ (dslope f 0) (ball (0 : ℂ) R) :=
    (Complex.differentiableOn_dslope (f := f) (s := ball (0 : ℂ) R) (c := 0) (ball_mem_nhds (0 : ℂ) hR₀)).2 hf
  have hgM : ∀ z ∈ ball (0 : ℂ) R, ‖dslope f 0 z‖ ≤ M / R := fun z hz ↦
    Complex.norm_dslope_le_div_of_mapsTo_ball (f := f) (c := 0) (R₁ := R) (R₂ := M) hf hmaps hz
  have hsub : ball (1 : ℂ) (R - 1) ⊆ ball (0 : ℂ) R :=
    ball_subset_ball' (x := (1 : ℂ)) (y := 0) (ε₁ := R - 1) (ε₂ := R) (by rw [dist_zero_right, norm_one]; linarith only)
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := hsub (mem_ball_self hR₁)
  have hmaps' : MapsTo (dslope f 0) (ball (1 : ℂ) (R - 1)) (closedBall (dslope f 0 1) (2 * (M / R))) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have h₁ : ‖dslope f 0 z‖ ≤ M / R := hgM z (hsub hz)
    have h₂ : ‖dslope f 0 1‖ ≤ M / R := hgM 1 h1
    exact (norm_sub_le (dslope f 0 z) (dslope f 0 1)).trans (by linarith only [h₁, h₂])
  have hdist : dist (t : ℂ) 1 = 1 - t := by
    rw [dist_eq_norm, norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 ht₁)]
  have htmem : (t : ℂ) ∈ ball (1 : ℂ) (R - 1) := by
    rw [mem_ball, hdist]
    linarith only [hR, ht₀]
  have hS : ‖dslope f 0 (t : ℂ) - dslope f 0 1‖ ≤ 2 * (M / R) / (R - 1) * (1 - t) := by
    have h : dist (dslope f 0 (t : ℂ)) (dslope f 0 1) ≤ 2 * (M / R) / (R - 1) * dist (t : ℂ) 1 :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := dslope f 0) (c := 1) (R₁ := R - 1) (R₂ := 2 * (M / R)) (hg.mono hsub) hmaps' htmem
    rwa [dist_eq_norm, hdist] at h
  have hq : 2 * (M / R) / (R - 1) ≤ 4 * (M / R ^ 2) := by
    rw [div_le_iff₀ hR₁]
    have h : 4 * (M / R ^ 2) * (R - 1) = 2 * (M / R) + 2 * (M / R ^ 2) * (R - 2) := by
      field_simp
      ring
    have h' : 0 ≤ 2 * (M / R ^ 2) * (R - 2) := mul_nonneg (by positivity) (by linarith only [hR])
    linarith only [h, h']
  have hft : f (t : ℂ) = (t : ℂ) • dslope f 0 (t : ℂ) := by
    have h : ((t : ℂ) - 0) • dslope f 0 (t : ℂ) = f (t : ℂ) - f 0 := sub_smul_dslope f 0 (t : ℂ)
    rw [h0, sub_zero, sub_zero] at h
    exact h.symm
  have hf1 : f 1 = dslope f 0 1 := by
    have h : ((1 : ℂ) - 0) • dslope f 0 1 = f 1 - f 0 := sub_smul_dslope f 0 1
    rw [h0, sub_zero, sub_zero, one_smul] at h
    exact h.symm
  calc ‖f (t : ℂ) - (t : ℂ) • f 1‖ = t * ‖dslope f 0 (t : ℂ) - dslope f 0 1‖ := by
        rw [hft, hf1, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht₀]
    _ ≤ t * (2 * (M / R) / (R - 1) * (1 - t)) := mul_le_mul_of_nonneg_left hS ht₀
    _ ≤ t * (4 * (M / R ^ 2) * (1 - t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (sub_nonneg.2 ht₁)) ht₀
    _ = 4 * (t * (1 - t)) * (M / R ^ 2) := by ring

end CoreLean.WilsonLoop
