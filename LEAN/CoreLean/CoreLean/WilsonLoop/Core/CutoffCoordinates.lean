module

public import CoreLean.Lattice
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.SmoothStep
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Coordinates of the torus with a cut-off

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The data of the affine field": the affine field on the torus of the side `n` is multiplied by a cut-off function `χ`, which is one near the cell and vanishes near the seam. The proof needs bounds of the first and of the second differences of `χ` (`C/n` and `C/n²`), so that `∂^*∂(χL)` is at most `C/n`.

The function `χ` is a product of smooth steps in the coordinates. A function `g(v(x)/n)`, `v(x)` the coordinates of `x` in `(-n/2, n/2]` and `g` smooth on `ℝ⁴` and zero if one coordinate is at least `3/8`, has no jump at the seam, and its differences are those of `g`.

* `exists_diff_bounds`: the bounds of the differences of such a function.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean.WilsonLoop

/-- The coordinates of a site in `(-n/2, n/2]`, in units of the side of the torus. -/
def relCoord {n : ℕ} (x : Site n) : Fin 4 → ℝ := fun i ↦ ((x i).valMinAbs : ℝ) / n

/-- A continuously differentiable function with a compact support is Lipschitz continuous. -/
theorem exists_norm_add_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin 4 → ℝ) → F} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s u, ‖f (s + u) - f s‖ ≤ C * ‖u‖ := by
  obtain ⟨C, h⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  refine ⟨C, (norm_nonneg _).trans (h 0), fun s u ↦ ?_⟩
  have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun x _ ↦ hf.differentiable one_ne_zero x) (fun x _ ↦ h x) (mem_univ s) (mem_univ (s + u))
  rwa [add_sub_cancel_left] at h1

/-- **A smooth function with a compact support has bounded differences of the first and the second order.** -/
theorem exists_bounds_of_contDiff {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (hs : HasCompactSupport g) :
    ∃ C : ℝ, 0 < C ∧ (∀ s, |g s| ≤ C) ∧ (∀ s u, |g (s + u) - g s| ≤ C * ‖u‖) ∧ ∀ s u w, |g (s + u + w) - g (s + u) - g (s + w) + g s| ≤ C * ‖u‖ * ‖w‖ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  obtain ⟨C₀, h₀⟩ := hs.exists_bound_of_continuous hg.continuous
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_add_sub_le hg1 hs
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_add_sub_le hd (hs.fderiv (𝕜 := ℝ))
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (h₀ 0)
  have hdiff : Differentiable ℝ g := hg1.differentiable one_ne_zero
  refine ⟨C₀ + C₁ + C₂ + 1, by linarith only [hC₀, hC₁, hC₂], fun s ↦ (h₀ s).trans (by linarith only [hC₁, hC₂]), fun s u ↦ (h₁ s u).trans (mul_le_mul_of_nonneg_right (by linarith only [hC₀, hC₂]) (norm_nonneg u)), fun s u w ↦ ?_⟩
  -- the difference in the direction `w` of the difference in the direction `u`
  have hD : ∀ x, HasFDerivAt (fun x ↦ g (x + u) - g x) (fderiv ℝ g (x + u) - fderiv ℝ g x) x := fun x ↦
    ((hasFDerivAt_comp_add_right u).2 (hdiff (x + u)).hasFDerivAt).sub (hdiff x).hasFDerivAt
  have h := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (fun x _ ↦ (hD x).hasFDerivWithinAt) (fun x _ ↦ h₂ x u) (mem_univ s) (mem_univ (s + w))
  rw [add_sub_cancel_left, Real.norm_eq_abs] at h
  have e : g (s + u + w) - g (s + u) - g (s + w) + g s = g (s + w + u) - g (s + w) - (g (s + u) - g s) := by
    rw [add_right_comm s u w]
    ring
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hC₀, hC₁]) (norm_nonneg u)) (norm_nonneg w))

/-- The coordinates of a site which is moved by at most two steps in each direction are those of the site with the move added, or one coordinate of both is at least `3/8`. -/
theorem relCoord_add {n : ℕ} [NeZero n] (hn : 16 ≤ n) (x : Site n) (e : Fin 4 → ℤ) (he : ∀ i, |e i| ≤ 2) :
    relCoord (fun i ↦ x i + (e i : ZMod n)) = relCoord x + (fun i ↦ (e i : ℝ) / n) ∨
      (∃ i, 3 / 8 ≤ |relCoord (fun i ↦ x i + (e i : ZMod n)) i|) ∧ ∃ i, 3 / 8 ≤ |(relCoord x + fun i ↦ (e i : ℝ) / n) i| := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases h : ∀ i, (x i + (e i : ZMod n)).valMinAbs = (x i).valMinAbs + e i
  · refine Or.inl (funext fun i ↦ ?_)
    simp only [relCoord, Pi.add_apply, h i]
    push_cast
    ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h1 := ZMod.valMinAbs_mem_Ioc (x i + (e i : ZMod n))
    have h2 := ZMod.valMinAbs_mem_Ioc (x i)
    have h3 := abs_le.1 (he i)
    -- the two integers are congruent and different
    have hcong : ((n : ℤ)) ∣ (x i).valMinAbs + e i - (x i + (e i : ZMod n)).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact sub_self _
    obtain ⟨q, hq⟩ := hcong
    have hq0 : q ≠ 0 := fun h0 ↦ hi (by rw [h0, mul_zero] at hq; omega)
    rw [mem_Ioc] at h1 h2
    have h4 : (3 : ℤ) * n ≤ 8 * |(x i + (e i : ZMod n)).valMinAbs| ∧ (3 : ℤ) * n ≤ 8 * |(x i).valMinAbs + e i| := by
      have hn' : (16 : ℤ) ≤ n := by exact_mod_cast hn
      rcases lt_or_gt_of_ne hq0 with hlt | hgt
      · have h5 : (n : ℤ) * q ≤ -n := by
          have := mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (by omega : (0 : ℤ) ≤ n)
          linarith only [this]
        constructor
        · have := le_abs_self (x i + (e i : ZMod n)).valMinAbs
          omega
        · have := neg_abs_le ((x i).valMinAbs + e i)
          omega
      · have h5 : (n : ℤ) ≤ n * q := by
          have := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (by omega : (0 : ℤ) ≤ n)
          linarith only [this]
        constructor
        · have := neg_abs_le (x i + (e i : ZMod n)).valMinAbs
          omega
        · have := le_abs_self ((x i).valMinAbs + e i)
          omega
    have h5 : ∀ m : ℤ, (3 : ℤ) * n ≤ 8 * |m| → (3 : ℝ) / 8 ≤ |(m : ℝ) / n| := fun m hm ↦ by
      have h6 : (3 : ℝ) * n ≤ 8 * |(m : ℝ)| := by exact_mod_cast hm
      rw [abs_div, abs_of_pos hn0, le_div_iff₀ hn0]
      linarith only [h6]
    refine Or.inr ⟨⟨i, h5 _ h4.1⟩, i, ?_⟩
    have h6 := h5 _ h4.2
    simp only [relCoord, Pi.add_apply]
    rwa [← add_div, ← Int.cast_add]

/-- **The differences on the torus of a smooth function with a cut-off**: let `g` be smooth on `ℝ⁴` and zero if one coordinate is at least `3/8`. Then the differences of the first and the second order of `g(v(x)/n)` are at most `C/n` and `C/n²`. -/
theorem exists_diff_bounds {g : (Fin 4 → ℝ) → ℝ} (hg : ContDiff ℝ 2 g) (h0 : ∀ s, (∃ i, 3 / 8 ≤ |s i|) → g s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 16 ≤ n → (∀ x : Site n, |g (relCoord x)| ≤ C) ∧
      (∀ (x : Site n) μ, |g (relCoord (x + unit n μ)) - g (relCoord x)| ≤ C / n) ∧
      ∀ (x : Site n) μ ν, |g (relCoord (x + unit n μ + unit n ν)) - g (relCoord (x + unit n μ)) - g (relCoord (x + unit n ν)) + g (relCoord x)| ≤ C / n ^ 2 := by
  have hs : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 4 → ℝ) (3 / 8)) fun s hs ↦ h0 s ?_
    by_contra! h
    exact hs (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ (h i).le))
  obtain ⟨C, hC, hb₀, hb₁, hb₂⟩ := exists_bounds_of_contDiff hg hs
  refine ⟨C, hC, fun n _ hn ↦ ⟨fun x ↦ hb₀ _, fun x μ ↦ ?_, fun x μ ν ↦ ?_⟩⟩
  all_goals
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hshift : ∀ e : Fin 4 → ℤ, (∀ i, |e i| ≤ 2) → g (relCoord (fun i ↦ x i + (e i : ZMod n))) = g (relCoord x + fun i ↦ (e i : ℝ) / n) := fun e he ↦ by
      rcases relCoord_add hn x e he with h | ⟨h, h'⟩
      · rw [h]
      · rw [h0 _ h, h0 _ h']
    have hu : ∀ μ, ‖(fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ℝ) / n : Fin 4 → ℝ)‖ ≤ 1 / n := fun μ ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn0]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      by_cases h : i = μ
      · subst h; simp
      · simp [h]
    have hx1 : ∀ μ, x + unit n μ = fun i ↦ x i + (((Pi.single μ 1 : Fin 4 → ℤ) i : ℤ) : ZMod n) := fun μ ↦ by
      funext i
      by_cases h : i = μ
      · subst h; simp [unit]
      · simp [unit, h]
    have hs1 : ∀ μ, g (relCoord (x + unit n μ)) = g (relCoord x + fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ℝ) / n) := fun μ ↦ by
      rw [hx1]
      refine hshift _ fun i ↦ ?_
      by_cases h : i = μ
      · subst h; simp
      · simp [h]
  · rw [hs1]
    refine (hb₁ _ _).trans ((mul_le_mul_of_nonneg_left (hu μ) hC.le).trans_eq ?_)
    ring
  · have hs2 : g (relCoord (x + unit n μ + unit n ν)) = g (relCoord x + (fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ℝ) / n) + fun i ↦ ((Pi.single ν 1 : Fin 4 → ℤ) i : ℝ) / n) := by
      have h1 : x + unit n μ + unit n ν = fun i ↦ x i + (((Pi.single μ 1 + Pi.single ν 1 : Fin 4 → ℤ) i : ℤ) : ZMod n) := by
        funext i
        have e1 := congrFun (hx1 μ) i
        have e2 := congrFun (hx1 ν) i
        simp only [Pi.add_apply] at e1 e2 ⊢
        push_cast
        linear_combination e1 + e2
      rw [h1, hshift]
      · congr 1
        funext i
        simp only [Pi.add_apply]
        push_cast
        ring
      · intro i
        have h2 : ∀ ρ : Fin 4, |(Pi.single ρ 1 : Fin 4 → ℤ) i| ≤ 1 := fun ρ ↦ by
          by_cases h : i = ρ
          · subst h; simp
          · simp [h]
        exact (abs_add_le _ _).trans (add_le_add (h2 μ) (h2 ν))
    rw [hs2, hs1, hs1]
    refine (hb₂ _ _ _).trans ?_
    calc C * ‖(fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ℝ) / n : Fin 4 → ℝ)‖ * ‖(fun i ↦ ((Pi.single ν 1 : Fin 4 → ℤ) i : ℝ) / n : Fin 4 → ℝ)‖
        ≤ C * (1 / n) * (1 / n) := mul_le_mul (mul_le_mul_of_nonneg_left (hu μ) hC.le) (hu ν) (norm_nonneg _) (by positivity)
      _ = C / n ^ 2 := by ring

end CoreLean.WilsonLoop

end
