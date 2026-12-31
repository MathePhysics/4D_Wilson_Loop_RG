module

public import CoreLean.WilsonLoop.Core.PieceExpansion

/-!
# The parameters of the pieces along a family of pairs

Core, `def:term-pieces`(iii): the value of a term at the third configuration is continued from the real pairs. The boundary fields and the sources are multiplied by the parameters, so that the third
configuration of a real pair has its values in the group at real parameters only. Along a family which joins the pair to real pairs the parameters `s` move therefore on the line `Re s + z Im s`, which is `s`
at `z = i` and real at real `z`.
-/

@[expose] public section

open Metric Filter Topology Function

noncomputable section

namespace CoreLean.ParamExp

variable {ι : Type*}

/-- The line through the real parts of the parameters which has the value `s` at `i` (Core, `def:term-pieces`(iii)). -/
def pieceParameterLine (s : Fin 3 → ι → ℂ) (z : ℂ) (j : Fin 3) (a : ι) : ℂ :=
  ((s j a).re : ℂ) + ((s j a).im : ℂ) * z

variable {s : Fin 3 → ι → ℂ}

theorem pieceParameterLine_I (s : Fin 3 → ι → ℂ) : pieceParameterLine s Complex.I = s :=
  funext fun j ↦ funext fun a ↦ Complex.re_add_im (s j a)

/-- A parameter which is zero stays zero. -/
theorem pieceParameterLine_zero {j : Fin 3} {a : ι} (h : s j a = 0) (z : ℂ) : pieceParameterLine s z j a = 0 := by
  simp only [pieceParameterLine, h, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero]

/-- Parameters which are one stay one. -/
theorem pieceParameterLine_one {j : Fin 3} (h : s j = 1) (z : ℂ) : pieceParameterLine s z j = 1 := by
  funext a
  simp only [pieceParameterLine, h, Pi.one_apply, Complex.one_re, Complex.one_im, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero]

/-- On the real axis the parameters are real. -/
theorem pieceParameterLine_im (s : Fin 3 → ι → ℂ) (x : ℝ) (j : Fin 3) (a : ι) : (pieceParameterLine s x j a).im = 0 := by
  simp [pieceParameterLine]

/-- The line is holomorphic in every coordinate. -/
theorem analyticAt_pieceParameterLine (s : Fin 3 → ι → ℂ) (z : ℂ) (j : Fin 3) (a : ι) : AnalyticAt ℂ (fun w ↦ pieceParameterLine s w j a) z :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

/-- The line through updated parameters. -/
theorem pieceParameterLine_update (s : Fin 3 → ι → ℂ) (j : Fin 3) (q : ι → ℂ) (z : ℂ) :
    pieceParameterLine (update s j q) z = update (pieceParameterLine s z) j (pieceParameterLine (fun _ ↦ q) z 0) := by
  funext k a
  by_cases hk : k = j
  · subst hk
    simp only [pieceParameterLine, update_self]
  · simp only [pieceParameterLine, update_of_ne hk]

/-- The line through parameters cut to a set. -/
theorem pieceParameterLine_piecewise (M : Finset ι) [DecidableEq ι] (q : ι → ℂ) (z : ℂ) :
    pieceParameterLine (fun _ ↦ M.piecewise q 0) z 0 = M.piecewise (pieceParameterLine (fun _ ↦ q) z 0) 0 := by
  funext a
  by_cases ha : a ∈ M
  · simp only [pieceParameterLine, Finset.piecewise_eq_of_mem _ _ _ ha]
  · simp only [pieceParameterLine, Finset.piecewise_eq_of_notMem _ _ _ ha, Pi.zero_apply, Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero]

variable [Fintype ι]

/-- On the segment from `-i` to `i` the line stays in the ball. -/
theorem pieceParameterLine_mem_ball {r : ℝ} (hs : s ∈ ball (0 : Fin 3 → ι → ℂ) r) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    pieceParameterLine s (y * Complex.I) ∈ ball (0 : Fin 3 → ι → ℂ) r := by
  rw [mem_ball, dist_zero_right] at hs ⊢
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 fun j ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 fun a ↦ ?_) hs
  refine le_trans ?_ ((norm_le_pi_norm (s j) a).trans (norm_le_pi_norm s j))
  have h : |(s j a).im * y| ≤ |(s j a).im| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hy)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [pieceParameterLine, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.mul_I_re, Complex.mul_I_im, neg_zero, mul_zero,
    add_zero, zero_add]
  exact add_le_add le_rfl (by simpa only [sq] using sq_le_sq.2 h)

/-- At the real points near zero the line stays in the ball. -/
theorem eventually_pieceParameterLine_mem_ball {r : ℝ} (hs : s ∈ ball (0 : Fin 3 → ι → ℂ) r) : ∀ᶠ x : ℝ in 𝓝 0, pieceParameterLine s x ∈ ball (0 : Fin 3 → ι → ℂ) r := by
  have h₀ : pieceParameterLine s ((0 : ℝ) : ℂ) ∈ ball (0 : Fin 3 → ι → ℂ) r := by
    have h := pieceParameterLine_mem_ball (s := s) (r := r) hs (y := 0) ⟨by norm_num, by norm_num⟩
    rwa [Complex.ofReal_zero, zero_mul, ← Complex.ofReal_zero] at h
  have hc : Continuous fun x : ℝ ↦ pieceParameterLine s (x : ℂ) :=
    continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  exact hc.continuousAt.eventually (isOpen_ball.eventually_mem h₀)

/-- At the real points near zero the line stays admissible. -/
theorem eventually_pieceParameterLine_mem {N : Finset ι} [DecidableEq ι] {σ : Fin 3 → Finset ι} {r : ℝ} (hr : 0 < r) (hs : s ∈ admissibleParams N σ r) :
    ∀ᶠ x : ℝ in 𝓝 0, pieceParameterLine s x ∈ admissibleParams N σ r :=
  (eventually_pieceParameterLine_mem_ball (admissibleParams_subset_ball hr hs)).mono fun x hx j ↦
    ⟨(pi_norm_lt_iff hr).1 ((pi_norm_lt_iff hr).1 (mem_ball_zero_iff.1 hx) j), fun a ha ↦ pieceParameterLine_zero ((hs j).2 a ha) _⟩

end CoreLean.ParamExp

end
