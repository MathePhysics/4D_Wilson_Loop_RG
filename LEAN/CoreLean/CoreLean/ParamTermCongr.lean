module

public import CoreLean.ParameterExpansion

@[expose] public section

/-!
# The term `f_σ` depends only on `f` at the points which vanish outside `σ`

`term_congr_on`: if `f₁` and `f₂` are holomorphic on the open polydisc of a radius `R > 1` and agree at its points which
vanish outside `σ`, then `f₁,σ = f₂,σ`: the derivatives in the variables of `σ` agree at these points
(`Dσ_congr_on`), and the iterated integral evaluates them at points of the closed unit polydisc which vanish outside
`σ` (`iterInt_congr_on`). This is the statement of the core that `l_{b,σ}` is formed from the values of `l_b` at the
`s` which vanish outside `σ`.
-/

open MeasureTheory Set Metric
open scoped Interval

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma iterInt_congr_on (l : List ι) (σ : Finset ι) {F₁ F₂ : (ι → ℂ) → E}
    (hF : ∀ q : ι → ℂ, (∀ i, ‖q i‖ ≤ 1) → (∀ i ∉ σ, q i = 0) → F₁ q = F₂ q) (s : ι → ℂ)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) (hs0 : ∀ i ∉ σ, s i = 0) : iterInt l σ F₁ s = iterInt l σ F₂ s := by
  induction l generalizing s with
  | nil => exact hF s hs1 hs0
  | cons a l ih =>
    by_cases ha : a ∈ σ
    · simp only [iterInt, ha, ite_true]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      refine ih _ (fun i => ?_) (fun i hi => ?_)
      · by_cases h : i = a
        · subst h; simp only [Function.update_self, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg ht.1]; exact ht.2
        · rw [Function.update_of_ne h]; exact hs1 i
      · have : i ≠ a := fun h => hi (h ▸ ha)
        rw [Function.update_of_ne this]; exact hs0 i hi
    · simp only [iterInt, ha, ite_false]
      refine ih _ (fun i => ?_) (fun i hi => ?_)
      · by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hs1 i
      · by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hs0 i hi

/-- **`f_σ` depends only on the values of `f` at the points which vanish outside `σ`.** -/
theorem term_congr_on [Fintype ι] [CompleteSpace E] (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R)
    {f₁ f₂ : (ι → ℂ) → E} (h₁ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ f₁ p)
    (h₂ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ f₂ p)
    (heq : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → (∀ i ∉ σ, p i = 0) → f₁ p = f₂ p) :
    term l σ f₁ 0 = term l σ f₂ 0 := by
  set O : Set (ι → ℂ) := Set.pi univ fun _ => ball (0 : ℂ) R
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  have hmem : ∀ p : ι → ℂ, p ∈ O ↔ ∀ i, ‖p i‖ < R := fun p => by
    simp only [O, Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hD := Dσ_congr_on l hO (fun p hp => h₁ p ((hmem p).1 hp)) (fun p hp => h₂ p ((hmem p).1 hp))
    (fun p hp hV => heq p ((hmem p).1 hp) hV)
  unfold term
  refine iterInt_congr_on l σ (fun q hq1 hq0 => hD q ((hmem q).2 fun i => (hq1 i).trans_lt hR) hq0) 0
    (fun i => by simp) (fun i _ => rfl)

end ParamExp

end CoreLean
