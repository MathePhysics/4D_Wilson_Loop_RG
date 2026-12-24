/-
The terms of the expansion in parameters of a product of functions of disjoint groups of parameters (the proof of
`lem:fluctuation-identity`(iii) of BALABAN_CORE.tex: "the derivatives in the parameters of `σ` factorise").
-/
module

public import CoreLean.ParamTermCongr

@[expose] public section

open MeasureTheory Set Metric
open scoped Interval

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]

omit [Fintype ι] in
lemma inv_update {Δ : ι} {h : (ι → ℂ) → 𝔸} (hh : Inv Δ h) (s : ι → ℂ) (z : ℂ) : h (Function.update s Δ z) = h s := by
  have e : Function.update s Δ z = s + (z - s Δ) • Pi.single Δ 1 := by
    funext i
    by_cases hi : i = Δ
    · subst hi; simp
    · simp [hi]
  rw [e]; exact hh s _

lemma inv_Dσ {Δ : ι} (l : List ι) (σ : Finset ι) {h : (ι → ℂ) → 𝔸} (hh : Inv Δ h) : Inv Δ (Dσ l σ h) := by
  induction l generalizing h with
  | nil => exact hh
  | cons a l ih =>
    simp only [Dσ]
    split_ifs
    · exact ih (inv_pd hh a)
    · exact ih hh

omit [Fintype ι] in
lemma inv_iterInt {Δ : ι} (l : List ι) (σ : Finset ι) {F : (ι → ℂ) → 𝔸} (hF : Inv Δ F) (s : ι → ℂ) (z : ℂ) :
    iterInt l σ F (Function.update s Δ z) = iterInt l σ F s := by
  induction l generalizing s with
  | nil => exact inv_update hF s z
  | cons a l ih =>
    have key : ∀ w : ℂ, iterInt l σ F (Function.update (Function.update s Δ z) a w) =
        iterInt l σ F (Function.update s a w) := fun w => by
      by_cases ha : a = Δ
      · subst ha; rw [Function.update_idem]
      · rw [Function.update_comm (Ne.symm ha)]; exact ih _
    simp only [iterInt, key]

lemma pd_mul_of_inv {a : ι} {g₁ g₂ : (ι → ℂ) → 𝔸} (h₂ : Inv a g₂) {p : ι → ℂ} (a₁ : DifferentiableAt ℂ g₁ p)
    (a₂ : DifferentiableAt ℂ g₂ p) : pd a (fun q => g₁ q * g₂ q) p = pd a g₁ p * g₂ p := by
  have h0 : fderiv ℂ g₂ p (Pi.single a 1) = 0 := congrFun (pd_eq_zero_of_inv h₂) p
  unfold pd
  rw [fderiv_fun_mul a₁ a₂]
  show g₁ p • fderiv ℂ g₂ p (Pi.single a 1) + g₂ p • fderiv ℂ g₁ p (Pi.single a 1) = _
  rw [h0, smul_zero, zero_add, smul_eq_mul, mul_comm]

variable [CompleteSpace 𝔸]

/-- The derivatives of a product. -/
lemma Dσ_mul (l : List ι) {σ₁ σ₂ : Finset ι} (hd : Disjoint σ₁ σ₂) {O : Set (ι → ℂ)} (hO : IsOpen O)
    {g g₁ g₂ : (ι → ℂ) → 𝔸} (hg : ∀ p ∈ O, g p = g₁ p * g₂ p) (i₁ : ∀ Δ ∈ σ₂, Inv Δ g₁) (i₂ : ∀ Δ ∈ σ₁, Inv Δ g₂)
    (a₁ : ∀ p ∈ O, AnalyticAt ℂ g₁ p) (a₂ : ∀ p ∈ O, AnalyticAt ℂ g₂ p) :
    ∀ p ∈ O, Dσ l (σ₁ ∪ σ₂) g p = Dσ l σ₁ g₁ p * Dσ l σ₂ g₂ p := by
  induction l generalizing g g₁ g₂ with
  | nil => exact hg
  | cons a l ih =>
    have hpd : ∀ {h : (ι → ℂ) → 𝔸}, (∀ p ∈ O, pd a g p = h p) → ∀ p ∈ O, pd a g p = h p := fun h => h
    have hcg : ∀ p ∈ O, pd a g p = pd a (fun q => g₁ q * g₂ q) p := fun p hp => by
      unfold pd
      rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hp) hg)]
    by_cases h1 : a ∈ σ₁
    · have h2 : a ∉ σ₂ := Finset.disjoint_left.1 hd h1
      simp only [Dσ, Finset.mem_union, h1, h2, true_or, ite_true, ite_false]
      refine ih (fun p hp => ?_) (fun Δ hΔ => inv_pd (i₁ Δ hΔ) a) i₂ (fun p hp => analyticAt_pd (a₁ p hp)) a₂
      rw [hcg p hp, pd_mul_of_inv (i₂ a h1) (a₁ p hp).differentiableAt (a₂ p hp).differentiableAt]
    · by_cases h2 : a ∈ σ₂
      · simp only [Dσ, Finset.mem_union, h1, h2, or_true, ite_true, ite_false]
        refine ih (fun p hp => ?_) i₁ (fun Δ hΔ => inv_pd (i₂ Δ hΔ) a) a₁ fun p hp => analyticAt_pd (a₂ p hp)
        rw [hcg p hp]
        simp only [mul_comm (g₁ _)]
        rw [pd_mul_of_inv (i₁ a h2) (a₂ p hp).differentiableAt (a₁ p hp).differentiableAt]
      · simp only [Dσ, Finset.mem_union, h1, h2, or_self, ite_false]
        exact ih hg i₁ i₂ a₁ a₂

/-- The iterated integrals of a product. -/
lemma iterInt_mul (l : List ι) {σ₁ σ₂ : Finset ι} (hd : Disjoint σ₁ σ₂) {F₁ F₂ : (ι → ℂ) → 𝔸}
    (i₁ : ∀ Δ ∈ σ₂, Inv Δ F₁) (i₂ : ∀ Δ ∈ σ₁, Inv Δ F₂) (c₁ : ContinuousOn F₁ (Poly fun _ => 1))
    (c₂ : ContinuousOn F₂ (Poly fun _ => 1)) (s : ι → ℂ) (hs : s ∈ Poly fun _ => 1) :
    iterInt l (σ₁ ∪ σ₂) (fun q => F₁ q * F₂ q) s = iterInt l σ₁ F₁ s * iterInt l σ₂ F₂ s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Function.update s a (t : ℂ) ∈ Poly fun _ => 1 := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      refine update_mem_poly hs ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
    have hint : ∀ (σ : Finset ι) {F : (ι → ℂ) → 𝔸}, ContinuousOn F (Poly fun _ => 1) →
        IntervalIntegrable (fun t : ℝ => iterInt l σ F (Function.update s a (t : ℂ))) volume 0 1 := fun σ F hF => by
      refine ContinuousOn.intervalIntegrable ((continuousOn_iterInt l σ (fun _ _ => le_rfl) hF).comp ?_ hu)
      exact (continuous_const.update a Complex.continuous_ofReal).continuousOn
    by_cases h1 : a ∈ σ₁
    · have h2 : a ∉ σ₂ := Finset.disjoint_left.1 hd h1
      simp only [iterInt, Finset.mem_union, h1, h2, true_or, ite_true, ite_false]
      have e : ∀ t ∈ Set.uIcc (0 : ℝ) 1, iterInt l (σ₁ ∪ σ₂) (fun q => F₁ q * F₂ q) (Function.update s a (t : ℂ)) =
          iterInt l σ₁ F₁ (Function.update s a (t : ℂ)) * iterInt l σ₂ F₂ s := fun t ht => by
        rw [ih _ (hu t ht), inv_iterInt l σ₂ (i₂ a h1)]
      rw [intervalIntegral.integral_congr e, inv_iterInt l σ₂ (i₂ a h1)]
      have h := ((ContinuousLinearMap.mul ℂ 𝔸).flip (iterInt l σ₂ F₂ s)).intervalIntegral_comp_comm (hint σ₁ c₁)
      exact h
    · by_cases h2 : a ∈ σ₂
      · simp only [iterInt, Finset.mem_union, h1, h2, or_true, ite_true, ite_false]
        have e : ∀ t ∈ Set.uIcc (0 : ℝ) 1, iterInt l (σ₁ ∪ σ₂) (fun q => F₁ q * F₂ q) (Function.update s a (t : ℂ)) =
            iterInt l σ₁ F₁ s * iterInt l σ₂ F₂ (Function.update s a (t : ℂ)) := fun t ht => by
          rw [ih _ (hu t ht), inv_iterInt l σ₁ (i₁ a h2)]
        rw [intervalIntegral.integral_congr e, inv_iterInt l σ₁ (i₁ a h2)]
        exact ((ContinuousLinearMap.mul ℂ 𝔸) (iterInt l σ₁ F₁ s)).intervalIntegral_comp_comm (hint σ₂ c₂)
      · simp only [iterInt, Finset.mem_union, h1, h2, or_self, ite_false]
        exact ih _ (update_mem_poly hs (by rw [norm_zero]; exact zero_le_one))

/-- **The term `f_σ` of a product** `f = g₁g₂` on the open polydisc of a radius `R > 1`, where `g₁` does not depend on the
parameters of `σ₂` and `g₂` not on those of `σ₁`. -/
theorem term_mul (l : List ι) {σ₁ σ₂ : Finset ι} (hd : Disjoint σ₁ σ₂) {R : ℝ} (hR : 1 < R) {g g₁ g₂ : (ι → ℂ) → 𝔸}
    (hga : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g p)
    (a₁ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g₁ p) (a₂ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g₂ p)
    (hg : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → (∀ i, i ∉ σ₁ ∪ σ₂ → p i = 0) → g p = g₁ p * g₂ p)
    (i₁ : ∀ Δ ∈ σ₂, Inv Δ g₁) (i₂ : ∀ Δ ∈ σ₁, Inv Δ g₂) :
    term l (σ₁ ∪ σ₂) g 0 = term l σ₁ g₁ 0 * term l σ₂ g₂ 0 := by
  have e0 := term_congr_on l (σ₁ ∪ σ₂) hR hga (fun p hp => (a₁ p hp).mul (a₂ p hp)) hg
  have e1 : term l (σ₁ ∪ σ₂) (g₁ * g₂) 0 = term l (σ₁ ∪ σ₂) (fun q => g₁ q * g₂ q) 0 := rfl
  rw [e0, e1]
  obtain ⟨O, hOe⟩ : ∃ O : Set (ι → ℂ), O = Set.pi univ fun _ => ball (0 : ℂ) R := ⟨_, rfl⟩
  have hO : IsOpen O := by rw [hOe]; exact isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  have hmem : ∀ p : ι → ℂ, p ∈ O ↔ ∀ i, ‖p i‖ < R := fun p => by
    simp only [hOe, Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hD := Dσ_mul l hd hO (g := fun q => g₁ q * g₂ q) (fun _ _ => rfl) i₁ i₂ (fun p hp => a₁ p ((hmem p).1 hp))
    fun p hp => a₂ p ((hmem p).1 hp)
  have hP : ∀ p ∈ Poly (fun _ : ι => (1 : ℝ)), ∀ i, ‖p i‖ < R := fun p hp i => (hp i).trans_lt hR
  unfold term
  rw [iterInt_congr_on l (σ₁ ∪ σ₂) (F₂ := fun q => Dσ l σ₁ g₁ q * Dσ l σ₂ g₂ q)
    (fun q hq1 _ => hD q ((hmem q).2 fun i => (hq1 i).trans_lt hR)) 0 (fun i => by simp) fun i _ => rfl]
  exact iterInt_mul l hd (fun Δ hΔ => inv_Dσ l σ₁ (i₁ Δ hΔ)) (fun Δ hΔ => inv_Dσ l σ₂ (i₂ Δ hΔ))
    (fun p hp => (analyticAt_Dσ l σ₁ (a₁ p (hP p hp))).continuousAt.continuousWithinAt)
    (fun p hp => (analyticAt_Dσ l σ₂ (a₂ p (hP p hp))).continuousAt.continuousWithinAt) 0 fun i => by simp

end ParamExp
end CoreLean

end
