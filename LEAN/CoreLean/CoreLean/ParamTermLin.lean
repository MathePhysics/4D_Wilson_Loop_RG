module

public import CoreLean.ParamTermCongr

@[expose] public section

/-!
# The term `f_σ` is linear in `f`

* `term_clm`: the term of a function composed with a continuous linear map.
* `term_linRel`: a linear relation between functions which are holomorphic on a polydisc of a radius `R > 1` holds for
  their terms, if it holds on the polydisc.
-/

open Set MeasureTheory Filter
open scoped Topology Interval

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']

/-- The term `f_σ` of a function composed with a linear map. -/
theorem term_clm (T : E →L[ℂ] E') (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R) {g : (ι → ℂ) → E}
    (hg : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g p) : term l σ (fun p => T (g p)) 0 = T (term l σ g 0) := by
  have hP : ∀ p ∈ Poly (fun _ : ι => (1 : ℝ)), ∀ i, ‖p i‖ < R := fun p hp i => (hp i).trans_lt hR
  obtain ⟨O, hOe⟩ : ∃ O : Set (ι → ℂ), O = Set.pi univ fun _ => Metric.ball (0 : ℂ) R := ⟨_, rfl⟩
  have hO : IsOpen O := by rw [hOe]; exact isOpen_set_pi finite_univ fun _ _ => Metric.isOpen_ball
  have hmem : ∀ p : ι → ℂ, p ∈ O ↔ ∀ i, ‖p i‖ < R := fun p => by
    simp only [hOe, Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hD : ∀ (l : List ι) {g : (ι → ℂ) → E} {h : (ι → ℂ) → E'}, (∀ p ∈ O, AnalyticAt ℂ g p) → (∀ p ∈ O, h p = T (g p)) →
      ∀ p ∈ O, Dσ l σ h p = T (Dσ l σ g p) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons a l ih =>
      intro g h hg hh
      simp only [Dσ]
      split_ifs
      · refine ih (fun p hp => analyticAt_pd (hg p hp)) fun p hp => ?_
        unfold pd
        rw [Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_of_mem (hO.mem_nhds hp) hh)]
        have h1 := (T.hasFDerivAt.comp p (hg p hp).differentiableAt.hasFDerivAt).fderiv
        exact congrArg (fun B : (ι → ℂ) →L[ℂ] E' => B (Pi.single a 1)) h1
      · exact ih hg hh
  have hI : ∀ (l : List ι) {F : (ι → ℂ) → E}, ContinuousOn F (Poly fun _ => 1) → ∀ s ∈ Poly (fun _ : ι => (1 : ℝ)),
      iterInt l σ (fun p => T (F p)) s = T (iterInt l σ F s) := by
    intro l F hF
    induction l with
    | nil => exact fun _ _ => rfl
    | cons a l ih =>
      intro s hs
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Function.update s a (t : ℂ) ∈ Poly fun _ => 1 := fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht
        refine update_mem_poly hs ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
      simp only [iterInt]
      split_ifs
      · rw [intervalIntegral.integral_congr fun t ht => ih _ (hu t ht)]
        refine T.intervalIntegral_comp_comm (ContinuousOn.intervalIntegrable
          ((continuousOn_iterInt l σ (fun _ _ => le_rfl) hF).comp ?_ hu))
        exact (continuous_const.update a Complex.continuous_ofReal).continuousOn
      · exact ih _ (update_mem_poly hs (by rw [norm_zero]; exact zero_le_one))
  unfold term
  rw [iterInt_congr_on l σ (F₂ := fun q => T (Dσ l σ g q)) (fun q hq1 _ => hD l (fun p hp => hg p ((hmem p).1 hp)) (fun _ _ => rfl) q
    ((hmem q).2 fun i => (hq1 i).trans_lt hR)) 0 (fun i => by simp) fun i _ => rfl]
  exact hI l (fun p hp => (analyticAt_Dσ l σ (hg p (hP p hp))).continuousAt.continuousWithinAt) 0 fun i => by simp

omit [CompleteSpace E] [CompleteSpace E'] in
/-- **A linear relation between functions on the polydisc holds for the terms `f_σ`.** -/
theorem term_linRel {κ : Type*} (s : Finset κ) (c : κ → ℂ) (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R)
    (g : κ → (ι → ℂ) → ℂ) (hg : ∀ k ∈ s, ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ (g k) p)
    (h0 : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → ∑ k ∈ s, c k * g k p = 0) : ∑ k ∈ s, c k * term l σ (g k) 0 = 0 := by
  obtain ⟨f, hf⟩ : ∃ f : (ι → ℂ) → s → ℂ, f = fun p k => g k.1 p := ⟨_, rfl⟩
  have hfa : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ f p := fun p hp => by
    rw [hf]; exact AnalyticAt.pi fun k => hg k.1 k.2 p hp
  obtain ⟨T, hT⟩ : ∃ T : (s → ℂ) →L[ℂ] ℂ, ∀ v, T v = ∑ k : s, c k.1 * v k :=
    ⟨∑ k : s, c k.1 • ContinuousLinearMap.proj k, fun v => by simp⟩
  have hTf : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → T (f p) = 0 := fun p hp => by
    rw [hT, hf]; exact (Finset.sum_coe_sort s fun k => c k * g k p).trans (h0 p hp)
  -- the terms of the coordinates
  have h1 : ∀ k : s, term l σ (g k.1) 0 = term l σ f 0 k := fun k => by
    have h := term_clm (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : s => ℂ) k) l σ hR hfa
    rw [hf] at h ⊢; exact h
  have h2 : term l σ (fun p => T (f p)) 0 = (0 : ℂ) := by
    refine (term_congr_on l σ hR (f₁ := fun p => T (f p)) (f₂ := fun p => (0 : (s → ℂ) →L[ℂ] ℂ) (f p))
      (fun p hp => (T.analyticAt _).comp (hfa p hp)) (fun p hp => analyticAt_const) fun p hp _ => hTf p hp).trans ?_
    exact (term_clm (0 : (s → ℂ) →L[ℂ] ℂ) l σ hR hfa).trans rfl
  rw [← Finset.sum_coe_sort s fun k => c k * term l σ (g k) 0, Finset.sum_congr rfl fun k _ => congrArg (c k.1 * ·) (h1 k), ← hT,
    ← term_clm T l σ hR hfa, h2]

end ParamExp
end CoreLean
