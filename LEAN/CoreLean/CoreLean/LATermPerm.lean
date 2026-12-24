module

public import CoreLean.LATermRestrict
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-! # The terms of the parameter expansion do not depend on the order of the variables

BALABAN_CORE.tex, `eq:parameter-expansion`: the term `f_σ = ∫_{[0,1]^σ} ∂_σ f` of a function holomorphic near the
polydisc does not depend on the order in which the variables are listed. The term over `a :: l` is the integral over the
variable `a` of the term over `l` of `∂_a g`, or the term over `l` at `s_a = 0` (`term_cons`). The derivatives along two
variables commute at the points where `g` is analytic (`pd_comm`, the symmetry of the second derivative), the terms of
functions agreeing on the open set where `g` is analytic agree on the polydisc (`term_congr_poly`), the updates of
distinct variables commute, and the two integrals over `[0, 1]` of a continuous function on the square commute
(`interval_swap01`, Fubini); so an adjacent transposition does not change the term (`term_swap`), and neither does any
permutation of a list without repetitions (`term_perm`).
* `term_cons`, `pd_comm`, `Dσ_congr_openSet`, `iterInt_congr_poly`, `term_congr_poly`, `interval_swap01`, `term_swap`,
  `term_perm`. -/

open MeasureTheory Set Filter Topology
open scoped Interval ContDiff

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The term over `a :: l`.** -/
lemma term_cons (a : ι) (l : List ι) (σ : Finset ι) (g : (ι → ℂ) → E) (s : ι → ℂ) :
    term (a :: l) σ g s = if a ∈ σ then ∫ t in (0 : ℝ)..1, term l σ (pd a g) (Function.update s a (t : ℂ))
      else term l σ g (Function.update s a 0) := by
  unfold term
  by_cases ha : a ∈ σ <;> simp [Dσ, iterInt, ha]

/-- **The derivatives along two variables commute** at a point where the function is analytic. -/
lemma pd_comm [CompleteSpace E] {g : (ι → ℂ) → E} {x : ι → ℂ} (hg : AnalyticAt ℂ g x) (a b : ι) :
    pd a (pd b g) x = pd b (pd a g) x := by
  have hsymm : IsSymmSndFDerivAt ℂ g x := (hg.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega
  have hd : DifferentiableAt ℂ (fderiv ℂ g) x := hg.fderiv.differentiableAt
  have key : ∀ c d : ι, pd c (pd d g) x = fderiv ℂ (fderiv ℂ g) x (Pi.single c 1) (Pi.single d 1) := by
    intro c d
    unfold pd
    have e : (fun y => fderiv ℂ g y (Pi.single d (1 : ℂ))) =
        (ContinuousLinearMap.apply ℂ E (Pi.single d (1 : ℂ))) ∘ fderiv ℂ g := rfl
    rw [e, fderiv_comp x (ContinuousLinearMap.apply ℂ E _).differentiableAt hd, ContinuousLinearMap.fderiv]
    rfl
  rw [key, key, hsymm]

/-- **`D_σ` of functions agreeing on an open set agree there.** -/
lemma Dσ_congr_openSet {A : Set (ι → ℂ)} (hA : IsOpen A) (σ : Finset ι) (l : List ι) {g₁ g₂ : (ι → ℂ) → E}
    (h : ∀ x ∈ A, g₁ x = g₂ x) : ∀ x ∈ A, Dσ l σ g₁ x = Dσ l σ g₂ x := fun x hx => by
  have hev : g₁ =ᶠ[𝓝 x] g₂ := by
    filter_upwards [hA.mem_nhds hx] with y hy
    exact h y hy
  exact (Dσ_congr_nhds σ l hev).eq_of_nhds

/-- **Iterated integrals of functions agreeing on a polydisc of radii `≥ 1` agree there.** -/
lemma iterInt_congr_poly {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i) (σ : Finset ι) :
    ∀ (l : List ι) {F₁ F₂ : (ι → ℂ) → E}, (∀ x ∈ Poly ρ, F₁ x = F₂ x) →
      ∀ s ∈ Poly ρ, iterInt l σ F₁ s = iterInt l σ F₂ s
  | [], _, _, h, s, hs => h s hs
  | a :: l, F₁, F₂, h, s, hs => by
    simp only [iterInt]
    split_ifs
    · refine intervalIntegral.integral_congr fun t ht => ?_
      refine iterInt_congr_poly hρ σ l h _ (update_mem_poly hs ?_)
      rw [uIcc_of_le zero_le_one] at ht
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans (hρ a)
    · exact iterInt_congr_poly hρ σ l h _ (update_mem_poly hs (by simp; linarith [hρ a]))

/-- **The terms of functions agreeing on an open set containing the polydisc agree on it.** -/
lemma term_congr_poly {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i) {A : Set (ι → ℂ)} (hA : IsOpen A) (hPA : Poly ρ ⊆ A)
    (σ : Finset ι) (l : List ι) {g₁ g₂ : (ι → ℂ) → E} (h : ∀ x ∈ A, g₁ x = g₂ x) {s : ι → ℂ} (hs : s ∈ Poly ρ) :
    term l σ g₁ s = term l σ g₂ s := by
  unfold term
  exact iterInt_congr_poly hρ σ l (fun x hx => Dσ_congr_openSet hA σ l h x (hPA hx)) s hs

/-- **Fubini on the unit square** for a continuous function. -/
lemma interval_swap01 {F : ℝ → ℝ → E} (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1)) :
    ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..1, F t u = ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, F t u := by
  simp only [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

variable [CompleteSpace E]

/-- **An adjacent transposition of two variables does not change the term.** -/
lemma term_swap {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i) (σ : Finset ι) {g : (ι → ℂ) → E}
    (hg : ∀ x ∈ Poly ρ, AnalyticAt ℂ g x) {a b : ι} (hab : a ≠ b) (l : List ι) {s : ι → ℂ} (hs : s ∈ Poly ρ) :
    term (a :: b :: l) σ g s = term (b :: a :: l) σ g s := by
  have hcomm : ∀ (x : ι → ℂ) (z w : ℂ), Function.update (Function.update x a z) b w =
      Function.update (Function.update x b w) a z := fun x z w => Function.update_comm hab z w x
  have hunit : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ∀ i, ‖((t : ℝ) : ℂ)‖ ≤ ρ i := fun t ht i => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.trans (hρ i)
  have hzero : ∀ i, ‖(0 : ℂ)‖ ≤ ρ i := fun i => by simp; linarith [hρ i]
  rw [term_cons, term_cons]
  by_cases ha : a ∈ σ <;> by_cases hb : b ∈ σ
  · -- both variables in `σ`: commute the derivatives and the integrals
    simp only [if_pos ha, if_pos hb]
    simp_rw [term_cons, if_pos ha, if_pos hb]
    -- the open set where `g` is analytic
    set A := {x | AnalyticAt ℂ g x} with hAdef
    have hA : IsOpen A := isOpen_analyticAt ℂ g
    have hPA : Poly ρ ⊆ A := fun x hx => hg x hx
    have hpd : ∀ x ∈ A, pd b (pd a g) x = pd a (pd b g) x := fun x hx => (pd_comm hx b a)
    have hF : ∀ t u : ℝ, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
        term l σ (pd a (pd b g)) (Function.update (Function.update s b (u : ℂ)) a (t : ℂ)) =
          term l σ (pd b (pd a g)) (Function.update (Function.update s a (t : ℂ)) b (u : ℂ)) := fun t u ht hu => by
      rw [← hcomm]
      exact (term_congr_poly hρ hA hPA σ l hpd (update_mem_poly (update_mem_poly hs (hunit t ht a))
        (hunit u hu b))).symm
    -- the integrand is continuous on the square
    have hcont : ContinuousOn (Function.uncurry fun t u : ℝ =>
        term l σ (pd b (pd a g)) (Function.update (Function.update s a (t : ℂ)) b (u : ℂ))) (Icc 0 1 ×ˢ Icc 0 1) := by
      have hDc : ContinuousOn (Dσ l σ (pd b (pd a g))) (Poly ρ) := fun x hx =>
        (analyticAt_Dσ l σ (analyticAt_pd (analyticAt_pd (hg x hx)))).continuousAt.continuousWithinAt
      have hI := continuousOn_iterInt l σ (fun i _ => hρ i) hDc
      refine hI.comp (Continuous.continuousOn ?_) fun p hp => ?_
      · exact ((continuous_const.update a (Complex.continuous_ofReal.comp continuous_fst)).update b
          (Complex.continuous_ofReal.comp continuous_snd))
      · exact update_mem_poly (update_mem_poly hs (hunit p.1 hp.1 a)) (hunit p.2 hp.2 b)
    have hswap := interval_swap01 hcont
    rw [hswap]
    refine intervalIntegral.integral_congr fun u hu => intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at hu ht
    exact (hF t u ht hu).symm
  · simp only [if_pos ha, if_neg hb]
    simp_rw [term_cons, if_pos ha, if_neg hb]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hcomm]
  · simp only [if_neg ha, if_pos hb]
    simp_rw [term_cons, if_neg ha, if_pos hb]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [hcomm]
  · simp only [if_neg ha, if_neg hb]
    simp_rw [term_cons, if_neg ha, if_neg hb]
    rw [hcomm]

/-- **The term does not depend on the order of the variables** of a list without repetitions. -/
theorem term_perm {ρ : ι → ℝ} (hρ : ∀ i, 1 ≤ ρ i) (σ : Finset ι) {l l' : List ι} (hp : l.Perm l')
    (hl : l.Nodup) : ∀ {g : (ι → ℂ) → E}, (∀ x ∈ Poly ρ, AnalyticAt ℂ g x) →
      ∀ {s : ι → ℂ}, s ∈ Poly ρ → term l σ g s = term l' σ g s := by
  have hunit : ∀ t : ℝ, t ∈ Set.uIcc (0 : ℝ) 1 → ∀ i, ‖((t : ℝ) : ℂ)‖ ≤ ρ i := fun t ht i => by
    rw [uIcc_of_le zero_le_one] at ht
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.trans (hρ i)
  induction hp with
  | nil => intro g _ s _; rfl
  | cons x _ ih =>
    intro g hg s hs
    rw [term_cons, term_cons]
    split_ifs
    · refine intervalIntegral.integral_congr fun t ht => ?_
      exact ih (List.nodup_cons.1 hl).2 (fun y hy => analyticAt_pd (hg y hy)) (update_mem_poly hs (hunit t ht x))
    · exact ih (List.nodup_cons.1 hl).2 hg (update_mem_poly hs (by simp; linarith [hρ x]))
  | swap x y l =>
    intro g hg s hs
    have hxy : y ≠ x := by
      intro h
      subst h
      exact (List.nodup_cons.1 hl).1 List.mem_cons_self
    exact term_swap hρ σ hg hxy l hs
  | trans h₁ _ ih₁ ih₂ =>
    intro g hg s hs
    exact (ih₁ hl hg hs).trans (ih₂ (h₁.nodup_iff.1 hl) hg hs)

end ParamExp
end CoreLean
