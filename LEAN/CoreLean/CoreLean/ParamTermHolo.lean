module

public import CoreLean.ParameterExpansion
public import CoreLean.AnalyticIntegral
public import Mathlib.RingTheory.Finiteness.Prod

@[expose] public section

/-!
# The term `f_σ` of a family `f(w, ·)` is holomorphic in `w`

Let `O ⊆ W × ℂ^ι` be open and *stable*: with `(w, s)` it contains `(w, s')` for every `s'` which differs from `s` in
one coordinate, there of a modulus at most `1`. Let `F` be holomorphic on `O`. Then:

* `pd_holo`: `(w, s) ↦ ∂F(w, ·)/∂s(a)` at `s` is holomorphic on `O`: it is `DF(w, s)(0, e_a)`, and the derivative of a
  holomorphic map is holomorphic;
* `Dσ_holo`: so are the iterated derivatives `D_σF(w, ·)`, by induction;
* `integral_holo`: `(w, s) ↦ ∫₀¹ F(w, s[a ↦ t]) dt` is holomorphic on `O`, by `analyticAt_integral`: about a point of
  `O` a closed ball lies in `O`, the points `(w, s[a ↦ t])`, `t ∈ [0, 1]`, of the closed ball form a compact subset of
  `O` (`W` being of finite dimension), on which `F` is bounded;
* `iterInt_holo`: so is the iterated integral `(w, s) ↦ ∫_{[0,1]^σ} F(w, ·)`, by induction;
* `term_holo`: `w ↦ f_σ` of `f = F(w, ·)` is holomorphic at every `w` with `(w, 0) ∈ O`.
-/

open MeasureTheory Set Metric Filter Topology

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A set of pairs `(w, s)` which is stable under changing one coordinate of `s` to a number of modulus at most `1`. -/
def StableSet (O : Set (W × (ι → ℂ))) : Prop :=
  ∀ p ∈ O, ∀ (a : ι) (z : ℂ), ‖z‖ ≤ 1 → (p.1, Function.update p.2 a z) ∈ O

/-- The map `(w, s) ↦ (w, s[a ↦ z])` is holomorphic. -/
lemma analyticAt_update (a : ι) (z : ℂ) (p : W × (ι → ℂ)) :
    AnalyticAt ℂ (fun q : W × (ι → ℂ) => (q.1, Function.update q.2 a z)) p := by
  refine analyticAt_fst.prod ?_
  rw [analyticAt_pi_iff]
  intro i
  by_cases h : i = a
  · subst h
    simp only [Function.update_self]
    exact analyticAt_const
  · simp only [Function.update_of_ne h]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt _ |>.comp analyticAt_snd

omit [DecidableEq ι] in
/-- **The partial derivatives are holomorphic in both variables.** -/
lemma pd_holo [DecidableEq ι] {O : Set (W × (ι → ℂ))} (hO : IsOpen O) {F : W × (ι → ℂ) → E}
    (hF : AnalyticOnNhd ℂ F O) (a : ι) :
    AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) => pd a (fun s => F (p.1, s)) p.2) O := by
  intro p hp
  have heq : ∀ q ∈ O, pd a (fun s => F (q.1, s)) q.2 = fderiv ℂ F q (0, Pi.single a 1) := fun q hq => by
    have hin : HasFDerivAt (fun s : ι → ℂ => (q.1, s))
        ((0 : (ι → ℂ) →L[ℂ] W).prod (ContinuousLinearMap.id ℂ (ι → ℂ))) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hcomp := (hF q hq).differentiableAt.hasFDerivAt.comp q.2 hin
    unfold pd
    rw [show (fun s => F (q.1, s)) = F ∘ fun s : ι → ℂ => (q.1, s) from rfl, hcomp.fderiv]
    rfl
  have hD : AnalyticAt ℂ (fun q => fderiv ℂ F q (0, Pi.single a 1)) p :=
    ((ContinuousLinearMap.apply ℂ E ((0 : W), (Pi.single a 1 : ι → ℂ))).analyticAt _).comp (hF.fderiv p hp)
  exact hD.congr (Filter.eventually_of_mem (hO.mem_nhds hp) fun q hq => (heq q hq).symm)

omit [DecidableEq ι] in
/-- **The iterated derivatives are holomorphic in both variables.** -/
lemma Dσ_holo [DecidableEq ι] {O : Set (W × (ι → ℂ))} (hO : IsOpen O) (l : List ι) (σ : Finset ι) :
    ∀ {F : W × (ι → ℂ) → E}, AnalyticOnNhd ℂ F O →
      AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) => Dσ l σ (fun s => F (p.1, s)) p.2) O := by
  induction l with
  | nil => intro F hF; exact hF
  | cons a l ih =>
    intro F hF
    by_cases ha : a ∈ σ
    · simp only [Dσ, ha, ite_true]
      exact ih (F := fun q => pd a (fun s => F (q.1, s)) q.2) (pd_holo hO hF a)
    · simp only [Dσ, ha, ite_false]
      exact ih hF

omit [DecidableEq ι] in
/-- **The integral over one coordinate is holomorphic in both variables.** -/
lemma integral_holo [DecidableEq ι] [FiniteDimensional ℂ W] {O : Set (W × (ι → ℂ))} (hO : IsOpen O)
    (hst : StableSet O) {F : W × (ι → ℂ) → E} (hF : AnalyticOnNhd ℂ F O) (a : ι) :
    AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) => ∫ t in (0 : ℝ)..1, F (p.1, Function.update p.2 a (t : ℂ))) O := by
  intro p₀ hp₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p₀ hp₀
  set ρ := ε / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hε
  have hcl : closedBall p₀ ρ ⊆ O := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ)‖ ≤ 1 := fun t ht => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
  have hmapO : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedBall p₀ ρ, (p.1, Function.update p.2 a (t : ℂ)) ∈ O :=
    fun t ht p hp => hst p (hcl hp) a _ (hnorm t ht)
  -- the bound on a compact set
  have hgc : ContinuousOn (fun q : ℝ × (W × (ι → ℂ)) => F (q.2.1, Function.update q.2.2 a (q.1 : ℂ)))
      (Icc 0 1 ×ˢ closedBall p₀ ρ) := by
    intro q hq
    have hFc : ContinuousAt F (q.2.1, Function.update q.2.2 a (q.1 : ℂ)) :=
      (hF _ (hmapO q.1 hq.1 q.2 hq.2)).continuousAt
    have hin : Continuous fun q : ℝ × (W × (ι → ℂ)) => (q.2.1, Function.update q.2.2 a (q.1 : ℂ)) := by
      refine (continuous_fst.comp continuous_snd).prodMk ?_
      refine continuous_pi fun i => ?_
      by_cases h : i = a
      · subst h; simp only [Function.update_self]
        exact Complex.continuous_ofReal.comp continuous_fst
      · simp only [Function.update_of_ne h]
        exact (continuous_apply i).comp (continuous_snd.comp continuous_snd)
    exact (ContinuousAt.comp (f := fun q : ℝ × (W × (ι → ℂ)) => (q.2.1, Function.update q.2.2 a (q.1 : ℂ)))
      hFc hin.continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_closedBall p₀ ρ)).exists_bound_of_continuousOn hgc
  have hint : (fun p : W × (ι → ℂ) => ∫ t in (0 : ℝ)..1, F (p.1, Function.update p.2 a (t : ℂ))) =
      fun p => ∫ t in Ioc (0 : ℝ) 1, F (p.1, Function.update p.2 a (t : ℂ)) := by
    funext p; exact intervalIntegral.integral_of_le zero_le_one
  rw [hint]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => Ioc_subset_Icc_self ht)
  refine AnalyticIntegral.analyticAt_integral (M := fun _ => M) hρ0 ?_ ?_ ?_ ?_
  · filter_upwards [hae] with t ht
    intro p hp
    exact AnalyticAt.comp (f := fun q : W × (ι → ℂ) => (q.1, Function.update q.2 a (t : ℂ)))
      (hF _ (hmapO t ht p (ball_subset_closedBall hp))) (analyticAt_update a (t : ℂ) p)
  · filter_upwards [hae] with t ht
    intro p hp
    exact hM (t, p) ⟨ht, ball_subset_closedBall hp⟩
  · exact integrable_const M
  · intro p hp
    have hc : ContinuousOn (fun t : ℝ => F (p.1, Function.update p.2 a (t : ℂ))) (Icc 0 1) := by
      have := hgc.comp (Continuous.continuousOn (f := fun t : ℝ => (t, p)) (continuous_id.prodMk continuous_const))
        (fun t ht => ⟨ht, ball_subset_closedBall hp⟩)
      exact this
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

omit [DecidableEq ι] in
/-- **The iterated integral is holomorphic in both variables.** -/
lemma iterInt_holo [DecidableEq ι] [FiniteDimensional ℂ W] {O : Set (W × (ι → ℂ))} (hO : IsOpen O)
    (hst : StableSet O) (l : List ι) (σ : Finset ι) :
    ∀ {F : W × (ι → ℂ) → E}, AnalyticOnNhd ℂ F O →
      AnalyticOnNhd ℂ (fun p : W × (ι → ℂ) => iterInt l σ (fun s => F (p.1, s)) p.2) O := by
  induction l with
  | nil => intro F hF; exact hF
  | cons a l ih =>
    intro F hF
    have hΨ := ih hF
    by_cases ha : a ∈ σ
    · simp only [iterInt, ha, ite_true]
      exact integral_holo hO hst hΨ a
    · simp only [iterInt, ha, ite_false]
      intro p hp
      exact AnalyticAt.comp (f := fun q : W × (ι → ℂ) => (q.1, Function.update q.2 a 0))
        (hΨ _ (hst p hp a 0 (by simp))) (analyticAt_update a 0 p)

omit [DecidableEq ι] in
/-- **The term `f_σ` of `f = F(w, ·)` is holomorphic in `w`.** -/
theorem term_holo [DecidableEq ι] [FiniteDimensional ℂ W] {O : Set (W × (ι → ℂ))} (hO : IsOpen O)
    (hst : StableSet O) (l : List ι) (σ : Finset ι) {F : W × (ι → ℂ) → E} (hF : AnalyticOnNhd ℂ F O) {w₀ : W}
    (hw₀ : (w₀, (0 : ι → ℂ)) ∈ O) :
    AnalyticAt ℂ (fun w => term l σ (fun s => F (w, s)) 0) w₀ := by
  have h := iterInt_holo hO hst l σ (Dσ_holo hO l σ hF) _ hw₀
  have hin : AnalyticAt ℂ (fun w : W => (w, (0 : ι → ℂ))) w₀ := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (f := fun w : W => (w, (0 : ι → ℂ))) h hin

end ParamExp

end CoreLean
