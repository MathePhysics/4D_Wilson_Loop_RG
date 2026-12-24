module

public import CoreLean.ParameterExpansion
public import CoreLean.ParameterContinuity

@[expose] public section

/-! # The terms of the parameter expansion of a family which depends on a parameter

BALABAN_CORE.tex, proof of `prop:localised-action`(iv): each term `f_{𝔠,Y₀}` "is an integral over `[0, 1]^σ` of a
derivative of `f_𝔠(s)`, which by Cauchy's formula on the circles `|s(Δ)| = 2` is an integral of `f_𝔠` against a bounded
kernel. These functions are bounded on the polydisc […] which do not depend on `h`; so by dominated convergence it
suffices to show that `f_𝔠(s)` is continuous in `h` at every `s` of this polydisc." We prove this step for a family
`F p` of functions of the parameters which are holomorphic and uniformly bounded on the open polydisc `‖s‖ < R`,
`R > 1`, and continuous in `p` at every point of it: the term `f_σ = term l σ (F p) s₀` is then continuous in `p`.

The derivatives are handled by `lem:parameter-continuity` in the form `parameter_continuity_of_identity` with the
uniqueness set the whole polydisc: a partial derivative of the family is again holomorphic, bounded on every smaller
polydisc by Cauchy's estimate (`norm_pd_le_ball`), and continuous in `p` at every point (`pd_param`); by induction the
same holds for `Dσ` (`Dσ_param`), and the map `(p, s) ↦ Dσ l σ (F p) s` is jointly continuous. The iterated integrals
of a jointly continuous family are jointly continuous (`continuousOn_iterInt_param`).
* `norm_pd_le_ball`, `pd_param`, `Dσ_param`, `continuousOn_iterInt_param`, `continuous_term_param`. -/

open Set Metric Filter Topology

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Cauchy's estimate for a partial derivative on a smaller polydisc**: if `g` is holomorphic and bounded by `K` on
the open polydisc `‖s‖ < R`, then `‖∂g/∂s(a)‖ ≤ K/(R − R')` on the polydisc `‖s‖ < R'`. -/
lemma norm_pd_le_ball [Fintype ι] {R R' K : ℝ} (hR' : R' < R) {g : (ι → ℂ) → E}
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hb : ∀ s ∈ ball (0 : ι → ℂ) R, ‖g s‖ ≤ K) (a : ι) {p : ι → ℂ}
    (hp : p ∈ ball (0 : ι → ℂ) R') :
    ‖pd a g p‖ ≤ K / (R - R') := by
  set ψ : ℂ → E := fun w => g (Function.update p a w)
  have hr : 0 < R - R' := sub_pos.2 hR'
  have hR'0 : 0 < R' := lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 hp)
  have hpi : ∀ i, ‖p i‖ < R' := (pi_norm_lt_iff hR'0).1 (mem_ball_zero_iff.1 hp)
  have hin : ∀ z ∈ closedBall (p a) (R - R'), Function.update p a z ∈ ball (0 : ι → ℂ) R := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hz' : ‖z‖ < R := by
      calc ‖z‖ = ‖(z - p a) + p a‖ := by ring_nf
        _ ≤ ‖z - p a‖ + ‖p a‖ := norm_add_le _ _
        _ < R := by linarith only [hz, hpi a]
    rw [mem_ball_zero_iff, pi_norm_lt_iff (hR'0.trans hR')]
    intro i
    by_cases hi : i = a
    · subst hi; simpa using hz'
    · rw [Function.update_of_ne hi]; exact (hpi i).trans hR'
  have hd : DiffContOnCl ℂ ψ (ball (p a) (R - R')) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr.ne']
    exact fun z hz => (hasDerivAt_line (hg _ (hin z hz))).differentiableAt.differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd fun z hz =>
    hb _ (hin z (sphere_subset_closedBall hz))
  have e : deriv ψ (p a) = pd a g p := by
    have := (hasDerivAt_line (s := p) (a := a) (z := p a) (by
      rw [Function.update_eq_self]; exact hg p (ball_subset_ball hR'.le hp))).deriv
    rw [Function.update_eq_self] at this
    exact this
  rwa [e] at h

variable {P : Type*} [TopologicalSpace P]

/-- **A partial derivative of a bounded holomorphic family which is continuous in the parameter**: it is holomorphic,
bounded by `K/(R − R')` on the polydisc `‖s‖ < R'`, and continuous in the parameter at every point of `‖s‖ < R`
(`lem:parameter-continuity` with the whole polydisc as the uniqueness set). -/
theorem pd_param [Fintype ι] [ProperSpace E] {R R' K : ℝ} (hR' : R' < R) (hK : 0 ≤ K)
    {F : P → (ι → ℂ) → E} (hF : ∀ p, AnalyticOnNhd ℂ (F p) (ball 0 R))
    (hb : ∀ p, ∀ s ∈ ball (0 : ι → ℂ) R, ‖F p s‖ ≤ K) (hc : ∀ s ∈ ball (0 : ι → ℂ) R, Continuous (F · s))
    (a : ι) :
    (∀ p, AnalyticOnNhd ℂ (pd a (F p)) (ball 0 R)) ∧
      (∀ p, ∀ s ∈ ball (0 : ι → ℂ) R', ‖pd a (F p) s‖ ≤ K / (R - R')) ∧
      (∀ s ∈ ball (0 : ι → ℂ) R, Continuous (fun p => pd a (F p) s)) := by
  refine ⟨fun p s hs => analyticAt_pd (hF p s hs), fun p s hs => norm_pd_le_ball hR' (hF p) (hb p) a hs,
    fun s hs => ?_⟩
  have hj := (ParameterContinuity.parameter_continuity_of_identity isOpen_ball subset_rfl hF hK hb
    (fun _ hg z hz => hg z hz) hc 1).2
  have hcomp : Continuous (fun p : P => (p, (⟨s, hs⟩ : ball (0 : ι → ℂ) R))) :=
    continuous_id.prodMk continuous_const
  have h2 := (continuous_eval_const (fun _ : Fin 1 => (Pi.single a (1 : ℂ) : ι → ℂ))).comp (hj.comp hcomp)
  refine h2.congr fun p => ?_
  simp only [Function.comp_apply, iteratedFDeriv_one_apply, pd]

/-- **The derivatives `Dσ` of a bounded holomorphic family which is continuous in the parameter**: for `R' < R` they
are holomorphic and bounded on `‖s‖ < R'`, and continuous in the parameter at every point of it. -/
theorem Dσ_param [Fintype ι] [ProperSpace E] (l : List ι) (σ : Finset ι) :
    ∀ {R R' K : ℝ}, R' < R → 0 ≤ K → ∀ {F : P → (ι → ℂ) → E}, (∀ p, AnalyticOnNhd ℂ (F p) (ball 0 R)) →
      (∀ p, ∀ s ∈ ball (0 : ι → ℂ) R, ‖F p s‖ ≤ K) → (∀ s ∈ ball (0 : ι → ℂ) R, Continuous (F · s)) →
      ∃ K' : ℝ, 0 ≤ K' ∧ (∀ p, AnalyticOnNhd ℂ (Dσ l σ (F p)) (ball 0 R')) ∧
        (∀ p, ∀ s ∈ ball (0 : ι → ℂ) R', ‖Dσ l σ (F p) s‖ ≤ K') ∧
        (∀ s ∈ ball (0 : ι → ℂ) R', Continuous (fun p => Dσ l σ (F p) s)) := by
  induction l with
  | nil =>
    intro R R' K hR' hK F hF hb hc
    exact ⟨K, hK, fun p s hs => hF p s (ball_subset_ball hR'.le hs),
      fun p s hs => hb p s (ball_subset_ball hR'.le hs), fun s hs => hc s (ball_subset_ball hR'.le hs)⟩
  | cons a l ih =>
    intro R R' K hR' hK F hF hb hc
    by_cases ha : a ∈ σ
    · simp only [Dσ, ha, ite_true]
      have hR₁ : (R + R') / 2 < R := by linarith only [hR']
      have hR₁' : R' < (R + R') / 2 := by linarith only [hR']
      obtain ⟨hA, hB, hC⟩ := pd_param hR₁ hK hF hb hc a
      have hK₁ : 0 ≤ K / (R - (R + R') / 2) := div_nonneg hK (by linarith only [hR'])
      exact ih hR₁' hK₁ (fun p s hs => hA p s (ball_subset_ball hR₁.le hs)) hB
        (fun s hs => hC s (ball_subset_ball hR₁.le hs))
    · simp only [Dσ, ha, ite_false]
      exact ih hR' hK hF hb hc

/-- **The iterated integrals of a jointly continuous family are jointly continuous.** -/
lemma continuousOn_iterInt_param [Fintype ι] (l : List ι) (σ : Finset ι) {ρ : ι → ℝ} (hρ : ∀ i ∈ l, 1 ≤ ρ i)
    {F : P → (ι → ℂ) → E} (hF : ContinuousOn (fun x : P × (ι → ℂ) => F x.1 x.2) (univ ×ˢ Poly ρ)) :
    ContinuousOn (fun x : P × (ι → ℂ) => iterInt l σ (F x.1) x.2) (univ ×ˢ Poly ρ) := by
  induction l with
  | nil => exact hF
  | cons a l ih =>
    have hρa : 1 ≤ ρ a := hρ a List.mem_cons_self
    have ih' := ih fun i hi => hρ i (List.mem_cons_of_mem _ hi)
    by_cases ha : a ∈ σ
    · simp only [iterInt, ha, ite_true]
      set W : Set (P × (ι → ℂ)) := univ ×ˢ Poly ρ
      -- the integrand with the variable clamped to `[0, 1]`
      let c : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
      have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
      have hc01 : ∀ t, ‖((c t : ℝ) : ℂ)‖ ≤ ρ a := fun t => by
        have h := (projIcc (0 : ℝ) 1 zero_le_one t).2
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
        exact h.2.trans hρa
      let f : W → ℝ → E := fun x t => iterInt l σ (F x.1.1) (Function.update x.1.2 a ((c t : ℝ) : ℂ))
      have hmap : Continuous (fun y : W × ℝ => ((y.1.1.1, Function.update y.1.1.2 a ((c y.2 : ℝ) : ℂ)) :
          P × (ι → ℂ))) :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).update a
            (Complex.continuous_ofReal.comp (hc.comp continuous_snd)))
      have hmem : ∀ y : W × ℝ, ((y.1.1.1, Function.update y.1.1.2 a ((c y.2 : ℝ) : ℂ)) :
          P × (ι → ℂ)) ∈ W := fun y => ⟨mem_univ _, update_mem_poly y.1.2.2 (hc01 y.2)⟩
      have hf : Continuous (Function.uncurry f) := ih'.comp_continuous hmap hmem
      have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := MeasureTheory.volume) hf 0 1
      rw [continuousOn_iff_continuous_domRestrict]
      refine hint.congr fun x => ?_
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [f, c, projIcc_of_mem zero_le_one ht]
    · simp only [iterInt, ha, ite_false]
      have hmap : Continuous (fun x : P × (ι → ℂ) => ((x.1, Function.update x.2 a 0) : P × (ι → ℂ))) :=
        continuous_fst.prodMk (continuous_snd.update a continuous_const)
      exact ih'.comp hmap.continuousOn fun x hx =>
        ⟨mem_univ _, update_mem_poly hx.2 (by rw [norm_zero]; linarith only [hρa])⟩

/-- **A term of the parameter expansion of a bounded holomorphic family which is continuous in the parameter is
continuous in the parameter** (the step of the proof of `prop:localised-action`(iv) on the terms `f_{𝔠,Y₀}`). -/
theorem continuous_term_param [Fintype ι] [ProperSpace E] (l : List ι) (σ : Finset ι) {R K : ℝ} (hR : 1 < R)
    (hK : 0 ≤ K) {F : P → (ι → ℂ) → E} (hF : ∀ p, AnalyticOnNhd ℂ (F p) (ball 0 R))
    (hb : ∀ p, ∀ s ∈ ball (0 : ι → ℂ) R, ‖F p s‖ ≤ K) (hc : ∀ s ∈ ball (0 : ι → ℂ) R, Continuous (F · s))
    {s₀ : ι → ℂ} (hs₀ : ∀ i, ‖s₀ i‖ ≤ 1) :
    Continuous (fun p => term l σ (F p) s₀) := by
  have hR₁ : (R + 1) / 2 < R := by linarith only [hR]
  have hR₁' : 1 < (R + 1) / 2 := by linarith only [hR]
  obtain ⟨K', hK', hA, hB, hC⟩ := Dσ_param l σ hR₁ hK hF hb hc
  -- the joint continuity of `Dσ` on the polydisc `‖s‖ < (R + 1)/2`
  have hj := (ParameterContinuity.parameter_continuity_of_identity isOpen_ball subset_rfl hA hK' hB
    (fun _ hg z hz => hg z hz) hC 0).2
  have hpoly : Poly (fun _ : ι => (1 : ℝ)) ⊆ ball (0 : ι → ℂ) ((R + 1) / 2) := fun s hs => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith only [hR₁'])]
    exact fun i => lt_of_le_of_lt (hs i) hR₁'
  have hD : ContinuousOn (fun x : P × (ι → ℂ) => Dσ l σ (F x.1) x.2) (univ ×ˢ Poly fun _ => (1 : ℝ)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : (univ ×ˢ Poly fun _ : ι => (1 : ℝ)) → P × ball (0 : ι → ℂ) ((R + 1) / 2) :=
      fun x => (x.1.1, ⟨x.1.2, hpoly x.2.2⟩)
    have he : Continuous e :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    refine ((continuous_eval_const (Fin.elim0 : Fin 0 → (ι → ℂ))).comp (hj.comp he)).congr fun x => ?_
    simp only [Function.comp_apply, e, iteratedFDeriv_zero_apply, domRestrict_apply]
  have hI := continuousOn_iterInt_param (F := fun p => Dσ l σ (F p)) l σ (fun _ _ => le_rfl) hD
  have hmap : Continuous (fun p : P => ((p, s₀) : P × (ι → ℂ))) := continuous_id.prodMk continuous_const
  exact hI.comp_continuous hmap fun p => ⟨mem_univ _, hs₀⟩

end ParamExp
end CoreLean
