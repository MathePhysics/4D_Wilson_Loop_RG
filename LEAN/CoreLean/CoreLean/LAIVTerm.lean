module

public import CoreLean.ParamExpCont

@[expose] public section

/-! # The terms of the parameter expansion of a jointly continuous family

BALABAN_CORE.tex, proof of `prop:localised-action`(iv): "each [term `f_{𝔠,Y₀}`] is an integral over `[0, 1]^σ` of a
derivative of `f_𝔠(s)`, which by Cauchy's formula on the circles `|s(Δ)| = 2` is an integral of `f_𝔠` against a bounded
kernel. These functions are bounded on the polydisc […]; so by dominated convergence it suffices to show that `f_𝔠(s)`
is continuous in `h` at every `s` of this polydisc." We use the step in this form: if the family `F p` is holomorphic on
the open polydisc `‖s‖ < R`, `R > 1`, for the parameters `p` of an open set `O ∋ p₀`, and `(p, s) ↦ F p s` is continuous
on `O × {‖s‖ < R}`, then the term `term l σ (F p) s₀` is continuous at `p₀`. The bound which dominated convergence
needs is local: `F` is bounded by `C + 1` on `W × {‖s‖ ⩽ R'}`, `R' = (R + 1)/2`, for a neighbourhood `W` of `p₀`, by
the compactness of the closed polydisc (the tube lemma `IsCompact.eventually_forall_of_forall_eventually`), and
`continuous_term_param` applies on `W`.
* `term_continuousAt_of_joint`. -/

open Set Metric Filter Topology

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {P : Type*} [TopologicalSpace P]

/-- **A term of a jointly continuous family holomorphic in the parameters is continuous** (see the module
documentation). -/
theorem term_continuousAt_of_joint [Fintype ι] [ProperSpace E] (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R)
    {F : P → (ι → ℂ) → E} {O : Set P} (hO : IsOpen O) {p₀ : P} (hp₀ : p₀ ∈ O)
    (hF : ∀ p ∈ O, AnalyticOnNhd ℂ (F p) (ball 0 R))
    (hc : ContinuousOn (fun x : P × (ι → ℂ) => F x.1 x.2) (O ×ˢ ball 0 R))
    {s₀ : ι → ℂ} (hs₀ : ∀ i, ‖s₀ i‖ ≤ 1) :
    ContinuousAt (fun p => term l σ (F p) s₀) p₀ := by
  set R' := (R + 1) / 2 with hR'd
  have hR'1 : 1 < R' := by linarith only [hR, hR'd]
  have hR'R : R' < R := by linarith only [hR, hR'd]
  have hKb : closedBall (0 : ι → ℂ) R' ⊆ ball 0 R := closedBall_subset_ball hR'R
  have hK : IsCompact (closedBall (0 : ι → ℂ) R') := isCompact_closedBall _ _
  -- `F` is continuous at the points of `O × {‖s‖ < R}`
  have hcat : ∀ p ∈ O, ∀ s ∈ ball (0 : ι → ℂ) R, ContinuousAt (fun x : P × (ι → ℂ) => F x.1 x.2) (p, s) :=
    fun p hp s hs => hc.continuousAt ((hO.prod isOpen_ball).mem_nhds ⟨hp, hs⟩)
  -- the bound at `p₀`
  have hc₀ : ContinuousOn (F p₀) (closedBall 0 R') := fun s hs =>
    ((hcat p₀ hp₀ s (hKb hs)).comp (Continuous.prodMk continuous_const continuous_id).continuousAt
      (x := s)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc₀
  -- the tube lemma
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ s ∈ closedBall (0 : ι → ℂ) R', p ∈ O ∧ ‖F p s‖ < max C 0 + 1 := by
    refine hK.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 : ∀ᶠ x : P × (ι → ℂ) in 𝓝 (p₀, s), ‖F x.1 x.2‖ < max C 0 + 1 :=
      (hcat p₀ hp₀ s (hKb hs)).norm.eventually
        (gt_mem_nhds (lt_of_le_of_lt ((hC s hs).trans (le_max_left _ _)) (lt_add_one _)))
    have h2 : ∀ᶠ x : P × (ι → ℂ) in 𝓝 (p₀, s), x.1 ∈ O :=
      continuous_fst.continuousAt.preimage_mem_nhds (hO.mem_nhds hp₀)
    exact h2.and h1
  obtain ⟨W, hWp, hWo, hp₀W⟩ := eventually_nhds_iff.1 hev
  have hWO : ∀ p : W, (p : P) ∈ O := fun p => (hWp p p.2 0 (mem_closedBall_self (by linarith only [hR'1]))).1
  -- `continuous_term_param` on `W`
  have hcont : Continuous (fun p : W => term l σ (F p) s₀) := by
    refine continuous_term_param (P := W) l σ hR'1 (K := max C 0 + 1)
      (add_nonneg (le_max_right _ _) zero_le_one) (F := fun p : W => F p) (fun p => ?_)
      (fun p s hs => ?_) (fun s hs => ?_) hs₀
    · exact (hF p (hWO p)).mono (ball_subset_ball hR'R.le)
    · exact ((hWp p p.2 s (ball_subset_closedBall hs)).2).le
    · have hmap : Continuous (fun p : W => ((p : P), s)) := continuous_subtype_val.prodMk continuous_const
      exact hc.comp_continuous hmap fun p => ⟨hWO p, ball_subset_ball hR'R.le hs⟩
  have hon : ContinuousOn (fun p => term l σ (F p) s₀) W := continuousOn_iff_continuous_domRestrict.2 hcont
  exact hon.continuousAt (hWo.mem_nhds hp₀W)

end ParamExp
end CoreLean
