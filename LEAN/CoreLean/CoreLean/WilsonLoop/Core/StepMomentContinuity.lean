module

public import CoreLean.WilsonLoop.Core.FluctMomentContinuity
public import CoreLean.WilsonLoop.Core.StepMomentRate

/-!
# The moments of the first family along a family of couplings

## Main statements

In the namespace `ZeroCouplingSetting`:

* `eventually_continuousOn_stepMoment` gives continuity on a fixed torus in the
  couplings and earlier coefficients, for fixed cut-offs.
* `eventually_tendstoUniformlyOn_stepMoment_stepBeta` gives uniform convergence to
  the coefficient of the step when the earlier coefficients come from the recursion.

## Implementation notes

The continuity statement uses only the finite list read by the step. To split the
moment into its zero-coupling and fluctuation parts, extend both the couplings and
the thresholds by their last entries. The first part is constant in the parameters.

The bound on the error of a moment depends on the chain of tori and the step, and is
uniform even when the cut-off thresholds vary with the parameter. The small-step
conditions are imposed on the whole sequence in this estimate.

## References

* [WL] `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`(iii),
  `prop:coefficients`(ii).
* Core `prop:coupling-continuity`, `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ}

/-- **Continuity of the moment of the first family on each torus** ([WL] `eq:beta-split`,
`prop:coefficients`(ii), Core `prop:coupling-continuity`). At step `n + 1` only the
couplings `g₀,…,gₙ` and earlier coefficients `β₁,…,βₙ` need be continuous. The bound on
the fixed cut-off thresholds is independent of the step and the torus. -/
theorem eventually_continuousOn_stepMoment :
    ∀ᶠ P in regime G L, ∃ ε > (0 : ℝ),
      ∀ (n m : ℕ) (ϑ : ℕ → ℝ), (∀ i ≤ n, 0 < ϑ i ∧ ϑ i ≤ ε) →
      ∀ {X : Type*} [TopologicalSpace X] (s : Set X) (g β : X → ℕ → ℝ),
        (∀ i ≤ n, ContinuousOn (fun x ↦ g x i) s) →
        (∀ x ∈ s, ∀ i ≤ n, 0 < g x i) →
        (∀ i < n, ContinuousOn (fun x ↦ β x (i + 1)) s) →
          ContinuousOn (fun x ↦ P.stepMoment ϑ (g x) (β x) n m) s := by
  filter_upwards [eventually_continuousOn_fluctMoment, eventually_polarisationBeta_stepFunctional]
    with P ⟨ε₁, hε₁, hfl⟩ ⟨ε₂, hε₂, hsplit⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun n m ϑ hϑ X _ s g β hg hg₀ hβ ↦ ?_⟩
  let t (i : ℕ) := ϑ (min i n)
  let f (x : X) (i : ℕ) := g x (min i n)
  have ht (i : ℕ) : 0 < t i ∧ t i ≤ min ε₁ ε₂ := hϑ _ (min_le_right i n)
  have hf (x : X) (hx : x ∈ s) (i : ℕ) : 0 < f x i := hg₀ x hx _ (min_le_right i n)
  have hc := hfl n m t (fun i _ ↦ ⟨(ht i).1, (ht i).2.trans (min_le_left _ _)⟩) s f β
    (fun i _ ↦ hg _ (min_le_right i n)) (fun x hx i _ ↦ hf x hx i) hβ
  refine (continuousOn_const (c := zeroCouplingMoment P n m) |>.add hc).congr fun x hx ↦ ?_
  unfold stepMoment
  rw [P.stepFunctional_congr (g' := f x) (β' := β x) (χ' := stepCutoff t)
    (fun i hi ↦ by simp only [f, min_eq_left hi]) (fun _ _ ↦ rfl)
    (fun i hi ↦ by simp only [stepCutoff, t, min_eq_left hi]) m]
  exact hsplit (f x) (β x) (stepCutoff t) t (hf x hx)
    (fun i ↦ ⟨isStepCutoff_stepCutoff (ht i).1, (ht i).2.trans (min_le_right _ _)⟩) n m

/-- **Uniform convergence of the moments to the coefficient of the step** ([WL]
`eq:beta-definition`, `lem:infinite-volume`(iii), Core `cor:infinite-volume-coefficient`).
The same small-step bounds work for every step and every family of couplings and
thresholds. No topology on the parameter space is needed for this conclusion. -/
theorem eventually_tendstoUniformlyOn_stepMoment_stepBeta (hsimple : G.IsSimple) :
    ∀ᶠ P in regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {X : Type*} (s : Set X) (ϑ g : X → ℕ → ℝ), (∀ x ∈ s, IsStepRegime γ C (ϑ x) (g x)) →
      ∀ n : ℕ, TendstoUniformlyOn
        (fun m x ↦ P.stepMoment (ϑ x) (g x) (P.stepBeta (ϑ x) (g x)) n m)
        (fun x ↦ P.stepBeta (ϑ x) (g x) (n + 1)) atTop s := by
  filter_upwards [eventually_exists_abs_stepMoment_sub_stepBeta_le hsimple]
    with P ⟨γ, hγ, C, hC, K, _, hrate⟩
  refine ⟨γ, hγ, C, hC, ?_⟩
  intro X s ϑ g hs n
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  have hlim : Tendsto (fun m ↦ K * P.chainRate n m (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (P.tendsto_chainRate n (n + 1)).const_mul K
  filter_upwards [hlim.eventually_lt_const hε] with m hm
  intro x hx
  rw [dist_comm, Real.dist_eq]
  exact (hrate _ _ (hs x hx) n m).trans_lt hm

end CoreLean.WilsonLoop.ZeroCouplingSetting
