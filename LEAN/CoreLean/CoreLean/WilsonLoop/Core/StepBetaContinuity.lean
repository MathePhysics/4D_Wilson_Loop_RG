module

public import CoreLean.WilsonLoop.Core.StepMomentContinuity

/-!
# Continuity of the first coefficients in the couplings

## Main statement

* `ZeroCouplingSetting.eventually_continuousOn_stepBeta` gives continuity of the
  recursively defined coefficients for continuous families of small couplings with
  fixed thresholds.

## Implementation notes

Choose a single small-step regime for both the continuity of every finite-torus
moment and the uniform convergence to the coefficient. Induct on the step with
this regime fixed. The induction hypothesis supplies the continuity of the earlier
coefficients entering the current moment. No hypothesis on the continuity of the
coefficients is needed at the first step.

## References

* [WL] `eq:beta-definition`, `lem:infinite-volume`(iii), `prop:coefficients`(ii).
* Core `prop:coupling-continuity`, `cor:infinite-volume-coefficient`.
-/

@[expose] public section

universe u

open Filter

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ}

/-- **Continuity of the coefficient of the first family in the couplings**
([WL] `eq:beta-definition`, `prop:coefficients`(ii)). For every family of couplings
in the small-step regime with fixed thresholds, `β_{n+1}` is continuous wherever
`g₀,…,gₙ` are continuous on the parameter set. The regime is uniform in the family
and the step. The parameter space can in particular be the space of sequences
of inverse squared couplings with its product topology. -/
theorem eventually_continuousOn_stepBeta (hsimple : G.IsSimple) :
    ∀ᶠ P in regime G L, ∃ γ > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {X : Type u} [TopologicalSpace X] (s : Set X) (ϑ : ℕ → ℝ) (g : X → ℕ → ℝ),
        (∀ x ∈ s, IsStepRegime γ C ϑ (g x)) →
        ∀ n : ℕ, (∀ i ≤ n, ContinuousOn (fun x ↦ g x i) s) →
          ContinuousOn (fun x ↦ P.stepBeta ϑ (g x) (n + 1)) s := by
  filter_upwards [eventually_continuousOn_stepMoment.{u},
    eventually_tendstoUniformlyOn_stepMoment_stepBeta.{u} hsimple]
    with P ⟨ε, hε, hm⟩ ⟨γ, hγ, C, hC, hlim⟩
  refine ⟨min γ ε, lt_min hγ hε, C, hC, ?_⟩
  intro X _ s ϑ g hs n
  have hu := hlim s (fun _ ↦ ϑ) g (fun x hx ↦ (hs x hx).mono (min_le_left _ _))
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hg
    refine (hu n).continuousOn (Eventually.frequently (Eventually.of_forall fun m ↦ ?_))
    intro x hx
    have ht (i : ℕ) (_ : i ≤ n) : 0 < ϑ i ∧ ϑ i ≤ ε :=
      ⟨(hs x hx).ϑ_pos i, ((hs x hx).ϑ_le i).trans (min_le_right _ _)⟩
    exact hm n m ϑ ht s g (fun y ↦ P.stepBeta ϑ (g y)) hg
      (fun y hy i _ ↦ (hs y hy).g_pos i)
      (fun i hi ↦ ih i hi (fun j hj ↦ hg j (hj.trans hi.le))) x hx

end CoreLean.WilsonLoop.ZeroCouplingSetting
