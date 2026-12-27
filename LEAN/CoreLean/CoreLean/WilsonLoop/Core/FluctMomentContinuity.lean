module

public import CoreLean.WilsonLoop.Core.ChainOldActionCoupling
public import CoreLean.WilsonLoop.Core.PolarisationContinuity
public import CoreLean.WilsonLoop.Core.StepMoment

/-!
# Continuity of the fluctuation moment on each torus

## Main statements

In the namespace `ZeroCouplingSetting`:

* `fluctFunctional_congr` identifies the entries read by the fluctuation functional.
* `eventually_analyticAt_fluctFunctional_coupling` gives joint analyticity in the
  finite parameters `(g₀,…,gₙ, β₁,…,βₙ)` and the field at the trivial field.
* `eventually_continuousOn_fluctMoment` gives continuity of the moment on each torus
  along continuous families of these parameters, for the sharp cut-offs of [WL].

## Implementation notes

The thresholds are fixed. The two finite lists are indexed from zero, so the second
list represents the coefficients with indices starting at one. Extend both by zero
outside the indices used in the step. This also works at the first step, when the
second list is empty.

The joint analyticity is a tool for the continuity asserted by Core
`prop:coupling-continuity`. Take two derivatives in the field before composing the
resulting moment with the continuous parameter map. In particular the coefficients
of the earlier steps of a history need only be continuous on the histories in question.
The bound on the thresholds is uniform in the step and torus.

## References

* [WL] `eq:polarisation-coefficient`, `eq:beta-definition`, `eq:beta-split`,
  `prop:coefficients`(ii).
* Core `def:polarisation`, `thm:small-field-step`(v), `prop:coupling-continuity`.
-/

@[expose] public section

open Filter Function

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The fluctuation functional in [WL] `eq:beta-split` reads only the couplings and
cut-offs through `n` and the coefficients indexed from `1` to `n`. Cancel the common
zero-coupling part of `stepFunctional_congr`. -/
theorem fluctFunctional_congr (P : ZeroCouplingSetting G L) {g g' β β' : ℕ → ℝ}
    {χ χ' : ℕ → ℝ → ℝ} {n : ℕ} (hg : ∀ i ≤ n, g i = g' i)
    (hβ : ∀ i < n, β (i + 1) = β' (i + 1)) (hχ : ∀ i ≤ n, χ i = χ' i) (m : ℕ) :
    P.fluctFunctional g β χ n m = P.fluctFunctional g' β' χ' n m := by
  have h := P.stepFunctional_congr hg hβ hχ m
  rw [stepFunctional_eq_add, stepFunctional_eq_add] at h
  exact add_left_cancel h

variable [ConnectedSpace G.carrier]

/-- **Joint analyticity in the finite parameters and the field** for the fluctuation
part of the step (Core `eq:step-torus-identity`, [WL] `eq:beta-split`). The entries of
`p.1` are `g₀,…,gₙ` and those of `p.2` are `β₁,…,βₙ`. The parameter may be any point
with positive couplings. The cut-offs are fixed, with sufficiently small thresholds. -/
theorem eventually_analyticAt_fluctFunctional_coupling :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ),
      ∀ (n m : ℕ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ),
      (∀ i ≤ n, IsStepCutoff (χ i) (t i) ∧ t i ≤ ε) →
      ∀ p : (Fin (n + 1) → ℝ) × (Fin n → ℝ), (∀ i, 0 < p.1 i) →
        AnalyticAt ℝ (fun q : ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) ×
            (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
              LieSpace G.lieInput_of_compactSpace) ↦
          P.fluctFunctional (extend Fin.val q.1.1 0) (extend (Nat.succ ∘ Fin.val) q.1.2 0)
            χ n m q.2) (p, 0) := by
  filter_upwards [eventually_analyticAt_levelFluctFunctional_coupling.{0}] with P ⟨ε, hε, h⟩
  refine ⟨ε, hε, fun n m χ t ht p hp ↦ ?_⟩
  let E := (Fin (n + 1) → ℝ) × (Fin n → ℝ)
  let g : E → ℕ → ℝ := fun q ↦ extend Fin.val q.1 0
  let β : E → ℕ → ℝ := fun q ↦ extend (Nat.succ ∘ Fin.val) q.2 0
  have hg (q : E) (i : ℕ) (hi : i ≤ n) : g q i = q.1 ⟨i, Nat.lt_succ_of_le hi⟩ :=
    Fin.val_injective.extend_apply q.1 0 ⟨i, Nat.lt_succ_of_le hi⟩
  have hβ (q : E) (i : ℕ) (hi : i < n) : β q (i + 1) = q.2 ⟨i, hi⟩ :=
    (Nat.succ_injective.comp Fin.val_injective).extend_apply q.2 0 ⟨i, hi⟩
  refine h n m (Fin.last n) χ t ht g β p ?_ ?_ ?_
  · intro i hi
    simp_rw [fun q ↦ hg q i hi]
    exact analyticAt_pi_iff.1 analyticAt_fst _
  · intro i hi
    rw [hg p i hi]
    exact hp _
  · intro i hi
    simp_rw [fun q ↦ hβ q i hi]
    exact analyticAt_pi_iff.1 analyticAt_snd _

/-- **Continuity of each finite-torus moment in the couplings and coefficients**
([WL] `eq:beta-split`, `prop:coefficients`(ii), Core `prop:coupling-continuity`).
The parameter may range over any topological space, for instance the pairs of
sequences with the product topology. Only the coordinates `g₀,…,gₙ` and `β₁,…,βₙ`
need be continuous on the set in question. The smallness bound on the fixed
thresholds is independent of the step, the torus and the parameters. -/
theorem eventually_continuousOn_fluctMoment :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ),
      ∀ (n m : ℕ) (ϑ : ℕ → ℝ), (∀ i ≤ n, 0 < ϑ i ∧ ϑ i ≤ ε) →
      ∀ {X : Type*} [TopologicalSpace X] (s : Set X) (g β : X → ℕ → ℝ),
        (∀ i ≤ n, ContinuousOn (fun x ↦ g x i) s) →
        (∀ x ∈ s, ∀ i ≤ n, 0 < g x i) →
        (∀ i < n, ContinuousOn (fun x ↦ β x (i + 1)) s) →
          ContinuousOn (fun x ↦ P.fluctMoment ϑ (g x) (β x) n m) s := by
  filter_upwards [eventually_analyticAt_fluctFunctional_coupling] with P ⟨ε, hε, h⟩
  refine ⟨ε, hε, fun n m ϑ hϑ X _ s g β hg hg₀ hβ ↦ ?_⟩
  have hχ (i : ℕ) (hi : i ≤ n) : IsStepCutoff (stepCutoff ϑ i) (ϑ i) ∧ ϑ i ≤ ε :=
    ⟨isStepCutoff_stepCutoff (hϑ i hi).1, (hϑ i hi).2⟩
  let E := (Fin (n + 1) → ℝ) × (Fin n → ℝ)
  let p : X → E := fun x ↦ (fun i ↦ g x i, fun i ↦ β x (i.val + 1))
  have hp : ContinuousOn p s :=
    (continuousOn_pi.2 fun i : Fin (n + 1) ↦ hg i i.is_le).prodMk
      (continuousOn_pi.2 fun i : Fin n ↦ hβ i i.isLt)
  let F := fun q : E ↦ P.fluctFunctional (extend Fin.val q.1 0)
    (extend (Nat.succ ∘ Fin.val) q.2 0) (stepCutoff ϑ) n m
  have heq (x : X) : F (p x) = P.fluctFunctional (g x) (β x) (stepCutoff ϑ) n m := by
    refine P.fluctFunctional_congr ?_ ?_ (fun _ _ ↦ rfl) m
    · intro i hi
      exact Fin.val_injective.extend_apply (p x).1 0 ⟨i, Nat.lt_succ_of_le hi⟩
    · intro i hi
      exact (Nat.succ_injective.comp Fin.val_injective).extend_apply (p x).2 0 ⟨i, hi⟩
  have hc : ContinuousOn (fun x ↦ polarisationBeta (d := 2) (F (p x))) s := by
    intro x hx
    have hF : AnalyticAt ℝ (uncurry F) (p x, 0) :=
      h n m (stepCutoff ϑ) ϑ hχ (p x) (fun i ↦ hg₀ x hx i i.is_le)
    have hM : ContinuousAt (fun q ↦ polarisationBeta (d := 2) (F q)) (p x) :=
      continuousAt_polarisationBeta_of_contDiffAt (d := 2) (F := F) hF.contDiffAt
    exact hM.comp_continuousWithinAt (hp x hx)
  exact hc.congr fun x _ ↦ congrArg (polarisationBeta (d := 2)) (heq x).symm

end ZeroCouplingSetting

end CoreLean.WilsonLoop
