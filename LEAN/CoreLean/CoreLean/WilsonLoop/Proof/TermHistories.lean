module

public import CoreLean.WilsonLoop.Core.RIntegratedMean
public import CoreLean.WilsonLoop.Core.StepTermHistory
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The terms of a run have their history sets — `def:density`(iv), `thm:inductive`

The terms of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`(iv))
carry history sets: the data have a history (`def:history`) at the points of the set, and the
integrand vanishes off the set and where the test function `χ_n(Ω_n)` does.  This file proves the
two properties for the terms of the densities of a run of the construction (`RunData.run`), by
induction on the order: the step makes the history sets of its new terms by `def:history`(ii)
(`Core/StepTermHistory.lean`), and the operation `𝐑` keeps the two properties
(`Density.hasHistories_term_rCoreMeanOn`, `Density.hasHistorySupport_term_rCoreMeanOn`,
`Core/RIntegratedMean.lean`).

## Main statements

* `RunData.hasHistories_term_next`, `RunData.hasHistories_term_run`: the data of the terms of one
  step `𝐑 F T ϱ` of the construction, and of the densities of a run, have a history at the points of
  their history sets.
* `RunData.hasHistorySupport_term_run`: the terms of the densities of a run are carried by their
  history sets and the supports of their test functions, if the steps carry bounded factors.

## References

* Core, `def:history`, `def:density`(iv), `lem:step-term`, `thm:step-density`, `thm:r-operation`(i),
  `thm:inductive`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace RunData

variable (𝔇 : RunData C G)

/-- **The data of the terms of `𝐑 F T ϱ` have a history at the points of their history sets** (Core,
`def:history`(ii), (iii), `def:density`(iv), `thm:inductive`), if those of the terms of `ϱ` have and
their state is local, on the fibres and component by component: the step
(`Density.hasHistories_term_stepOpt`), the factor, which changes the integrand only
(`CoreTerm.HasHistories.mulIntegrand`), and the operation (`Density.hasHistories_term_rCoreMeanOn`),
the datum `V_{n+1}` of a new term of the step being its block field
(`CoreTerm.HasAveragedData.data_self`). -/
theorem hasHistories_term_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    (hf : ∀ i, (f i).StateLocal) (hf' : ∀ i, (f i).ComponentLocal)
    (hd : ∀ i, (ϱ.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (h : ∀ i, (ϱ.term i).HasHistories 𝔇.c) (a : ℝ) (p : (𝔇.next f hk 𝔥 a).Index) :
    ((𝔇.next f hk 𝔥 a).term p).HasHistories 𝔇.c :=
  Density.hasHistories_term_rCoreMeanOn (ϱ := 𝔇.fresh f hk a) (D := 𝔇.nextData f hk 𝔥 a)
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _) rfl rfl rfl
    (Density.componentLocal_stepOptComponentForm a _ fun _ hσ i ↦
      𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf' i)
    (fun i ↦ (Density.hasHistories_term_stepOpt (fun _ hσ i ↦
      𝔇.componentForm_eq_of_mem_stepData hσ i ▸ hf i) h i).mulIntegrand _
        (CoreTerm.measurable_historyFactor _ a))
    (fun i x b _ ↦ congrFun₂
      ((Density.hasAveragedData_term_mulFactor_stepOpt hd a _ i).data_self x) b.1 b.2) p

variable {ϱ₀ : Density C G 0} {f₀ : ∀ i, (ϱ₀.term i).ComponentForm} (a : ℕ → ℝ)

/-- **The data of the terms of a run have a history at the points of their history sets** (Core,
`def:density`(iv), `thm:inductive`), at every order, if those of the terms of `ϱ₀` have, are
averages off the domains, and the state of these terms is local (`hasHistories_term_next` at
every step).  No hypothesis on the numbers of the steps is needed. -/
theorem hasHistories_term_run (hf : ∀ i, (f₀ i).StateLocal)
    (hf' : ∀ i, (f₀ i).ComponentLocal) (hd : ∀ i, (ϱ₀.term i).HasAveragedData 𝔇.c.cubeTest.hr)
    (h₀ : ∀ i, (ϱ₀.term i).HasHistories 𝔇.c) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasHistories 𝔇.c
  | 0, _ => h₀
  | n + 1, h => 𝔇.hasHistories_term_next (𝔇.stateLocal_runForm f₀ a hf n _)
      (𝔇.componentLocal_runForm f₀ a hf' n _) (𝔇.hasAveragedData_run f₀ a hd n _)
      (hasHistories_term_run hf hf' hd h₀ n (Nat.le_of_succ_le h)) (a n)

/-- **The terms of a run are carried by their history sets and the supports of their test
functions** (Core, `def:density`(iv), `lem:box-tests`, `thm:inductive`), at every order `n`, if
those of `ϱ₀` are and the step data of the run below `n` carry bounded factors
(`Density.StepData.FactorHyp`): the step (`Density.hasHistorySupport_term_stepOpt`), then the factor
and the operation (`hasHistorySupport_term_next`). -/
theorem hasHistorySupport_term_run (h₀ : ∀ i, (ϱ₀.term i).HasHistorySupport 𝔇.c) :
    ∀ (n : ℕ) (h : n ≤ C.k),
      (∀ j (hj : j < n), ∀ σ ∈ 𝔇.stepData (𝔇.runForm f₀ a j (hj.le.trans h)) (hj.trans_le h),
        σ.FactorHyp) →
      ∀ i, ((𝔇.run f₀ a n h).term i).HasHistorySupport 𝔇.c
  | 0, _, _ => h₀
  | n + 1, h, hyp => 𝔇.hasHistorySupport_term_next
      (Density.hasHistorySupport_term_stepOpt (hyp n n.lt_succ_self)
        (hasHistorySupport_term_run h₀ n (Nat.le_of_succ_le h)
          fun j hj ↦ hyp j (hj.trans n.lt_succ_self))) (a n)

end RunData

end WilsonLoop

end CoreLean
