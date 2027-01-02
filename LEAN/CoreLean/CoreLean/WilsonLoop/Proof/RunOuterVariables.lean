module

public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.OperationGaugeAction
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The outer fields on terms without large fields

The run records the outer variable of Core `lem:step-term` and cuts it to the remaining
outer bonds after Core `thm:r-operation`(v). For the top label this cut is zero.
`RunData.fluct_run_eq_zero_of_label_eq_top` applies at every order, including order zero
when the initial record vanishes.

## References

* Core, `def:step-operation`, `lem:step-term`, `def:r-operation`, `thm:r-operation`(v).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G}

/-- Before recording the variable of Core `lem:step-term`, zero outer fields stay zero. -/
theorem outerVariables_term_mulFactor_stepOpt_eq_zero {hk : n < C.k}
    (h : ∀ i x, (ϱ.term i).outerVariables x = 0) (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (p : ((ϱ.stepOpt σ).mulFactor a).Index) :
    ∀ x, (((ϱ.stepOpt σ).mulFactor a).term p).outerVariables x = 0 :=
  forall_term_stepOpt (p := fun T ↦ ∀ x, T.outerVariables x = 0) (fun σ _ p ↦
    CoreTerm.outerVariables_newStepTerm_eq_zero (h p.1) c (σ.componentForm p.1)
      (σ.setting p.1) (σ.hasReferenceFamilies p.1) p.2.region p.2.R σ.threshold p.2.newΛ) p

end Density

namespace RunData

variable (𝔇 : RunData C G) {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}

/-- At the run's step data, zero outer fields stay zero before the new variable of Core
`lem:step-term` is recorded. The terms of `RunData.fresh` record it, so this does not apply to
them. -/
theorem outerVariables_term_mulFactor_stepOpt_eq_zero
    (h : ∀ i x, (ϱ.term i).outerVariables x = 0) (a : ℝ)
    (p : (𝔇.fresh f hk a).Index) (x) :
    (((ϱ.stepOpt (𝔇.stepData f hk)).mulFactor a).term p).outerVariables x = 0 :=
  Density.outerVariables_term_mulFactor_stepOpt_eq_zero h a (𝔇.stepData f hk) p x

/-- Core `thm:r-operation`(v) leaves no outer bonds on the top label. -/
theorem outerVariables_next_eq_zero (a : ℝ) (𝔥 : ϱ.TermMarks hk.le)
    (p : (𝔇.next f hk 𝔥 a).Index)
    (hp : ((𝔇.next f hk 𝔥 a).term p).label = Label.top C (n + 1) hk) (x) :
    ((𝔇.next f hk 𝔥 a).term p).outerVariables x = 0 := by
  rw [CoreTerm.outerVariables_eq_latticeForm]
  have e : ((𝔇.next f hk 𝔥 a).term p).fluct x = 0 :=
    𝔇.fluct_recordedNext_eq_zero f hk 𝔥 a p hp x
  rw [e]
  funext j
  rcases le_or_gt j C.k with hj | hj
  · funext μ y
    exact Scales.latticeForm_apply hj _ μ y
  · exact Scales.latticeForm_of_lt hj _

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)

/-- In [WL] `def:construction` the record vanishes on terms without large fields,
assuming a zero initial record as in `Density.initial`. -/
theorem fluct_run_eq_zero_of_label_eq_top (a : ℕ → ℝ) (h₀ : ∀ i x, (ϱ₀.term i).fluct x = 0)
    (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label = Label.top C n h) (y) :
    ((𝔇.run f₀ a n h).term i).fluct y = 0 :=
  𝔇.fluct_recordedRun_eq_zero f₀ a h₀ n h i hi y

/-- On a term without large fields the lattice variables of [WL] `sec:collar-groups`
vanish if they vanish initially. -/
theorem outerVariables_run_eq_zero (h₀ : ∀ i x, (ϱ₀.term i).outerVariables x = 0)
    (a : ℕ → ℝ) (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index)
    (hi : ((𝔇.run f₀ a n h).term i).label.NoLargeFields) (x) :
    ((𝔇.run f₀ a n h).term i).outerVariables x = 0 := by
  cases n with
  | zero => exact h₀ i x
  | succ n =>
    exact 𝔇.outerVariables_next_eq_zero (f := 𝔇.runForm f₀ a n (Nat.le_of_succ_le h))
      (a n) (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) i (Label.noLargeFields_iff_eq_top.1 hi) x

end RunData

end WilsonLoop

end CoreLean
