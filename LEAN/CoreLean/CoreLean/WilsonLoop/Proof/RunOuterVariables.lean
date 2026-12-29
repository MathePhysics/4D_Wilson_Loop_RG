module

public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.OperationGaugeAction
public import CoreLean.WilsonLoop.Proof.RunData

/-!
# The terms of the run have no outer variables

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`) adds the outer variable
`A'^out` of a step to the fields of the label.  The new terms of a step are formed here without it
(debt #920), and the operation `𝐑` makes no new ones, so the terms of a run have no outer variables
if those of `ϱ₀` have none.

This is a fact about the run as it is formed now, not about the construction of the Core.  It is
used for the gauge covariance of the state after an operation
(`DensityTerm.ComponentForm.GaugeAction.StateCovariant.rCoreForm`), which needs that the outer
variables vanish near the first class.

## Main statements

* `RunData.outerVariables_fresh_eq_zero`: the terms of `F T ϱ` have no outer variables if those of
  `ϱ` have none.
* `RunData.outerVariables_run_eq_zero`: so for the terms along a run.

## References

* Core, `def:step-operation`, `lem:step-term`, `def:r-operation`, `thm:r-operation`(v).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G}

/-- **The terms of `F T ϱ` have no outer variables** if those of `ϱ` have none. -/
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

/-- **The terms of `F T ϱ` have no outer variables** if those of `ϱ` have none, at the step data of
the run. -/
theorem outerVariables_fresh_eq_zero (h : ∀ i x, (ϱ.term i).outerVariables x = 0) (a : ℝ)
    (p : (𝔇.fresh f hk a).Index) (x) : ((𝔇.fresh f hk a).term p).outerVariables x = 0 :=
  Density.outerVariables_term_mulFactor_stepOpt_eq_zero h a (𝔇.stepData f hk) p x

/-- **The terms of `𝐑 F T ϱ` have no outer variables** if those of `ϱ` have none. -/
theorem outerVariables_next_eq_zero (h : ∀ i x, (ϱ.term i).outerVariables x = 0) (a : ℝ)
    (𝔥 : ϱ.TermMarks hk.le) (p : (𝔇.next f hk 𝔥 a).Index) (x) :
    ((𝔇.next f hk 𝔥 a).term p).outerVariables x = 0 :=
  CoreTerm.outerVariables_rCoreTerm_eq_zero (𝔇.outerVariables_fresh_eq_zero (f := f) h a p.1)
    (𝔇.nextData f hk 𝔥 a p.1) 𝔇.hL _ _ 𝔇.s 𝔇.c 𝔇.c.𝔱 p.2.2.choice x

/-- **The terms of the densities of a run have no outer variables** if those of `ϱ₀` have none, as
the term of the construction has (`Density.outerVariables_initialTerm`). -/
theorem outerVariables_run_eq_zero {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (h₀ : ∀ i x, (ϱ₀.term i).outerVariables x = 0) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index) (x),
      ((𝔇.run f₀ a n h).term i).outerVariables x = 0
  | 0, _ => h₀
  | n + 1, h =>
    𝔇.outerVariables_next_eq_zero (outerVariables_run_eq_zero f₀ h₀ a n (Nat.le_of_succ_le h)) _ _

end RunData

end WilsonLoop

end CoreLean
