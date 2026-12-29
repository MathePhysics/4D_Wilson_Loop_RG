module

public import CoreLean.DA4
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
public import CoreLean.WilsonLoop.Lattice.ConfigFamily

/-!
# The Wilson action is real analytic along analytic families of configurations

The Wilson action `A(U)` (`CoreLean.action`) is a polynomial in the values of the configuration
and their inverses on the positive bonds, so it is holomorphic in the matrix coordinates of the
configuration near every configuration (upstream's `DirectAction.analyticAt_actionTerm_family`),
and real analytic along every real analytic family of configurations (`Config.AnalyticFamilyAt`).
The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads it so in the remark after
`thm:background-field` ("the least action is a real analytic function of the data") and in the
remainder of the fluctuation, `eq:fluctuation-weight`.

## Main statements

* `CoreLean.Config.analyticAt_action_ofForm`: `X ↦ A(ofForm X)` is holomorphic at the matrix
  coordinates of every configuration.
* `CoreLean.Config.AnalyticFamilyAt.analyticAt_action`,
  `CoreLean.Config.AnalyticFamilyAt.analyticAt_re_action`: the action and its real part along a
  real analytic family.

## References

* Core, the remark after `thm:background-field`, `eq:fluctuation-weight`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Config

variable {N n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : E → Config N n} {p₀ : E}

/-- **The action is holomorphic in the matrix coordinates of the configuration**: `X ↦ A(X)`, the
configuration `ofForm X` having the values `X` where they are invertible, is holomorphic at the
coordinates of every configuration (upstream's `analyticAt_actionTerm_family`). -/
theorem analyticAt_action_ofForm (U₀ : Config N n) :
    AnalyticAt ℂ (fun X ↦ action (ofForm X)) (toForm U₀) := by
  unfold action
  refine Finset.analyticAt_fun_sum _ fun x _ ↦ Finset.analyticAt_fun_sum _ fun μ _ ↦
    Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
  split_ifs
  · have h := DirectAction.analyticAt_actionTerm_family 1 ofForm (fun _ ↦ 0) (toForm U₀)
      (analyticAt_ofForm_apply_toForm U₀)
      (fun σ w ↦ RelativeAverage.inv_analyticAt (analyticAt_ofForm_apply_toForm U₀ σ w))
      analyticAt_const μ ν x
    refine h.congr (.of_forall fun X ↦ ?_)
    unfold expMul
    simp only [mul_one, Pi.zero_apply, smul_zero, expU_zero, ofForm_apply, one_mul]
    rfl
  · exact analyticAt_const

/-- **The action is real analytic along real analytic families of configurations**
(`analyticAt_action_ofForm`, `analyticAt_comp_of_analyticAt_ofForm`). -/
theorem AnalyticFamilyAt.analyticAt_action (hU : AnalyticFamilyAt U p₀) :
    AnalyticAt ℝ (fun p ↦ action (U p)) p₀ :=
  analyticAt_comp_of_analyticAt_ofForm (analyticAt_action_ofForm (U p₀)) hU

/-- **The real part of the action is real analytic along real analytic families.** -/
theorem AnalyticFamilyAt.analyticAt_re_action (hU : AnalyticFamilyAt U p₀) :
    AnalyticAt ℝ (fun p ↦ (action (U p)).re) p₀ :=
  (Complex.reCLM.analyticAt _).comp hU.analyticAt_action

end Config

end CoreLean
