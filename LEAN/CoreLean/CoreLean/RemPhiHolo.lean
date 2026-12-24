module

public import CoreLean.NearActionAnalytic
public import CoreLean.RemPhiLocal

@[expose] public section

/-! # `Φ_□` is holomorphic in the field

The proof of `lem:remainder-local`: "The sum over the … plaquettes is holomorphic in the parameters, `A` and the
quadruple": the term of a plaquette of `A(ζ, e^{ia𝐀}𝐔)` is `1 − tr re` of a product of exponentials of the values of
`𝐀` (`analyticAt_actionTerm_expMul`).
* `analyticAt_phiBox`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Φ_□` is holomorphic in the field.** -/
theorem analyticAt_phiBox [NeZero N] (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) (A₀ : Form1 N n) :
    AnalyticAt ℂ (fun A => DirectAction.phiBox ζ U η A) A₀ := by
  unfold DirectAction.phiBox actionW
  refine AnalyticAt.sub ?_ analyticAt_const
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
    Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact analyticAt_const.mul (analyticAt_actionTerm_expMul (η : ℂ) U A₀ μ ν x)
  · exact analyticAt_const

end CoreLean
