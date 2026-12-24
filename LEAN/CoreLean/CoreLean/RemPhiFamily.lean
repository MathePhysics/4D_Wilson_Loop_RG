module

public import CoreLean.RemPhiHolo
public import CoreLean.DA4
public import CoreLean.DD1a

@[expose] public section

/-! # `Φ_□` along holomorphic families

`lem:remainder-local`(ii): the cube functions are holomorphic in the quadruple. `Φ_□(𝐀) = A(ζ, e^{iη𝐀}𝐔) − A(ζ, 𝐔)` is
holomorphic jointly in the configuration and the form: along a family `s ↦ (V(s), A(s))` with `V(s)`, `V(s)⁻¹` and
`A(s)` holomorphic (`analyticAt_actionTerm_family` for each plaquette, the second action with the form `0`).
* `phiBox_analyticAt_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Φ_□` is holomorphic along holomorphic families of configurations and forms.** -/
theorem phiBox_analyticAt_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (ζ : Site n → ℝ) (η : ℝ)
    (V : E → Config N n) (A : E → Form1 N n) (s₀ : E)
    (hV : ∀ μ y, AnalyticAt ℂ (fun s => ((V s μ y : GLN) : Mat)) s₀)
    (hVi : ∀ μ y, AnalyticAt ℂ (fun s => (((V s μ y)⁻¹ : GLN) : Mat)) s₀) (hA : AnalyticAt ℂ A s₀) :
    AnalyticAt ℂ (fun s => DirectAction.phiBox ζ (V s) η (A s)) s₀ := by
  unfold DirectAction.phiBox actionW
  refine AnalyticAt.sub ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
      Finset.analyticAt_fun_sum _ fun ν _ => ?_
    split_ifs
    · exact analyticAt_const.mul (DirectAction.analyticAt_actionTerm_family (η : ℂ) V A s₀ hV hVi hA μ ν x)
    · exact analyticAt_const
  · refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
      Finset.analyticAt_fun_sum _ fun ν _ => ?_
    split_ifs
    · have h := DirectAction.analyticAt_actionTerm_family (η : ℂ) V (fun _ => 0) s₀ hV hVi analyticAt_const μ ν x
      simp only [RetainedSmallField.expMul_zero'] at h
      exact analyticAt_const.mul h
    · exact analyticAt_const

end CoreLean
