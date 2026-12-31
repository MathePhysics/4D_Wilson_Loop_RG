module

public import CoreLean.Algebra

/-!
# The exponentials `e^{if}` of a holomorphic family of matrices

For a holomorphic family `f` of matrices, `e^{if}` and its inverse `e^{-if}` are holomorphic; for
`X ∈ 𝔤^c` the exponential `e^{iX}` lies in `G^c`.  These facts are used wherever a complex gauge
transformation `e^{iλ}` is differentiated in `λ`.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_exp_I_smul`, `CoreLean.WilsonLoop.analyticAt_exp_neg_I_smul`:
  `e^{if}` and `e^{-if}` are holomorphic, as matrices.
* `CoreLean.WilsonLoop.analyticAt_expU_I_smul`, `CoreLean.WilsonLoop.analyticAt_expU_I_smul_inv`:
  the same for `e^{if}` as an element of `GL_N(ℂ)` and for its inverse.
* `CoreLean.GaugeGroup.expU_I_smul_mem_complexified`: `e^{iX} ∈ G^c` for `X ∈ 𝔤^c`.

## References

* Core `def:group`(i).
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `e^{iX} ∈ G^c` for `X ∈ 𝔤^c` (Core `def:group`(i)).  For `X ∈ 𝔤` see
`GaugeGroup.expU_I_smul_mem`. -/
theorem GaugeGroup.expU_I_smul_mem_complexified {G : GaugeGroup N} {X : Mat} (hX : X ∈ G.lieC) :
    expU (I • X) ∈ G.complexified :=
  Subgroup.subset_closure ⟨X, hX, rfl⟩

namespace WilsonLoop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `e^{if}` is holomorphic where `f` is. -/
theorem analyticAt_exp_I_smul {f : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) :
    AnalyticAt ℂ (fun e ↦ NormedSpace.exp (I • f e)) e :=
  (NormedSpace.exp_analytic _).comp (hf.const_smul (c := I))

/-- `e^{-if}` is holomorphic where `f` is. -/
theorem analyticAt_exp_neg_I_smul {f : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) :
    AnalyticAt ℂ (fun e ↦ NormedSpace.exp (-(I • f e))) e :=
  (NormedSpace.exp_analytic _).comp (hf.const_smul (c := I)).neg

/-- `e^{if}`, as an element of `GL_N(ℂ)`, is holomorphic where `f` is. -/
theorem analyticAt_expU_I_smul {f : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) :
    AnalyticAt ℂ (fun e ↦ ((expU (I • f e) : GLN) : Mat)) e :=
  analyticAt_exp_I_smul hf

/-- The inverse of `e^{if}` in `GL_N(ℂ)` is holomorphic where `f` is. -/
theorem analyticAt_expU_I_smul_inv {f : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) :
    AnalyticAt ℂ (fun e ↦ (((expU (I • f e))⁻¹ : GLN) : Mat)) e := by
  simp only [expU_inv]
  exact analyticAt_exp_neg_I_smul hf

end WilsonLoop

end CoreLean
