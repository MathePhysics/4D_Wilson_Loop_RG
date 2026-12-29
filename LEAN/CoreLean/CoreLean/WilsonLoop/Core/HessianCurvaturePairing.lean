module

public import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.ValFormL2

/-!
# The Hessian at the trivial configuration is the pairing of the curvatures

Core `lem:hessian`(ii), `eq:hessian-form` at `U = 1`, where the curvature part `Δ'(1)` vanishes:
`𝐇(1) = D^*D` (upstream's `RetainedUnit.hessLin_oneC`), and `D A = ∂A` at the spacing `1` for a
form with values in `𝔤`.  So the bilinear form of the Hessian on the `𝔤`-valued `ℓ²` `1`-forms is
the pairing `⟨∂A, ∂A'⟩` of their curvatures (`curvaturePairing`), the polarised form of
`inner_levelHessian_one`: `⟪δ, 𝐇(1) X⟫ = ⟨∂X, ∂δ⟩`
(`inner_levelHessian_one_eq_curvaturePairing`).  This is how the criticality of Core
`prop:momentum-space`(iv), stated with `⟨∂A, ∂δ⟩`, reads on the operators of the levels.

## Main statements

* `inner_levelHessian_one_eq_curvaturePairing`: `⟪δ, 𝐇(1) X⟫ = ⟨∂X, ∂δ⟩`.

## References

* Core `lem:hessian`(ii), `eq:hessian-form`, `lem:covariance`(i), `prop:momentum-space`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped LieSpace RealInnerProductSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The Hessian at `U = 1` is the pairing of the curvatures** (Core `lem:hessian`(ii),
`eq:hessian-form`, the polarised `inner_levelHessian_one`): for `𝔤`-valued `ℓ²` `1`-forms `X`,
`δ` of the torus, `⟪δ, 𝐇(1) X⟫ = ⟨∂X, ∂δ⟩` (`curvaturePairing`).  At `U = 1` the Hessian is
`D^*D` (`RetainedUnit.hessLin_oneC`), and `⟨δ, D^*DX⟩ = ⟨∂X, ∂δ⟩` at the spacing `1`
(`pairForm1_valForm_dStarD_oneC`). -/
theorem inner_levelHessian_one_eq_curvaturePairing (X δ : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪δ, levelHessian hG (1 : Config N n) X⟫ = curvaturePairing (LieSpace hG) X.ofLp δ.ofLp := by
  rw [levelHessian, LieSpace.compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply,
    LieSpace.inner_projForm1L2, LinearMap.restrictScalars_apply,
    ← RelativeAverage.oneC_eq_one,
    RetainedUnit.hessLin_oneC hG one_ne_zero, valForm1L2_apply_eq_valForm,
    valForm1L2_apply_eq_valForm, ← dStarD_apply, ← ConcretePairing.pairForm1_apply,
    pairForm1_valForm_dStarD_oneC 1 hG one_ne_zero, one_pow, one_mul, Complex.ofReal_re]

end CoreLean.WilsonLoop
