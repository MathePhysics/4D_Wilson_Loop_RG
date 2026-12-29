module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The identities of the linear setting of the gauge fixing

Supplement `S-eq:linear-setting`, `S-eq:covariance-of-average`: finite-dimensional inner product
spaces `X`, `Y`, `Z`, `Ȳ` over `𝕜 = ℝ` or `ℂ` and linear maps

`D : Y → X`, `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`, `D̄ : Ȳ → Z`

(the linearised gauge action, the gauge invariant Hessian, the linearised average of the
`1`-forms, the average of the `0`-forms and the coarse gauge action) with

`h ≥ 0`, `h D = 0`, `P Pᵀ = 1`, `Q D = D̄ P`.

The identities `P Pᵀ = 1` and `Q D = D̄ P` hold at every background; `h ≥ 0` and `h D = 0` are
hypotheses on the background, true at `U = 1`.  Two sets of hypotheses add to them what is needed
of the kernels:

* the setting of the exact decomposition (`CoreLean.WilsonLoop.IsLinearGaugeSetting`, over `ℝ`):
  `D` and `D̄` injective, `h` positive definite on `(ran D)^⊥` and `Q` onto;
* the setting of the Landau operators (`CoreLean.WilsonLoop.IsLandauGaugeSetting`), which holds
  at the trivial background `U = 1`, where `D` kills the constants: the harmonic forms whose
  average is exact vanish, `ker D̄ ⊆ P(ker D)`, and `ker D ∩ ker P = 0`.

## Main definitions

* `CoreLean.WilsonLoop.IsLinearGaugeIdentities D h Q P D̄`: the identities.

## Main statements

* `CoreLean.WilsonLoop.IsLinearGaugeIdentities.surjective_P`: `P` is onto, since `P Pᵀ = 1`.

## References

* Supplement `S-eq:linear-setting`, `S-eq:covariance-of-average` (`BALABAN_SUPPLEMENT.tex`).
-/

@[expose] public section

open LinearMap Function

namespace CoreLean.WilsonLoop

variable {𝕜 X Y Ybar Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace 𝕜 Ybar] [FiniteDimensional 𝕜 Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z]

/-- **The identities of the linear setting of the gauge fixing** (Supplement
`S-eq:linear-setting`, `S-eq:covariance-of-average`): `h` is positive (symmetric and
nonnegative), `h D = 0`, `P Pᵀ = 1` and `Q D = D̄ P`. -/
structure IsLinearGaugeIdentities (D : Y →ₗ[𝕜] X) (h : X →ₗ[𝕜] X) (Q : X →ₗ[𝕜] Z)
    (P : Y →ₗ[𝕜] Ybar) (Dbar : Ybar →ₗ[𝕜] Z) : Prop where
  isPositive_h : h.IsPositive
  h_comp_D : h ∘ₗ D = 0
  P_comp_adjoint : P ∘ₗ P.adjoint = LinearMap.id
  Q_comp_D : Q ∘ₗ D = Dbar ∘ₗ P

namespace IsLinearGaugeIdentities

variable {D : Y →ₗ[𝕜] X} {h : X →ₗ[𝕜] X} {Q : X →ₗ[𝕜] Z} {P : Y →ₗ[𝕜] Ybar}
  {Dbar : Ybar →ₗ[𝕜] Z}

/-- The average of the `0`-forms is onto, since `P Pᵀ = 1` (Supplement `S-eq:linear-setting`;
used in the proof of `S-cor:one-step`). -/
theorem surjective_P (hS : IsLinearGaugeIdentities D h Q P Dbar) : Surjective P := fun y ↦
  ⟨P.adjoint y, LinearMap.congr_fun hS.P_comp_adjoint y⟩

/-- `h D ω = 0`. -/
theorem h_apply_D (hS : IsLinearGaugeIdentities D h Q P Dbar) (ω : Y) : h (D ω) = 0 := by
  rw [← LinearMap.comp_apply, hS.h_comp_D, LinearMap.zero_apply]

/-- `Q D ω = D̄ P ω`. -/
theorem Q_apply_D (hS : IsLinearGaugeIdentities D h Q P Dbar) (ω : Y) :
    Q (D ω) = Dbar (P ω) := by
  rw [← LinearMap.comp_apply, hS.Q_comp_D, LinearMap.comp_apply]

end IsLinearGaugeIdentities

end CoreLean.WilsonLoop
