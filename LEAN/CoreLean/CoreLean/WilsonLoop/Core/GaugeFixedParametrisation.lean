module

public import CoreLean.WilsonLoop.Core.ExactDecompositionProof
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.GaugeFixingDeterminant

@[expose] public section

/-!
# The one-loop factor from a gauge-fixed parametrisation of the constraint

Supplement `S-prop:current-terms`, step (b) of its proof, in the general setting
`S-eq:linear-setting` (`IsLinearGaugeSetting D h Q P D̄`).  The source computes the Gaussian
integral of `e^{-⟪x, h x⟫/2}` under the constraint `δ(Q x)`, over a slice of the residual gauge
orbits `D(Y_0)`, `Y_0 = ker P`, through

* a parametrisation `C : S → X` of the constraint, injective with range `ker Q` (the map `𝒫 = C`
  of Core `def:unit-average`(iii), "the constraint `δ(L Q̃ B')` is solved by the parametrisation
  `B' = 𝒫 B''`");
* a gauge fixing `A : X → V` of the residual gauge directions, `A D_0` bijective (the linear part
  of the gauge-fixing function `𝐆^{(2)}(B') = |A B'|²` of Core `eq:unit-gauge-fixing`, whose
  slice is the axial one);

the operator of the integral in the variable of `S` is then `Γ = Cᵀ (h + Aᵀ A) C`
(`IsGaugeFixedParametrisation`).  Its determinant is that of the one-loop factor
`Z_k[h] = det(Q Qᵀ)^{-1/2} det(h|_W)^{-1/2} det(D_0ᵀ D_0)^{1/2}` (`oneLoopFactor`) up to the
Jacobian `det(Cᵀ C)` of the parametrisation and the Faddeev–Popov determinant
`det((A D_0)ᵀ (A D_0)) / det(D_0ᵀ D_0)` of the gauge fixing
(`IsLinearGaugeSetting.det_mul_det_of_isGaugeFixedParametrisation`):

`det Γ · det(D_0ᵀ D_0) = det(Cᵀ C) · det((A D_0)ᵀ (A D_0)) · det(h|_W)`,

`log Z_k[h] = ½ (log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q Qᵀ) - log det Γ)`
(`IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`).

## Main definitions

* `CoreLean.WilsonLoop.IsGaugeFixedParametrisation D h Q P C A Γ`: `C` parametrises `ker Q`, `A`
  fixes the residual gauge directions, and `Γ = Cᵀ (h + Aᵀ A) C`.
* `CoreLean.WilsonLoop.faddeevPopovOperator D P A`: the Faddeev–Popov operator
  `(A D_0)ᵀ (A D_0)` on the residual gauge parameters.

## Main statements

* `CoreLean.WilsonLoop.IsLinearGaugeSetting.det_mul_det_of_isGaugeFixedParametrisation`,
  `IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`: the one-loop factor
  from `Γ`.

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:linear-setting`, `S-eq:one-loop-factor`.
* Core `def:unit-average`(iii), `def:unit-form`, `eq:unit-gauge-fixing`.
-/

open Function LinearMap Module Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar S V : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A gauge-fixed parametrisation of the constraint** (Supplement `S-prop:current-terms`(b)):
`C : S → X` is injective with range `ker Q`, so that it parametrises the constraint `Q x = 0`;
`A : X → V` fixes the residual gauge directions `D(Y_0)`, `Y_0 = ker P`, in the sense that
`A D_0` is bijective (`residualGauge`); and `Γ = Cᵀ (h + Aᵀ A) C` is the operator of the
gauge-fixed form in the variable of `S`. -/
structure IsGaugeFixedParametrisation (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z)
    (P : Y →ₗ[ℝ] Ybar) (C : S →ₗ[ℝ] X) (A : X →ₗ[ℝ] V) (Γ : S →ₗ[ℝ] S) : Prop where
  /-- The parametrisation is injective. -/
  injective_C : Injective C
  /-- The parametrisation covers the constraint. -/
  range_C : range C = ker Q
  /-- The gauge fixing detects every residual gauge direction exactly once. -/
  bijective_comp_residualGauge : Bijective (A ∘ₗ residualGauge D P)
  /-- The operator of the gauge-fixed form in the variable of `S`. -/
  eq_adjoint_comp_comp : Γ = C.adjoint ∘ₗ (h + A.adjoint ∘ₗ A) ∘ₗ C

/-- **The Faddeev–Popov operator** `(A D_0)ᵀ (A D_0)` of a gauge fixing `A : X → V` of the residual
gauge directions, on the residual gauge parameters `Y_0 = ker P` (`residualGauge`): the Gram
operator of the gauge-fixing function along the residual gauge orbits.  The Faddeev–Popov
determinant of the gauge fixing is `det((A D_0)ᵀ (A D_0)) / det(D_0ᵀ D_0)`. -/
abbrev faddeevPopovOperator (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) (A : X →ₗ[ℝ] V) :
    ker P →ₗ[ℝ] ker P :=
  (A ∘ₗ residualGauge D P).adjoint ∘ₗ (A ∘ₗ residualGauge D P)

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z} {C : S →ₗ[ℝ] X} {A : X →ₗ[ℝ] V} {Γ : S →ₗ[ℝ] S}

omit [FiniteDimensional ℝ Z] in
/-- **The determinant of a gauge-fixed parametrisation** (Supplement `S-prop:current-terms`(b):
"the axial slice has the Faddeev–Popov determinant one, and the integral … is `Z^{(k)}[h]` up to a
constant"): `det Γ · det(D_0ᵀ D_0) = det(Cᵀ C) · det((A D_0)ᵀ (A D_0)) · det(h|_W)`, with
`W = ker Q ⊖ D(Y_0)`.  The parametrisation contributes `det(Cᵀ C)`
(`LinearMap.det_adjoint_comp_comp_of_injective`), and the gauge fixing on `ker Q` the
Faddeev–Popov determinant (`LinearMap.IsSymmetric.det_compress_add_adjoint_comp_mul_det`). -/
theorem det_mul_det_of_isGaugeFixedParametrisation (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hC : IsGaugeFixedParametrisation D h Q P C A Γ) :
    LinearMap.det Γ * LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P)) =
      LinearMap.det (C.adjoint ∘ₗ C) *
        LinearMap.det (faddeevPopovOperator D P A) *
          LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ)) := by
  have hhD : h ∘ₗ residualGauge D P = 0 := by
    rw [residualGauge, ← LinearMap.comp_assoc, hS.h_comp_D, zero_comp]
  have hDK (ω : ker P) : residualGauge D P ω ∈ ker Q := by
    rw [mem_ker, residualGauge_apply, ← LinearMap.comp_apply Q D, hS.Q_comp_D,
      LinearMap.comp_apply, mem_ker.1 ω.2, map_zero]
  rw [hC.eq_adjoint_comp_comp, det_adjoint_comp_comp_of_injective _ hC.injective_C, hC.range_C,
    ← adjoint_comp_self_residualGauge, mul_assoc,
    hS.isPositive_h.isSymmetric.det_compress_add_adjoint_comp_mul_det hhD hDK
      hC.bijective_comp_residualGauge,
    range_residualGauge, mul_assoc]

/-- **The one-loop factor from a gauge-fixed parametrisation** (Supplement
`S-prop:current-terms`(b)):
`log Z_k[h] = ½ (log det(Cᵀ C) + log det((A D_0)ᵀ (A D_0)) - log det(Q Qᵀ) - log det Γ)`.  The
Gaussian integral of `Γ` is `Z_k[h]` up to the Jacobians of the parametrisation and of the
constraint and the Faddeev–Popov determinant of the gauge fixing
(`det_mul_det_of_isGaugeFixedParametrisation`, `log_oneLoopFactor_eq_log_det`). -/
theorem log_oneLoopFactor_of_isGaugeFixedParametrisation
    (hS : IsLinearGaugeSetting D h Q P Dbar) (hC : IsGaugeFixedParametrisation D h Q P C A Γ) :
    Real.log (oneLoopFactor D h Q P) =
      (Real.log (LinearMap.det (C.adjoint ∘ₗ C)) +
        Real.log (LinearMap.det (faddeevPopovOperator D P A)) -
        Real.log (LinearMap.det (Q ∘ₗ Q.adjoint)) - Real.log (LinearMap.det Γ)) / 2 := by
  have hg := hS.det_compress_adjoint_comp_self_ker_pos
  have hw := hS.det_compress_ker_inf_orthogonal_pos
  have hc := det_adjoint_comp_self_pos hC.injective_C
  have hf := det_adjoint_comp_self_pos hC.bijective_comp_residualGauge.1
  have key := hS.det_mul_det_of_isGaugeFixedParametrisation hC
  have hΓ : 0 < LinearMap.det Γ := pos_of_mul_pos_left (key ▸ by positivity) hg.le
  have hlog := congrArg Real.log key
  rw [Real.log_mul hΓ.ne' hg.ne', Real.log_mul (by positivity) hw.ne',
    Real.log_mul hc.ne' hf.ne'] at hlog
  rw [hS.log_oneLoopFactor_eq_log_det]
  linarith

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
