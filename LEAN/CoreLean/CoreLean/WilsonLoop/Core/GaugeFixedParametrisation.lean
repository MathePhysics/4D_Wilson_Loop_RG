module

public import CoreLean.WilsonLoop.Core.ExactDecompositionProof
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Congruence
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.GaugeFixingDeterminant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.GramDeterminant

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

* `CoreLean.WilsonLoop.faddeevPopovOperator_eq_of_norm_eq`: the Faddeev–Popov operator depends on
  the gauge fixing only through the norms `‖A x‖`.
* `CoreLean.WilsonLoop.det_faddeevPopovOperator_eq_of_linearIsometryEquiv`: an isometry of the
  gauge parameters which matches the residual gauge parameters and the norms of the gauge fixings
  matches the Faddeev–Popov determinants.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.det_mul_det_of_isGaugeFixedParametrisation`,
  `IsLinearGaugeSetting.log_oneLoopFactor_of_isGaugeFixedParametrisation`: the one-loop factor
  from `Γ`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.exists_isGaugeFixedParametrisation`: every positive
  definite `Γ` of the dimension of `ker Q` has a gauge-fixed parametrisation, since the
  gauge-fixed form is positive definite on `ker Q`
  (`IsLinearGaugeSetting.inner_add_adjoint_comp_self_pos`).

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:linear-setting`, `S-eq:one-loop-factor`.
* Core `def:unit-average`(iii), `def:unit-form`, `eq:unit-gauge-fixing`.
-/

@[expose] public section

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

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Ybar] in
/-- **The Faddeev–Popov operator depends on the gauge fixing only through its norms**:
`(A D_0)ᵀ (A D_0) = (A' D_0)ᵀ (A' D_0)` when `‖A x‖ = ‖A' x‖` for every `x`
(`LinearMap.adjoint_comp_self_eq_of_norm_eq`); for instance for `A' = f A`, `f` an isometry. -/
theorem faddeevPopovOperator_eq_of_norm_eq {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar)
    {A : X →ₗ[ℝ] V} {A' : X →ₗ[ℝ] V'} (h : ∀ x, ‖A x‖ = ‖A' x‖) :
    faddeevPopovOperator D P A = faddeevPopovOperator D P A' :=
  adjoint_comp_self_eq_of_norm_eq fun _ ↦ h _

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Ybar] in
/-- **Isometric gauge fixings have the same Faddeev–Popov determinant**: for an isometry `F` of
the gauge parameters which maps the residual gauge parameters `ker P` onto `ker P'` and carries
the norms of the gauge fixing, `‖A' D' (F ω)‖ = ‖A D ω‖` on `ker P`,
`det((A D_0)ᵀ (A D_0)) = det((A' D'_0)ᵀ (A' D'_0))`
(`LinearMap.det_adjoint_comp_self_eq_of_norm_eq`). -/
theorem det_faddeevPopovOperator_eq_of_linearIsometryEquiv {X' Y' Ybar' V' : Type*}
    [NormedAddCommGroup X'] [InnerProductSpace ℝ X'] [NormedAddCommGroup Y']
    [InnerProductSpace ℝ Y'] [FiniteDimensional ℝ Y'] [NormedAddCommGroup Ybar']
    [InnerProductSpace ℝ Ybar'] [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {D : Y →ₗ[ℝ] X} {P : Y →ₗ[ℝ] Ybar} {A : X →ₗ[ℝ] V}
    {D' : Y' →ₗ[ℝ] X'} {P' : Y' →ₗ[ℝ] Ybar'} {A' : X' →ₗ[ℝ] V'} (F : Y ≃ₗᵢ[ℝ] Y')
    (hF : (ker P).map (F.toLinearEquiv : Y →ₗ[ℝ] Y') = ker P')
    (h : ∀ ω ∈ ker P, ‖A (D ω)‖ = ‖A' (D' (F ω))‖) :
    LinearMap.det (faddeevPopovOperator D P A) = LinearMap.det (faddeevPopovOperator D' P' A') :=
  det_adjoint_comp_self_eq_of_norm_eq
    ((F.submoduleMap (ker P)).trans (LinearIsometryEquiv.ofEq _ _ hF)) fun ω ↦ h ω ω.2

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

omit [FiniteDimensional ℝ Z] in
/-- **The gauge-fixed form is positive definite on the constraint** (Supplement
`S-prop:current-terms`(b)): `0 < ⟪x, (h + Aᵀ A) x⟫` for `0 ≠ x ∈ ker Q` when `A D_0` is
injective.  A zero of the form is a zero of `h`, a gauge direction `D ω`
(`mem_range_D_of_inner_eq_zero`); in `ker Q` it is a residual one, `P ω = 0`
(`Q D = D̄ P`, `D̄` injective), and `A` detects it. -/
theorem inner_add_adjoint_comp_self_pos (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hA : Injective (A ∘ₗ residualGauge D P)) {x : X} (hx : x ∈ ker Q) (hx0 : x ≠ 0) :
    0 < ⟪x, (h + A.adjoint ∘ₗ A) x⟫ := by
  have hh := hS.isPositive_h.inner_nonneg_right x
  rw [LinearMap.add_apply, inner_add_right, LinearMap.comp_apply, adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  refine (add_nonneg hh (sq_nonneg _)).lt_of_ne fun h0 ↦ hx0 ?_
  obtain ⟨hx', hAx⟩ := (add_eq_zero_iff_of_nonneg hh (sq_nonneg _)).1 h0.symm
  rw [sq_eq_zero_iff, norm_eq_zero] at hAx
  obtain ⟨ω, rfl⟩ := hS.mem_range_D_of_inner_eq_zero hx'
  have hω : ω ∈ ker P := by
    refine mem_ker.2 (hS.injective_Dbar ?_)
    rw [map_zero, ← LinearMap.comp_apply Dbar P, ← hS.Q_comp_D, LinearMap.comp_apply,
      mem_ker.1 hx]
  have : (⟨ω, hω⟩ : ker P) = 0 :=
    hA (by rw [map_zero, LinearMap.comp_apply, residualGauge_apply, hAx])
  rw [show ω = 0 from congrArg Subtype.val this, map_zero]

omit [FiniteDimensional ℝ Z] in
/-- **A positive definite form of the dimension of the constraint has a parametrisation of the
constraint through the gauge-fixed form** (Supplement `S-prop:current-terms`(b)): for a gauge
fixing `A` with `A D_0` injective and `Γ` symmetric and positive definite on a space `S` of the
dimension of `ker Q`, there is `C : S → X`, injective with range `ker Q`, with
`Γ = Cᵀ (h + Aᵀ A) C`: the gauge-fixed form is positive definite on `ker Q`
(`inner_add_adjoint_comp_self_pos`), and positive definite forms of the same dimension are
congruent (`LinearMap.IsSymmetric.exists_eq_adjoint_comp_comp_of_range_eq`).  With `C`
existential, `Γ = Cᵀ (h + Aᵀ A) C` is therefore no constraint beyond positivity; the content of a
parametrisation is its Jacobian `det(Cᵀ C)`, which
`log_oneLoopFactor_of_isGaugeFixedParametrisation` fixes. -/
theorem exists_eq_adjoint_comp_comp (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hA : Injective (A ∘ₗ residualGauge D P)) (hΓ : Γ.IsSymmetric)
    (hΓ' : ∀ s, s ≠ 0 → 0 < ⟪s, Γ s⟫) (hd : finrank ℝ S = finrank ℝ (ker Q)) :
    ∃ C : S →ₗ[ℝ] X, Injective C ∧ range C = ker Q ∧ Γ = C.adjoint ∘ₗ (h + A.adjoint ∘ₗ A) ∘ₗ C :=
  hΓ.exists_eq_adjoint_comp_comp_of_range_eq hΓ'
    (hS.isPositive_h.isSymmetric.add (isPositive_adjoint_comp_self A).isSymmetric)
    (fun _ hx hx0 ↦ hS.inner_add_adjoint_comp_self_pos hA hx hx0) hd

omit [FiniteDimensional ℝ Z] in
/-- **Every positive definite form of the dimension of the constraint has a gauge-fixed
parametrisation** for a gauge fixing `A` with `A D_0` bijective (`exists_eq_adjoint_comp_comp`). -/
theorem exists_isGaugeFixedParametrisation (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hA : Bijective (A ∘ₗ residualGauge D P)) (hΓ : Γ.IsSymmetric)
    (hΓ' : ∀ s, s ≠ 0 → 0 < ⟪s, Γ s⟫) (hd : finrank ℝ S = finrank ℝ (ker Q)) :
    ∃ C, IsGaugeFixedParametrisation D h Q P C A Γ := by
  obtain ⟨C, hCi, hCr, hΓC⟩ := hS.exists_eq_adjoint_comp_comp hA.1 hΓ hΓ' hd
  exact ⟨C, hCi, hCr, hA, hΓC⟩

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
