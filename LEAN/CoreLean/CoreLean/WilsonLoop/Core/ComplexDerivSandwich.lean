module

public import CoreLean.WilsonLoop.Core.ComplexDerivFamily
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochFibreNorm

/-!
# The derivative of a symmetrised product `Aᵀ M C`

A form which is linear in a second field `y`, such as the Hessian difference `K(U, J)` in the
current `J`, is a symmetrised product `S(x)(y) = A(x)ᵀ M(y) C(x) + (A(x)ᵀ M(y) C(x))ᵀ` with a middle
factor `M(y)` which does not depend on the first field `x`.  This file bounds the sesquilinear form
of its derivative in `x` at the complex fields by the norms of the values of `A`, `C` and of their
derivatives at the two arguments.  On Bloch fields each of these norms has the momentum of its own
argument: the bound keeps the momenta apart, as an operator norm would not.

## Main definitions

* `symmSandwich`: the bilinear map `y ↦ Aᵀ M(y) C + (Aᵀ M(y) C)ᵀ`.

## Main statements

* `norm_toWithInner_extendLinear_extendHom_le`: the bound of the complex extension of a linear
  family of operators.
* `norm_sesqExtend_complexDerivFamily_symmSandwich_le`: **the bound of the derivative**.

## References

* Supplement `S-eq:hessian-difference`, `S-prop:top-level` (c), "First order in `J` and in `U`".
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

noncomputable section

/-! ### Norms in the complexification of an inner product space -/

namespace RealForm

/-- **The inequality of Cauchy–Schwarz for the extended inner product.** -/
theorem norm_sesqExtend_inner_le {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup V] [Module ℂ V] (e : RealForm E V) (x y : V) :
    ‖e.sesqExtend (innerₗ E) x y‖ ≤ ‖e.toWithInner x‖ * ‖e.toWithInner y‖ := by
  rw [← inner_toWithInner, mul_comm]
  exact norm_inner_le_norm _ _

/-- **The complex extension of a linear family of operators is bounded** by twice the bound at the
real and at the imaginary part. -/
theorem norm_toWithInner_extendLinear_extendHom_le {Y Vy E E' V V' : Type*} [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Vy] [Module ℂ Vy] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] (ey : RealForm Y Vy) (e : RealForm E V) (e' : RealForm E' V')
    (M : Y →ₗ[ℝ] E →ₗ[ℝ] E') {y : Vy} {c : ℝ} (hc : 0 ≤ c)
    (hre : ∀ x, ‖M (ey.reHom y) x‖ ≤ c * ‖x‖) (him : ∀ x, ‖M (ey.imHom y) x‖ ≤ c * ‖x‖) (x : V) :
    ‖e'.toWithInner (ey.extendLinear (e.extendHom e' ∘ₗ M) y x)‖ ≤ 2 * c * ‖e.toWithInner x‖ := by
  have h : ey.extendLinear (e.extendHom e' ∘ₗ M) y =
      e.extendHom e' (M (ey.reHom y)) + Complex.I • e.extendHom e' (M (ey.imHom y)) := by
    conv_lhs => rw [← ey.incl_reHom_add_I_smul_incl_imHom y]
    rw [map_add, map_smul, extendLinear_incl, extendLinear_incl]
    rfl
  rw [h, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
  linarith [norm_toWithInner_extendHom_le e e' hc hre x,
    norm_toWithInner_extendHom_le e e' hc him x]

end RealForm

namespace CoreLean.WilsonLoop

variable {Z Vz Y Vy V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] (ez : RealForm Z Vz)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Vy] [Module ℂ Vy] (ey : RealForm Y Vy)
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-! ### The product `Aᵀ M C` -/

/-- The product `y ↦ Aᵀ M(y) C`, linear in `y`. -/
def sandwich (A C : V →L[ℝ] W) (M : Y →L[ℝ] W →L[ℝ] W) : Y →L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.compL ℝ V W V (ContinuousLinearMap.adjoint A)).comp
    (((ContinuousLinearMap.compL ℝ V W W).flip C).comp M)

/-- **The symmetrised product** `y ↦ Aᵀ M(y) C + (Aᵀ M(y) C)ᵀ`, linear in `y`. -/
def symmSandwich (A C : V →L[ℝ] W) (M : Y →L[ℝ] W →L[ℝ] W) : Y →L[ℝ] V →L[ℝ] V :=
  sandwich A C M +
    (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := V)).toContinuousLinearMap.comp
      (sandwich A C M)

theorem symmSandwich_apply (A C : V →L[ℝ] W) (M : Y →L[ℝ] W →L[ℝ] W) (y : Y) :
    symmSandwich A C M y = (ContinuousLinearMap.adjoint A).comp ((M y).comp C) +
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint A).comp ((M y).comp C)) :=
  rfl

private theorem contDiffAt_sandwich {A C : Z → V →L[ℝ] W} {k : WithTop ℕ∞}
    (hA : ContDiffAt ℝ k A 0) (hC : ContDiffAt ℝ k C 0) (M : Y →L[ℝ] W →L[ℝ] W) :
    ContDiffAt ℝ k (fun x ↦ sandwich (A x) (C x) M) 0 := by
  have hA' : ContDiffAt ℝ k (fun x ↦ ContinuousLinearMap.adjoint (A x)) 0 :=
    (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).contDiff.contDiffAt.comp 0 hA
  exact ((ContinuousLinearMap.compL ℝ V W V).contDiff.contDiffAt.comp 0 hA').clm_comp
    (((ContinuousLinearMap.compL ℝ V W W).flip.contDiff.contDiffAt.comp 0 hC).clm_comp
      contDiffAt_const)

/-- The symmetrised product of `C^k` families is `C^k`. -/
theorem contDiffAt_symmSandwich {A C : Z → V →L[ℝ] W} {k : WithTop ℕ∞} (hA : ContDiffAt ℝ k A 0)
    (hC : ContDiffAt ℝ k C 0) (M : Y →L[ℝ] W →L[ℝ] W) :
    ContDiffAt ℝ k (fun x ↦ symmSandwich (A x) (C x) M) 0 :=
  (contDiffAt_sandwich hA hC M).add (contDiffAt_const.clm_comp (contDiffAt_sandwich hA hC M))

/-! ### The derivative -/

variable {A C : Z → V →L[ℝ] W} {M : Y →L[ℝ] W →L[ℝ] W}

/-- The operator `M̃(y)` at a complex field `y`. -/
local notation "extM" => ey.extendLinear (e'.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
  (M : Y →ₗ[ℝ] W →L[ℝ] W))

private theorem norm_sesqExtend_complexDerivFamily_sandwich_le (hA : DifferentiableAt ℝ A 0)
    (hC : DifferentiableAt ℝ C 0) {μ : ℝ} (z : Vz) (y : Vy)
    (hM : ∀ u, ‖e'.toWithInner (extM y u)‖ ≤ μ * ‖e'.toWithInner u‖) (v w : V₁) :
    ‖e.sesqExtend (innerₗ V)
        (complexDerivFamily ez ey e e (fun x ↦ sandwich (A x) (C x) M) z y v) w‖ ≤
      μ * ‖e'.toWithInner (e.extendHom e' (C 0 : V →ₗ[ℝ] W) v)‖ *
          ‖e'.toWithInner (complexDerivMap ez e e' A (ez.conjₛₗ z) w)‖ +
        μ * ‖e'.toWithInner (complexDerivMap ez e e' C z v)‖ *
          ‖e'.toWithInner (e.extendHom e' (A 0 : V →ₗ[ℝ] W) w)‖ := by
  have hA' : DifferentiableAt ℝ (fun x ↦ ContinuousLinearMap.adjoint (A x)) 0 :=
    (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).differentiableAt.comp 0 hA
  have h0 : e'.extend (0 : Module.End ℝ W) = 0 := by rw [← e'.extendHom_self, map_zero]
  have hc : complexDerivFamily ez ey e' e' (fun _ : Z ↦ M) = 0 :=
    ez.ext_incl fun z ↦ ey.ext_incl fun y ↦ by simp [h0]
  have hs (T : V₁ →ₗ[ℂ] W₁) (u : W₁) : e.sesqExtend (innerₗ V) (e.adjoint e' T u) w =
      e'.sesqExtend (innerₗ W) u (T w) := by
    rw [e'.isAdjointPair_adjoint e, RealForm.adjoint_adjoint]
  have hn (T : V₁ →ₗ[ℂ] W₁) (u : W₁) :
      ‖e.sesqExtend (innerₗ V) (e.adjoint e' T (extM y u)) w‖ ≤
        μ * ‖e'.toWithInner u‖ * ‖e'.toWithInner (T w)‖ := by
    rw [hs]
    exact (e'.norm_sesqExtend_inner_le _ _).trans
      (mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _))
  rw [complexDerivFamily_comp_comp ez ey e e e' e'
    (S := fun x ↦ sandwich (A x) (C x) M) (.of_forall fun _ _ ↦ rfl) hA'
    (differentiableAt_const M) hC z y, hc, complexDerivMap_adjoint, RealForm.conjAdjoint_apply,
    RealForm.extendHom_adjoint_continuousLinearMap]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, add_zero,
    map_add]
  exact (norm_add_le _ _).trans (add_le_add (hn _ _) (hn _ _))

/-- **The derivative of the symmetrised product `Aᵀ M C`** at the complex fields `z`, `y`, for `M`
bounded by `μ` at `y` and at `ȳ`: `|⟨S̃₁[z](y) v, w⟩|` is at most `μ` times the sum of the four
products of a norm at `v` and a norm at `w`, where the derivative falls on one of the two factors,
at `z` on the side of `v` and at `z̄` on the side of `w`. -/
theorem norm_sesqExtend_complexDerivFamily_symmSandwich_le (hA : DifferentiableAt ℝ A 0)
    (hC : DifferentiableAt ℝ C 0) {μ : ℝ} (z : Vz) (y : Vy)
    (hM : ∀ u, ‖e'.toWithInner (extM y u)‖ ≤ μ * ‖e'.toWithInner u‖)
    (hM' : ∀ u, ‖e'.toWithInner (extM (ey.conjₛₗ y) u)‖ ≤ μ * ‖e'.toWithInner u‖) (v w : V₁) :
    ‖e.sesqExtend (innerₗ V)
        (complexDerivFamily ez ey e e (fun x ↦ symmSandwich (A x) (C x) M) z y v) w‖ ≤
      μ * (‖e'.toWithInner (e.extendHom e' (C 0 : V →ₗ[ℝ] W) v)‖ *
            ‖e'.toWithInner (complexDerivMap ez e e' A (ez.conjₛₗ z) w)‖ +
          ‖e'.toWithInner (complexDerivMap ez e e' C z v)‖ *
            ‖e'.toWithInner (e.extendHom e' (A 0 : V →ₗ[ℝ] W) w)‖ +
          ‖e'.toWithInner (complexDerivMap ez e e' A z v)‖ *
            ‖e'.toWithInner (e.extendHom e' (C 0 : V →ₗ[ℝ] W) w)‖ +
          ‖e'.toWithInner (e.extendHom e' (A 0 : V →ₗ[ℝ] W) v)‖ *
            ‖e'.toWithInner (complexDerivMap ez e e' C (ez.conjₛₗ z) w)‖) := by
  have hd {A C : Z → V →L[ℝ] W} (hA : DifferentiableAt ℝ A 0) (hC : DifferentiableAt ℝ C 0) :
      DifferentiableAt ℝ (fun x ↦ sandwich (A x) (C x) M) 0 := by
    have hA' : DifferentiableAt ℝ (fun x ↦ ContinuousLinearMap.adjoint (A x)) 0 :=
      (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).differentiableAt.comp 0 hA
    exact ((ContinuousLinearMap.compL ℝ V W V).differentiableAt.comp 0 hA').clm_comp
      (((ContinuousLinearMap.compL ℝ V W W).flip.differentiableAt.comp 0 hC).clm_comp
        (differentiableAt_const M))
  have hS := hd hA hC
  have h₁ := norm_sesqExtend_complexDerivFamily_sandwich_le ez ey e e' hA hC z y hM v w
  have h₂ := norm_sesqExtend_complexDerivFamily_sandwich_le ez ey e e' hA hC (ez.conjₛₗ z)
    (ey.conjₛₗ y) hM' w v
  rw [RealForm.conjₛₗ_conjₛₗ] at h₂
  have e₂ (T : V₁ →ₗ[ℂ] V₁) : ‖e.sesqExtend (innerₗ V) (e.adjoint e T v) w‖ =
      ‖e.sesqExtend (innerₗ V) (T w) v‖ := by
    rw [← e.conj_sesqExtend_inner, RCLike.norm_conj, ← e.isAdjointPair_adjoint e]
  have h : complexDerivFamily ez ey e e (fun x ↦ symmSandwich (A x) (C x) M) z y =
      complexDerivFamily ez ey e e (fun x ↦ sandwich (A x) (C x) M) z y +
        e.adjoint e (complexDerivFamily ez ey e e (fun x ↦ sandwich (A x) (C x) M)
          (ez.conjₛₗ z) (ey.conjₛₗ y)) := by
    rw [← complexDerivFamily_adjoint ez ey e e hS]
    exact LinearMap.congr_fun₂ (complexDerivFamily_add ez ey e e hS
      ((differentiableAt_const _).clm_comp hS)) z y
  rw [h, LinearMap.add_apply, map_add, LinearMap.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [e₂]
  refine (add_le_add h₁ h₂).trans_eq ?_
  ring

end CoreLean.WilsonLoop
