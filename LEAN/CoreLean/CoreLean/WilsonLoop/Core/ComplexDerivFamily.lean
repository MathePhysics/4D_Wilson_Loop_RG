module

public import CoreLean.WilsonLoop.Core.ComplexDerivLinear

/-!
# The derivatives of a family of linear maps of a second field

An operator which depends on a field `x` and linearly on a second field `y` is a family
`S(x) : Y → (V → W)`.  Its derivative at `x = 0` extends to complex values of both fields, as a
bilinear map `S̃₁[z](y)`.  If the second field is a function `j(x)` with `j(0) = 0`, the family
`(S(x) - S(0)) j(x)` has no derivative of the first order at `0`, and that of the second order is
`S̃₁[z](j̃₁[z']) + S̃₁[z'](j̃₁[z])`: the second derivatives of `S` and `j` do not enter.

## Main definitions and statements

* `complexDerivFamily`: the derivative `S̃₁[z](y)`; `complexDerivFamily_apply_incl`: at a real `y`
  it is the derivative of the family `x ↦ S(x) y`.
* `complexDerivMap_sub_apply_of_eq_zero`, `complexDeriv₂Map_sub_apply_of_eq_zero`: the derivatives
  of `(S(x) - S(0)) j(x)`; `complexVertex_sub_apply_of_eq_zero`,
  `complexVertex₂_sub_apply_of_eq_zero`: the vertices.
* `complexDerivFamily_add`, `complexDerivFamily_sub`, `complexDerivFamily_const_smul`,
  `complexDerivFamily_adjoint`: sums, multiples and transposes.
* `complexDerivFamily_comp_comp`: the Leibniz rule for `S(x) y = Γ(x) M(x)(y) F(x)`.

## References

* Supplement `S-eq:vertex-symbols`; `S-prop:top-level` (c), "First order in `J` and in `U`".
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {Z Vz Y Vy V W V₁ W₁ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [AddCommGroup Vz] [Module ℂ Vz] (ez : RealForm Z Vz)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup Vy] [Module ℂ Vy] (ey : RealForm Y Vy)
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]

section Family

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The derivative at `0` of a family of linear maps of a second field, at the complex fields**:
`S̃₁[z](y)`, complex bilinear in `(z, y)`, with `S̃₁[z](y) = (DS(0)[z] y)~` on the real fields. -/
def complexDerivFamily (S : Z → Y →L[ℝ] V →L[ℝ] W) : Vz →ₗ[ℂ] Vy →ₗ[ℂ] V₁ →ₗ[ℂ] W₁ :=
  ez.extendLinear₂ ey
    ((fderiv ℝ S 0).toLinearMap₁₂.compr₂ (e.extendHom e' ∘ₗ ContinuousLinearMap.coeLM ℝ))

@[simp]
theorem complexDerivFamily_incl_incl (S : Z → Y →L[ℝ] V →L[ℝ] W) (z : Z) (y : Y) :
    complexDerivFamily ez ey e e' S (ez.incl z) (ey.incl y) =
      e.extendHom e' (fderiv ℝ S 0 z y : V →ₗ[ℝ] W) := by
  simp [complexDerivFamily]

/-- At a real `y` the derivative is that of the family `x ↦ S(x) y`. -/
theorem complexDerivFamily_apply_incl {S : Z → Y →L[ℝ] V →L[ℝ] W} (hS : DifferentiableAt ℝ S 0)
    (z : Vz) (y : Y) :
    complexDerivFamily ez ey e e' S z (ey.incl y) =
      complexDerivMap ez e e' (fun x ↦ S x y) z := by
  have h : (complexDerivFamily ez ey e e' S).flip (ey.incl y) =
      complexDerivMap ez e e' (fun x ↦ S x y) := ez.ext_incl fun x ↦ by
    rw [LinearMap.flip_apply, complexDerivFamily_incl_incl, complexDerivMap_incl,
      fderiv_clm_apply hS (differentiableAt_const y)]
    simp
  exact LinearMap.congr_fun h z

/-! ### Sums and multiples -/

section Linear

variable {S T : Z → Y →L[ℝ] V →L[ℝ] W}

/-- **The derivative of a sum of families** is the sum of the derivatives. -/
theorem complexDerivFamily_add (hS : DifferentiableAt ℝ S 0) (hT : DifferentiableAt ℝ T 0) :
    complexDerivFamily ez ey e e' (fun x ↦ S x + T x) =
      complexDerivFamily ez ey e e' S + complexDerivFamily ez ey e e' T :=
  ez.ext_incl fun z ↦ ey.ext_incl fun y ↦ by
    simp [fderiv_fun_add hS hT]

/-- **The derivative of a difference of families** is the difference of the derivatives. -/
theorem complexDerivFamily_sub (hS : DifferentiableAt ℝ S 0) (hT : DifferentiableAt ℝ T 0) :
    complexDerivFamily ez ey e e' (fun x ↦ S x - T x) =
      complexDerivFamily ez ey e e' S - complexDerivFamily ez ey e e' T :=
  ez.ext_incl fun z ↦ ey.ext_incl fun y ↦ by
    simp [fderiv_fun_sub hS hT]

/-- **The derivative of a real multiple of a family** is the complex multiple of the derivative. -/
theorem complexDerivFamily_const_smul (r : ℝ) :
    complexDerivFamily ez ey e e' (fun x ↦ r • S x) =
      (r : ℂ) • complexDerivFamily ez ey e e' S := by
  have h : fderiv ℝ (fun x ↦ r • S x) = r • fderiv ℝ S := fderiv_const_smul_field r
  exact ez.ext_incl fun z ↦ ey.ext_incl fun y ↦ by
    simp [h]

end Linear

/-! ### The product with a second field which vanishes at `0` -/

section Vanishing

variable {S : Z → Y →L[ℝ] V →L[ℝ] W} {j : Z → Y} (hj₀ : j 0 = 0)
include hj₀

private theorem fderiv_sub_apply_of_eq_zero (hS : DifferentiableAt ℝ S 0)
    (hj : DifferentiableAt ℝ j 0) : fderiv ℝ (fun x ↦ (S x - S 0) (j x)) 0 = 0 := by
  rw [fderiv_clm_apply (hS.sub_const _) hj, hj₀]
  simp

/-- **The family `(S(x) - S(0)) j(x)` has no first derivative** at `0` if `j(0) = 0`. -/
theorem complexDerivMap_sub_apply_of_eq_zero (hS : DifferentiableAt ℝ S 0)
    (hj : DifferentiableAt ℝ j 0) :
    complexDerivMap ez e e' (fun x ↦ (S x - S 0) (j x)) = 0 :=
  ez.ext_incl fun z ↦ by
    rw [complexDerivMap_incl, fderiv_sub_apply_of_eq_zero hj₀ hS hj]
    exact map_zero _

/-- **The second derivative of the family `(S(x) - S(0)) j(x)` at the complex fields**, for
`j(0) = 0`: `S̃₁[z](j̃₁[z']) + S̃₁[z'](j̃₁[z])`. -/
theorem complexDeriv₂Map_sub_apply_of_eq_zero (hS : ContDiffAt ℝ 2 S 0) (hj : ContDiffAt ℝ 2 j 0)
    (z z' : Vz) :
    complexDeriv₂Map ez e e' (fun x ↦ (S x - S 0) (j x)) z z' =
      complexDerivFamily ez ey e e' S z
          (ez.extendLinear (ey.incl ∘ₗ (fderiv ℝ j 0 : Z →ₗ[ℝ] Y)) z') +
        complexDerivFamily ez ey e e' S z'
          (ez.extendLinear (ey.incl ∘ₗ (fderiv ℝ j 0 : Z →ₗ[ℝ] Y)) z) := by
  set J := ez.extendLinear (ey.incl ∘ₗ (fderiv ℝ j 0 : Z →ₗ[ℝ] Y)) with hJ
  have hJi (x : Z) : J (ez.incl x) = ey.incl (fderiv ℝ j 0 x) := by simp [hJ]
  have h : complexDeriv₂Map ez e e' (fun x ↦ (S x - S 0) (j x)) =
      (complexDerivFamily ez ey e e' S).compl₂ J +
        ((complexDerivFamily ez ey e e' S).compl₂ J).flip :=
    ez.ext_incl fun x ↦ ez.ext_incl fun y ↦ by
      rw [complexDeriv₂Map_incl_incl, fderiv_fderiv_clm_apply_apply (hS.sub contDiffAt_const) hj,
        hj₀, fderiv_sub_const]
      simp [hJi]
  exact LinearMap.congr_fun (LinearMap.congr_fun h z) z'

end Vanishing

section Fields

variable {β E V₀ : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup V₀] [Module ℂ V₀] (eE : RealForm E V₀)
  {S : (β → E) → Y →L[ℝ] V →L[ℝ] W} {j : (β → E) → Y} (hj₀ : j 0 = 0)
include hj₀

/-- **The first vertices of the family `(S(B) - S(0)) j(B)` vanish** if `j(0) = 0`. -/
theorem complexVertex_sub_apply_of_eq_zero (hS : DifferentiableAt ℝ S 0)
    (hj : DifferentiableAt ℝ j 0) (X : E) (w : β → ℂ) :
    complexVertex e e' (fun B ↦ (S B - S 0) (j B)) X w = 0 := by
  rw [complexVertex, fderiv_sub_apply_of_eq_zero hj₀ hS hj, LinearMap.extendSingle_apply]
  simp

/-- **The second vertices of the family `(S(B) - S(0)) j(B)`** for `j(0) = 0`:
`S̃₁[w ⊗ X](j̃₁[w' ⊗ X]) + S̃₁[w' ⊗ X](j̃₁[w ⊗ X])`. -/
theorem complexVertex₂_sub_apply_of_eq_zero (hS : ContDiffAt ℝ 2 S 0) (hj : ContDiffAt ℝ 2 j 0)
    (X : E) (w w' : β → ℂ) :
    complexVertex₂ e e' (fun B ↦ (S B - S 0) (j B)) X w w' =
      complexDerivFamily (RealForm.pi fun _ : β ↦ eE) ey e e' S (fun b ↦ w b • eE.incl X)
          (complexFieldDeriv ey j X w') +
        complexDerivFamily (RealForm.pi fun _ : β ↦ eE) ey e e' S (fun b ↦ w' b • eE.incl X)
          (complexFieldDeriv ey j X w) := by
  rw [complexVertex₂_eq_complexDeriv₂Map e e' eE,
    complexDeriv₂Map_sub_apply_of_eq_zero _ ey e e' hj₀ hS hj, RealForm.extendLinear_pi_smul_incl,
    RealForm.extendLinear_pi_smul_incl]
  rfl

end Fields

/-! ### The Leibniz rule for a composite -/

section Comp

variable {V' W' V₁' W₁' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [AddCommGroup V₁'] [Module ℂ V₁']
  [AddCommGroup W₁'] [Module ℂ W₁'] (f : RealForm V' V₁') (f' : RealForm W' W₁')
  {S : Z → Y →L[ℝ] V →L[ℝ] W} {Γ : Z → W' →L[ℝ] W} {M : Z → Y →L[ℝ] V' →L[ℝ] W'}
  {F : Z → V →L[ℝ] V'}

/-- **The Leibniz rule for `S(x) y = Γ(x) M(x)(y) F(x)`** at the complex fields:
`S̃₁[z](y) = Γ̃₁[z] M̃(0)(y) F̃(0) + Γ̃(0) M̃₁[z](y) F̃(0) + Γ̃(0) M̃(0)(y) F̃₁[z]`. -/
theorem complexDerivFamily_comp_comp
    (hS : ∀ᶠ x in 𝓝 0, ∀ y, S x y = (Γ x).comp ((M x y).comp (F x)))
    (hΓ : DifferentiableAt ℝ Γ 0) (hM : DifferentiableAt ℝ M 0) (hF : DifferentiableAt ℝ F 0)
    (z : Vz) (y : Vy) :
    complexDerivFamily ez ey e e' S z y =
      complexDerivMap ez f' e' Γ z ∘ₗ
          ey.extendLinear (f.extendHom f' ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
            (M 0 : Y →ₗ[ℝ] V' →L[ℝ] W')) y ∘ₗ e.extendHom f (F 0 : V →ₗ[ℝ] V') +
        f'.extendHom e' (Γ 0 : W' →ₗ[ℝ] W) ∘ₗ complexDerivFamily ez ey f f' M z y ∘ₗ
          e.extendHom f (F 0 : V →ₗ[ℝ] V') +
        f'.extendHom e' (Γ 0 : W' →ₗ[ℝ] W) ∘ₗ
          ey.extendLinear (f.extendHom f' ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
            (M 0 : Y →ₗ[ℝ] V' →L[ℝ] W')) y ∘ₗ complexDerivMap ez e f F z := by
  have hSd : DifferentiableAt ℝ S 0 := by
    have h : DifferentiableAt ℝ (fun x ↦ (ContinuousLinearMap.compL ℝ V W' W (Γ x)).comp
        (((ContinuousLinearMap.compL ℝ V V' W').flip (F x)).comp (M x))) 0 :=
      ((ContinuousLinearMap.compL ℝ V W' W).differentiableAt.comp 0 hΓ).clm_comp
        (((ContinuousLinearMap.compL ℝ V V' W').flip.differentiableAt.comp 0 hF).clm_comp hM)
    refine h.congr_of_eventuallyEq (hS.mono fun x hx ↦ ContinuousLinearMap.ext fun y ↦ ?_)
    rw [hx]
    rfl
  set M₀ := ey.extendLinear (f.extendHom f' ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ
    (M 0 : Y →ₗ[ℝ] V' →L[ℝ] W')) with hM₀
  have h : complexDerivFamily ez ey e e' S z =
      LinearMap.llcomp ℂ V₁ W₁' W₁ (complexDerivMap ez f' e' Γ z) ∘ₗ
          LinearMap.lcomp ℂ W₁' (e.extendHom f (F 0 : V →ₗ[ℝ] V')) ∘ₗ M₀ +
        LinearMap.llcomp ℂ V₁ W₁' W₁ (f'.extendHom e' (Γ 0 : W' →ₗ[ℝ] W)) ∘ₗ
          LinearMap.lcomp ℂ W₁' (e.extendHom f (F 0 : V →ₗ[ℝ] V')) ∘ₗ
            complexDerivFamily ez ey f f' M z +
        LinearMap.llcomp ℂ V₁ W₁' W₁ (f'.extendHom e' (Γ 0 : W' →ₗ[ℝ] W)) ∘ₗ
          LinearMap.lcomp ℂ W₁' (complexDerivMap ez e f F z) ∘ₗ M₀ :=
    ey.ext_incl fun y ↦ by
      have hMy : DifferentiableAt ℝ (fun x ↦ M x y) 0 := hM.clm_apply (differentiableAt_const y)
      have hd : complexDerivMap ez e e' (fun x ↦ S x y) =
          complexDerivMap ez e e' (fun x ↦ (Γ x).comp ((M x y).comp (F x))) := by
        rw [complexDerivMap, complexDerivMap,
          Filter.EventuallyEq.fderiv_eq (hS.mono fun x hx ↦ hx y)]
      have hM₀y : M₀ (ey.incl y) = f.extendHom f' (M 0 y : V' →ₗ[ℝ] W') := by
        rw [hM₀, RealForm.extendLinear_incl]
        rfl
      rw [complexDerivFamily_apply_incl ez ey e e' hSd, hd,
        complexDerivMap_comp ez e f' e' hΓ (hMy.clm_comp hF),
        complexDerivMap_comp ez e f f' hMy hF]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hM₀y,
        complexDerivFamily_apply_incl ez ey f f' hM, LinearMap.llcomp_apply',
        LinearMap.lcomp_apply', LinearMap.comp_add, ContinuousLinearMap.toLinearMap_comp,
        e.extendHom_comp (e' := f) f', add_assoc]
  rw [h]
  rfl

end Comp

end Family

/-! ### The transposes -/

section Adjoint

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (e : RealForm V V₁) (e' : RealForm W W₁)

/-- **The derivative of the transposes of a family** `x ↦ (y ↦ (S(x) y)ᵀ)` at the complex fields is
the adjoint of the derivative at the conjugate fields: `(Sᵀ)~₁[z](y) = (S̃₁[z̄](ȳ))^*`. -/
theorem complexDerivFamily_adjoint {S : Z → Y →L[ℝ] V →L[ℝ] W} (hS : DifferentiableAt ℝ S 0)
    (z : Vz) (y : Vy) :
    complexDerivFamily ez ey e' e (fun x ↦
        (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).toContinuousLinearMap.comp
          (S x)) z y =
      e.adjoint e' (complexDerivFamily ez ey e e' S (ez.conjₛₗ z) (ey.conjₛₗ y)) := by
  have hS' : DifferentiableAt ℝ (fun x ↦
      (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).toContinuousLinearMap.comp
        (S x)) 0 := (differentiableAt_const _).clm_comp hS
  have h : complexDerivFamily ez ey e' e (fun x ↦
      (ContinuousLinearMap.realAdjoint (𝕜 := ℝ) (V := V) (W := W)).toContinuousLinearMap.comp
        (S x)) z = ey.conjAdjoint e e' (complexDerivFamily ez ey e e' S (ez.conjₛₗ z)) :=
    ey.ext_incl fun y ↦ by
      rw [complexDerivFamily_apply_incl ez ey e' e hS', RealForm.conjAdjoint_apply,
        RealForm.conjₛₗ_incl, complexDerivFamily_apply_incl ez ey e e' hS,
        ← RealForm.conjAdjoint_apply, ← complexDerivMap_adjoint]
      rfl
  rw [h, RealForm.conjAdjoint_apply]

end Adjoint

end CoreLean.WilsonLoop
