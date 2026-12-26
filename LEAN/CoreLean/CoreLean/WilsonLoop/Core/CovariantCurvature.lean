module

public import CoreLean.WilsonLoop.Core.BondBracketVertices
public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices
public import CoreLean.WilsonLoop.Core.HessianPlaquetteVertex
public import CoreLean.WilsonLoop.Core.OneLoopReindex
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol

/-!
# The Hessian of the Wilson action as a square and a defect

The covariant curvature `(D_U A)_{μν}(x)` of the `𝔤`-valued `1`-forms of a torus is an operator
`C_U` (`covariantCurvature`), composed of the covariant derivatives of the components of the form.
The Hessian of the Wilson action is `𝐇(U) = ½ C_Uᵀ C_U + N(U)` (Core `eq:hessian-form`), where the
defect `N(U)` (`curvatureDefect`) reads the holonomies `U_p` of the plaquettes through
`Re U_p - 1` and `Im U_p`.  It vanishes at `U = 1`, and to the first order in the field `b` at
`U = e^{ib}` it depends on the curvature `∂b` only, not on `b` itself
(`hasFDerivAt_curvatureDefect`): this is what makes it bounded in the units of a level
(Supplement `S-prop:current-terms`(d)).

## Main definitions

* `covariantCurvature U`, `curvatureDefect U`, `curvatureBracket Z`.

## Main statements

* `val_covariantCurvature_apply`: the value on a plaquette is `plaqD1`; `covariantCurvature_one`.
* `covariantCurvature_eq_sum`: the curvature through the covariant derivative.
* `inner_curvatureDefect`: the form of the defect, a sum over the plaquettes.
* `hasFDerivAt_curvatureDefect`: `N(e^{ib})` to the first order.

## References

* Core `def:hessian`, `eq:hessian-form`, `def:differences`(ii).
* Supplement `S-prop:current-terms`(d).
-/

@[expose] public section

open ContinuousLinearMap Filter
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-! ### The covariant curvature -/

variable (n) in
/-- The component `ν` of a `𝔤`-valued `1`-form. -/
def formComponent (ν : Fin 4) :
    LieSpace.L2 hG (Fin 4 × Site n) →L[ℝ] LieSpace.L2 hG (Site n) :=
  PiLp.funLeftL ℝ (LieSpace hG) fun x ↦ (ν, x)

/-- **The covariant curvature of the `𝔤`-valued `1`-forms** (Core `def:differences`(ii) at the
spacing `1`): `(D_U A)_{μν}(x) = (D_U A_ν)_μ(x) - (D_U A_μ)_ν(x)`. -/
def covariantCurvature (U : Config N n) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG ((Fin 4 × Fin 4) × Site n) :=
  (WithLp.linearEquiv 2 ℝ ((Fin 4 × Fin 4) × Site n → LieSpace hG)).symm.toLinearMap ∘ₗ
    LinearMap.pi fun p ↦
      PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 × Site n ↦ LieSpace hG) (p.1.1, p.2) ∘ₗ
          covariantDerivative hG 1 U ∘ₗ (formComponent hG n p.1.2).toLinearMap -
        PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 4 × Site n ↦ LieSpace hG) (p.1.2, p.2) ∘ₗ
          covariantDerivative hG 1 U ∘ₗ (formComponent hG n p.1.1).toLinearMap

omit [NeZero n] in
theorem ofLp_covariantCurvature_apply (U : Config N n) (f : LieSpace.L2 hG (Fin 4 × Site n))
    (μ ν : Fin 4) (x : Site n) : (covariantCurvature hG U f).ofLp ((μ, ν), x) =
      (covariantDerivative hG 1 U (formComponent hG n ν f)).ofLp (μ, x) -
        (covariantDerivative hG 1 U (formComponent hG n μ f)).ofLp (ν, x) :=
  rfl

/-- **The covariant curvature on a plaquette** (`plaqD1`). -/
theorem val_covariantCurvature_apply {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) (μ ν : Fin 4) (x : Site n) :
    LieSpace.val ((covariantCurvature hG U f).ofLp ((μ, ν), x)) =
      plaqD1 (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x) := by
  rw [ofLp_covariantCurvature_apply, ← Complex.ofReal_one, ofLp_covariantDerivative_apply hG hU,
    ofLp_covariantDerivative_apply hG hU]
  simp [plaqD1, formComponent, LieSpace.val_adIsometry]

/-- **At `U = 1` the covariant curvature is the curvature.** -/
theorem covariantCurvature_one : covariantCurvature hG (1 : Config N n) = curvatureL2 hG := by
  refine LinearMap.ext fun f ↦ PiLp.ext fun ⟨⟨μ, ν⟩, x⟩ ↦ LieSpace.ext ?_
  have h1 : LatticeKappa.IsGField G (1 : Config N n) := fun _ _ ↦ G.carrier.one_mem
  rw [val_covariantCurvature_apply hG h1, ofLp_curvatureL2_apply,
    show plaqRestrict (1 : Config N n) μ ν x = 1 from rfl, plaqD1_one, bondCurvature_apply]
  simp only [plaqRestrict_zero, plaqRestrict_one, plaqRestrict_two, plaqRestrict_three,
    LieSpace.valForm1L2_apply, map_sub]
  change _ + LieSpace.val (f.ofLp (ν, x + Pi.single μ 1)) -
    LieSpace.val (f.ofLp (μ, x + Pi.single ν 1)) - _ = _
  abel

omit [NeZero n] in
theorem covariantCurvature_swap (U : Config N n) (f : LieSpace.L2 hG (Fin 4 × Site n))
    (μ ν : Fin 4) (x : Site n) : (covariantCurvature hG U f).ofLp ((ν, μ), x) =
      -(covariantCurvature hG U f).ofLp ((μ, ν), x) :=
  (neg_sub _ _).symm

/-- Half the sum of a symmetric function which vanishes on the diagonal. -/
private theorem half_sum_sum_eq_sum_lt (g : Fin 4 → Fin 4 → ℝ) (hg : ∀ μ ν, g ν μ = g μ ν)
    (h0 : ∀ μ, g μ μ = 0) : 1 / 2 * ∑ μ, ∑ ν, g μ ν = ∑ μ, ∑ ν, if μ < ν then g μ ν else 0 := by
  simp only [Fin.sum_univ_four, h0, hg 0 1, hg 0 2, hg 0 3, hg 1 2, hg 1 3, hg 2 3]
  simp
  ring

/-- **The form of the square of the curvature is a sum over the plaquettes.** -/
theorem half_inner_covariantCurvature {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (f w : LieSpace.L2 hG (Fin 4 × Site n)) :
    1 / 2 * ⟪covariantCurvature hG U w, covariantCurvature hG U f⟫ = ∑ x, ∑ μ, ∑ ν, if μ < ν then
      (ntr (plaqD1 (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n w) μ ν x) *
        plaqD1 (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x))).re
          else 0 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, half_sum_sum_eq_sum_lt]
  · refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [LieSpace.inner_eq_re_ntr, val_covariantCurvature_apply hG hU,
      val_covariantCurvature_apply hG hU]
  · intro μ ν
    rw [covariantCurvature_swap hG U w μ ν, covariantCurvature_swap hG U f μ ν, inner_neg_neg]
  · intro μ
    rw [ofLp_covariantCurvature_apply, sub_self, inner_zero_left]

/-! ### The defect of the Hessian -/

variable [NeZero N]

/-- **The defect `N(U) = 𝐇(U) - ½ C_Uᵀ C_U` of the Hessian** (Core `eq:hessian-form`). -/
def curvatureDefect (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  levelHessian hG U -
    (1 / 2 : ℝ) • ((covariantCurvature hG U).adjoint ∘ₗ covariantCurvature hG U)

theorem curvatureDefect_one : curvatureDefect hG (1 : Config N n) = 0 := by
  rw [curvatureDefect, covariantCurvature_one, levelHessian_one_eq_smul_adjoint_comp_curvatureL2,
    sub_self]

/-- **The form of the Hessian is a sum over the plaquettes** (Core `eq:hessian-form`). -/
theorem inner_levelHessian (U : Config N n) (f w : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪w, levelHessian hG U f⟫ = ∑ x, ∑ μ, ∑ ν, if μ < ν then
      (plaqHessForm (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x)
        (plaqRestrict (LieSpace.valForm1L2 hG n w) μ ν x)).re else 0 := by
  have hB : LieSpace.valForm1L2 hG n w ∈ lieForms hG := fun μ x ↦
    G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem w μ x)
  have h := pair2_add_hessBil_eq_sum_plaqHessForm 1 U (LieSpace.valForm1L2 hG n f)
    (LieSpace.valForm1L2 hG n w)
  rw [one_pow, one_mul] at h
  rw [levelHessian, LieSpace.compressForm1L2, LinearMap.comp_apply, LinearMap.comp_apply,
    LieSpace.inner_projForm1L2]
  refine (congrArg Complex.re ((pair1_hessOp_eq 1 hG one_ne_zero U _ hB).trans h)).trans ?_
  simp only [Complex.re_sum, apply_ite Complex.re, Complex.zero_re]

/-- **The form of the defect** (Core `eq:hessian-form`). -/
theorem inner_curvatureDefect {U : Config N n} (hU : LatticeKappa.IsGField G U)
    (f w : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪w, curvatureDefect hG U f⟫ = ∑ x, ∑ μ, ∑ ν, if μ < ν then
      (plaqHessForm (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x)
        (plaqRestrict (LieSpace.valForm1L2 hG n w) μ ν x) -
      ntr (plaqD1 (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n w) μ ν x) *
        plaqD1 (plaqRestrict U μ ν x) (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x))).re
          else 0 := by
  rw [curvatureDefect, LinearMap.sub_apply, inner_sub_right, inner_levelHessian,
    LinearMap.smul_apply, inner_smul_right, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    half_inner_covariantCurvature hG hU]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [Complex.sub_re]
  · exact sub_zero 0

/-! ### The defect to the first order -/

omit [NeZero N] in
/-- **The covariant curvature through the covariant derivative** of the components of the form. -/
theorem covariantCurvature_eq_sum (U : Config N n) :
    LinearMap.toContinuousLinearMap (covariantCurvature hG U) = ∑ ν,
      (adjoint (PiLp.funLeftL ℝ (LieSpace hG) fun b : Fin 4 × Site n ↦ ((b.1, ν), b.2)) -
        adjoint (PiLp.funLeftL ℝ (LieSpace hG) fun b : Fin 4 × Site n ↦ ((ν, b.1), b.2))) ∘L
          LinearMap.toContinuousLinearMap (covariantDerivative hG 1 U) ∘L formComponent hG n ν := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℝ fun w ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply, inner_sum]
  simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, inner_sub_right, adjoint_inner_right,
    PiLp.inner_apply, Fintype.sum_prod_type, PiLp.funLeftL_apply,
    LinearMap.coe_toContinuousLinearMap', ofLp_covariantCurvature_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

omit [NeZero N] in
/-- `b ↦ C_{e^{ib}}` is of class `C¹` at `0`. -/
theorem contDiffAt_bareMapFamily_covariantCurvature :
    ContDiffAt ℝ 1 (bareMapFamily hG (covariantCurvature hG (n := n))) 0 := by
  have hD : ContDiffAt ℝ 1 (bareCovariantDerivativeFamily hG (K := n)) 0 :=
    (isBondLocalStencil_bareCovariantDerivativeFamily hG n).contDiffAt fun r d' d ↦
      contDiffAt_covariantDerivativeCoeff hG r d' d
  refine (ContDiffAt.sum (s := Finset.univ) fun ν _ ↦ contDiffAt_const.clm_comp
    (hD.clm_comp contDiffAt_const)).congr_of_eventuallyEq
      (.of_forall fun b ↦ covariantCurvature_eq_sum hG (expField hG 1 b).toConfig)

/-- The signs `ε_k ε_l σ(l, k)` of the bonds `k`, `l` of a plaquette in the commutator form. -/
def plaqBracketCoeff (k l : Fin 4) : ℝ :=
  plaqOrientation k * plaqOrientation l * plaqPairSign l k

omit [NeZero N] in
/-- The commutator form of the exponents at `u = 1`. -/
theorem commPBil_plaqExp_one (α α' : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    CoreLean.commPBil (plaqExp 1 α) (plaqExp 1 α') =
      ∑ k, ∑ l, ((plaqBracketCoeff k l / 2 : ℝ) : ℂ) • brk (α l) (α' k) := by
  simp [CoreLean.commPBil, plaqPairs, plaqPairSign, plaqBracketCoeff, plaqOrientation, brk,
    plaqExp_one, Fin.sum_univ_four]
  module

/-- The bond `k` of the plaquettes in the plane `(μ, ν)`, of a `1`-form. -/
def plaqComponent (n : ℕ) [NeZero n] (μ ν k : Fin 4) :
    LieSpace.L2 hG (Fin 4 × Site n) →L[ℝ] LieSpace.L2 hG (Site n) :=
  PiLp.funLeftL ℝ (LieSpace hG) fun x ↦ (plaqDir μ ν k, x + plaqSite n μ ν k)

/-- **The bracket of the `1`-forms with a field `Z` on the plaquettes**: the operator with the form
`½ Σ_p Σ_{k, l} ε_k ε_l σ(l, k) ⟪w_k, ⁅Z_p, f_l⁆⟫` over the bonds `k`, `l` of the plaquettes `p`. -/
def curvatureBracket (Z : (Fin 4 × Fin 4) × Site n → LieSpace hG) :
    LieSpace.L2 hG (Fin 4 × Site n) →L[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  ∑ i : (Fin 4 × Fin 4) × Fin 4 × Fin 4,
    (if i.1.1 < i.1.2 then plaqBracketCoeff i.2.1 i.2.2 else 0) •
    (adjoint (plaqComponent hG n i.1.1 i.1.2 i.2.1) ∘L
      PiLp.pointwiseL (fun _ ↦ LieSpace.halfAdL hG) (fun x ↦ Z (i.1, x)) ∘L
        plaqComponent hG n i.1.1 i.1.2 i.2.2)

omit [NeZero N] in
/-- **The form of the bracket** with a field on the plaquettes. -/
theorem inner_curvatureBracket (Z : (Fin 4 × Fin 4) × Site n → LieSpace hG)
    (f w : LieSpace.L2 hG (Fin 4 × Site n)) : ⟪w, curvatureBracket hG Z f⟫ =
      ∑ x, ∑ μ, ∑ ν, if μ < ν then ∑ k, ∑ l, plaqBracketCoeff k l *
        ⟪w.ofLp (plaqDir μ ν k, x + plaqSite n μ ν k),
          (2 : ℝ)⁻¹ • ⁅Z ((μ, ν), x), f.ofLp (plaqDir μ ν l, x + plaqSite n μ ν l)⁆⟫ else 0 := by
  have h (i : (Fin 4 × Fin 4) × Fin 4 × Fin 4) :
      ⟪w, (adjoint (plaqComponent hG n i.1.1 i.1.2 i.2.1) ∘L
        PiLp.pointwiseL (fun _ ↦ LieSpace.halfAdL hG) (fun x ↦ Z (i.1, x)) ∘L
          plaqComponent hG n i.1.1 i.1.2 i.2.2) f⟫ = ∑ x,
        ⟪w.ofLp (plaqDir i.1.1 i.1.2 i.2.1, x + plaqSite n i.1.1 i.1.2 i.2.1), (2 : ℝ)⁻¹ •
          ⁅Z (i.1, x), f.ofLp (plaqDir i.1.1 i.1.2 i.2.2, x + plaqSite n i.1.1 i.1.2 i.2.2)⁆⟫ := by
    rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, PiLp.inner_apply]
    rfl
  rw [curvatureBracket, FunLike.coe_sum, Finset.sum_apply, inner_sum]
  simp only [_root_.smul_apply, inner_smul_right, h, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_prod_type]
  split_ifs
  · rfl
  · simp

omit [NeZero N] in
variable {hG} in
/-- **The form of the defect of a plaquette to the first order**: along a curve through `u = 1` with
the tangent `A`, the terms with the derivatives of the curvatures cancel. -/
theorem hasDerivAt_plaqHessForm_sub {u : ℝ → Fin 4 → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : Fin 4 → Matrix (Fin N) (Fin N) ℂ} (hu1 : u 0 = 1)
    (hu : ∀ j, HasDerivAt (fun t ↦ (u t j : Matrix (Fin N) (Fin N) ℂ)) (A j) 0)
    (α α' : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t ↦ plaqHessForm (u t) α α' - ntr (plaqD1 (u t) α' * plaqD1 (u t) α))
      (∑ k, ∑ l, ((plaqBracketCoeff k l / 2 : ℝ) : ℂ) * ntr (α' k * brk (plaqD1 1 A) (α l))) 0 := by
  have hD := hasDerivAt_plaqD1_of_eq_one hu1 hu
  refine ((hasDerivAt_plaqHessForm_of_eq_one hu1 hu α α').sub
    (HasDerivAt.ntr ((hD α').fun_mul (hD α)))).congr_deriv ?_
  have h (a v w : Matrix (Fin N) (Fin N) ℂ) : ntr (brk v w * a) = ntr (w * brk a v) := by
    simp only [brk, sub_mul, mul_sub, ntr_sub, ← mul_assoc]
    rw [ntr_mul_comm (v * w) a, ntr_mul_comm (w * v) a, mul_assoc w, ntr_mul_comm w (a * v),
      mul_assoc]
  rw [plaqHessFormDeriv, hu1, commPBil_plaqExp_one, add_comm (plaqD1 1 α' * _), add_sub_cancel_left,
    ← ntrL_apply]
  simp only [Finset.sum_mul, map_sum, Matrix.smul_mul, map_smul, ntrL_apply, h, smul_eq_mul]

/-- `b ↦ N(e^{ib})` is of class `C¹` at `0`. -/
theorem contDiffAt_bareFamily_curvatureDefect :
    ContDiffAt ℝ 1 (bareFamily hG (curvatureDefect hG (n := n))) 0 := by
  have hC := contDiffAt_bareMapFamily_covariantCurvature hG (n := n)
  have h := (contDiffAt_bareLevelHessianFamily hG (k := 1) n).sub
    ((((adjoint (𝕜 := ℝ) (E := LieSpace.L2 hG (Fin 4 × Site n)) (F := LieSpace.L2 hG
      ((Fin 4 × Fin 4) × Site n))).toContinuousLinearEquiv.contDiff.contDiffAt.comp
        _ hC).clm_comp hC).const_smul (1 / 2 : ℝ))
  exact h.congr_of_eventuallyEq (.of_forall fun b ↦ rfl)

/-- **The defect of the Hessian to the first order** (Core `eq:hessian-form`; Supplement
`S-prop:current-terms`(d)): the derivative of `b ↦ N(e^{ib})` at `0` is the bracket with the
curvature `∂b`. -/
theorem fderiv_bareFamily_curvatureDefect (b : Fin 4 × Site n → LieSpace hG) :
    fderiv ℝ (bareFamily hG (curvatureDefect hG)) 0 b =
      curvatureBracket hG fun p ↦ bondCurvature b p.1.1 p.1.2 p.2 := by
  refine ContinuousLinearMap.ext fun f ↦ ext_inner_left ℝ fun w ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ t • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
  have h₁ : HasDerivAt (fun t : ℝ ↦ ⟪w, bareFamily hG (curvatureDefect hG) (t • b) f⟫)
      ⟪w, fderiv ℝ (bareFamily hG (curvatureDefect hG)) 0 b f⟫ 0 := by
    have hF := ((contDiffAt_bareFamily_curvatureDefect hG (n := n)).differentiableAt
      one_ne_zero).hasFDerivAt
    simpa using (hasDerivAt_const (0 : ℝ) w).inner ℝ
      ((hF.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) f))
  refine h₁.unique ?_
  have hU (t : ℝ) : LatticeKappa.IsGField G (expField hG 1 (t • b)).toConfig :=
    GField.isGField_toConfig _
  change HasDerivAt (fun t : ℝ ↦ ⟪w, curvatureDefect hG (expField hG 1 (t • b)).toConfig f⟫) _ 0
  simp only [inner_curvatureDefect hG (hU _), inner_curvatureBracket]
  refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦ ?_
  split_ifs
  · have h := hasDerivAt_plaqHessForm_sub
      (u := fun t ↦ plaqRestrict (expField hG 1 (t • b)).toConfig μ ν x)
      (A := fun j ↦ Complex.I • LieSpace.val (b (plaqDir μ ν j, x + plaqSite n μ ν j)))
      (funext fun j ↦ by simp [plaqRestrict]) (fun j ↦ by
        simpa [plaqRestrict] using LieSpace.hasDerivAt_coe_expChart_smul
          (b (plaqDir μ ν j, x + plaqSite n μ ν j)))
      (plaqRestrict (LieSpace.valForm1L2 hG n f) μ ν x)
      (plaqRestrict (LieSpace.valForm1L2 hG n w) μ ν x)
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv ?_
    have hZ : plaqD1 1 (fun j ↦ Complex.I • LieSpace.val
        (b (plaqDir μ ν j, x + plaqSite n μ ν j))) =
          Complex.I • LieSpace.val (bondCurvature b μ ν x) := by
      rw [plaqD1_one, bondCurvature_apply]
      simp only [plaqDir_zero, plaqDir_one, plaqDir_two, plaqDir_three, plaqSite_zero, plaqSite_one,
        plaqSite_two, plaqSite_three, add_zero, map_sub, smul_sub]
      change _ + Complex.I • LieSpace.val (b (ν, x + Pi.single μ 1)) -
        Complex.I • LieSpace.val (b (μ, x + Pi.single ν 1)) - _ = _
      abel
    simp only [hZ, map_sum, Complex.reCLM_apply, Complex.re_ofReal_mul, inner_smul_right,
      LieSpace.inner_eq_re_ntr, LieSpace.val_lie, brk_smul_left]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [brk, plaqRestrict, LieSpace.valForm1L2_apply]
    ring
  · exact hasDerivAt_const _ _

end CoreLean.WilsonLoop
