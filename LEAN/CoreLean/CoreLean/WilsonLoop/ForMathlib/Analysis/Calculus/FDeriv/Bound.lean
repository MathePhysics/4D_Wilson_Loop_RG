module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.ConstrainedPseudoInverse

/-!
# Families with a bounded derivative at a point

`HasFDerivBound f K x` says that `f` is differentiable at `x`, over `ℝ`, with a derivative of norm
at most `K`. For families of operators depending on a parameter the rules of this file bound the
derivatives of composites, adjoints, pseudo-inverses and of the operators of a constrained
minimisation by those of the factors: a bound which is uniform in the dimensions passes to the
operators built from the factors, without a new computation for each.

## Main definitions

* `HasFDerivBound f K x`.

## Main statements

* `HasFDerivBound.add`, `.sub`, `.neg`, `.const_smul`, `.clm_comp`, `.adjoint`: the algebraic
  rules; `.clm_comp` uses bounds of the norms of the two factors at the point.
* `HasFDerivBound.of_norm_fderiv_le`, `.of_norm_fderiv_le_add`: the bound from one of the values of
  the derivative by those of one or two other families.
* `HasFDerivBound.pinv`, `.comp_pinv`, `.comp_adjoint_pinv`, `.dualConstraint`,
  `.pinv_comp_adjoint_pinv`, `.constrainedCov`, `.ringInverse_adjoint_comp_self`: the rules for
  coercive families.

## Implementation notes

A Mathlib candidate: the definition and the algebraic rules for a new file
`Mathlib/Analysis/Calculus/FDeriv/Bound.lean`, the rules for coercive families with the
derivatives of the pseudo-inverse in `Mathlib/Analysis/InnerProductSpace/Calculus.lean`.
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **`f` is differentiable at `x`, with a derivative of norm at most `K`.** -/
structure HasFDerivBound (f : V → F) (K : ℝ) (x : V) : Prop where
  differentiableAt : DifferentiableAt ℝ f x
  norm_fderiv_le : ‖fderiv ℝ f x‖ ≤ K

namespace HasFDerivBound

variable {f g : V → F} {K K' : ℝ} {x : V}

theorem nonneg (hf : HasFDerivBound f K x) : 0 ≤ K :=
  (norm_nonneg _).trans hf.norm_fderiv_le

theorem norm_fderiv_apply_le (hf : HasFDerivBound f K x) (v : V) :
    ‖fderiv ℝ f x v‖ ≤ K * ‖v‖ :=
  (fderiv ℝ f x).le_of_opNorm_le hf.norm_fderiv_le v

/-- The bound from that of the values of the derivative. -/
theorem of_forall_norm_le (hK : 0 ≤ K) (hf : DifferentiableAt ℝ f x)
    (h : ∀ v, ‖fderiv ℝ f x v‖ ≤ K * ‖v‖) : HasFDerivBound f K x :=
  ⟨hf, ContinuousLinearMap.opNorm_le_bound _ hK h⟩

/-- The bound from one by the derivative of another family. -/
theorem of_norm_fderiv_le {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {g : V → F'}
    {a : ℝ} (hf : HasFDerivBound f K x) (ha : 0 ≤ a) (hg : DifferentiableAt ℝ g x)
    (h : ∀ v, ‖fderiv ℝ g x v‖ ≤ a * ‖fderiv ℝ f x v‖) : HasFDerivBound g (a * K) x :=
  of_forall_norm_le (mul_nonneg ha hf.nonneg) hg fun v ↦ (h v).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.norm_fderiv_apply_le v) ha

/-- The bound from one by the derivatives of two other families. -/
theorem of_norm_fderiv_le_add {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f₁ : V → F₁} {f₂ : V → F₂} {a b : ℝ}
    (h₁ : HasFDerivBound f₁ K x) (h₂ : HasFDerivBound f₂ K' x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : DifferentiableAt ℝ g x)
    (h : ∀ v, ‖fderiv ℝ g x v‖ ≤ a * ‖fderiv ℝ f₁ x v‖ + b * ‖fderiv ℝ f₂ x v‖) :
    HasFDerivBound g (a * K + b * K') x :=
  of_forall_norm_le (add_nonneg (mul_nonneg ha h₁.nonneg) (mul_nonneg hb h₂.nonneg)) hg
    fun v ↦ (h v).trans <| by
      rw [add_mul, mul_assoc, mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₁.norm_fderiv_apply_le v) ha)
        (mul_le_mul_of_nonneg_left (h₂.norm_fderiv_apply_le v) hb)

theorem mono (hf : HasFDerivBound f K x) (h : K ≤ K') : HasFDerivBound f K' x :=
  ⟨hf.differentiableAt, hf.norm_fderiv_le.trans h⟩

theorem congr (hf : HasFDerivBound f K x) (h : g =ᶠ[nhds x] f) : HasFDerivBound g K x :=
  ⟨hf.differentiableAt.congr_of_eventuallyEq h, by rw [h.fderiv_eq]; exact hf.norm_fderiv_le⟩

theorem const (c : F) (x : V) : HasFDerivBound (fun _ ↦ c) 0 x :=
  ⟨differentiableAt_const c, by simp⟩

theorem add (hf : HasFDerivBound f K x) (hg : HasFDerivBound g K' x) :
    HasFDerivBound (fun y ↦ f y + g y) (K + K') x :=
  ⟨hf.differentiableAt.add hg.differentiableAt, by
    rw [fderiv_fun_add hf.differentiableAt hg.differentiableAt]
    exact (norm_add_le _ _).trans (add_le_add hf.norm_fderiv_le hg.norm_fderiv_le)⟩

theorem sub (hf : HasFDerivBound f K x) (hg : HasFDerivBound g K' x) :
    HasFDerivBound (fun y ↦ f y - g y) (K + K') x :=
  ⟨hf.differentiableAt.sub hg.differentiableAt, by
    rw [fderiv_fun_sub hf.differentiableAt hg.differentiableAt]
    exact (norm_sub_le _ _).trans (add_le_add hf.norm_fderiv_le hg.norm_fderiv_le)⟩

theorem neg (hf : HasFDerivBound f K x) : HasFDerivBound (fun y ↦ -f y) K x :=
  ⟨hf.differentiableAt.neg, by
    rw [fderiv_fun_neg, norm_neg]
    exact hf.norm_fderiv_le⟩

theorem const_smul {R : Type*} [NormedField R] [NormedSpace R F] [SMulCommClass ℝ R F]
    (hf : HasFDerivBound f K x) (c : R) : HasFDerivBound (fun y ↦ c • f y) (‖c‖ * K) x :=
  ⟨hf.differentiableAt.const_smul c, by
    rw [fderiv_fun_const_smul hf.differentiableAt, norm_smul]
    exact mul_le_mul_of_nonneg_left hf.norm_fderiv_le (norm_nonneg c)⟩

section Operators

variable {𝕜 E G H : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G] [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H]

/-- **The product rule**: `‖(A B)'‖ ≤ ‖A‖ ‖B'‖ + ‖A'‖ ‖B‖`. -/
theorem clm_comp {A : V → G →L[𝕜] H} {B : V → E →L[𝕜] G} {a b : ℝ} (hA : HasFDerivBound A K x)
    (hB : HasFDerivBound B K' x) (ha : ‖A x‖ ≤ a) (hb : ‖B x‖ ≤ b) :
    HasFDerivBound (fun y ↦ A y ∘L B y) (a * K' + K * b) x := by
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  refine of_forall_norm_le (add_nonneg (mul_nonneg ha0 hB.nonneg) (mul_nonneg hA.nonneg hb0))
    (hA.differentiableAt.clm_comp_restrictScalars hB.differentiableAt) fun v ↦ ?_
  refine (norm_fderiv_clm_comp_restrictScalars_apply_le hA.differentiableAt hB.differentiableAt
    v).trans ?_
  have h₁ := mul_le_mul ha (hB.norm_fderiv_apply_le v) (norm_nonneg _) ha0
  have h₂ := mul_le_mul (hA.norm_fderiv_apply_le v) hb (norm_nonneg _)
    (mul_nonneg hA.nonneg (norm_nonneg v))
  linarith

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem adjoint [CompleteSpace E] [CompleteSpace G] {A : V → E →L[𝕜] G}
    (hA : HasFDerivBound A K x) :
    HasFDerivBound (fun y ↦ ContinuousLinearMap.adjoint (A y)) K x :=
  of_forall_norm_le hA.nonneg hA.differentiableAt.adjoint fun v ↦ by
    rw [fderiv_adjoint_apply, LinearIsometryEquiv.norm_map]
    exact hA.norm_fderiv_apply_le v

variable [FiniteDimensional 𝕜 E] [CompleteSpace E] [FiniteDimensional 𝕜 G] [CompleteSpace G]
  [FiniteDimensional 𝕜 H] [CompleteSpace H]

/-- `‖(A⁺)'‖ ≤ 2 c⁻² ‖A'‖` for a coercive `A`. -/
theorem pinv {A : V → E →L[𝕜] G} (hA : HasFDerivBound A K x) {c : ℝ} (hc : 0 < c)
    (hAc : ∀ y, c * ‖y‖ ≤ ‖A x y‖) : HasFDerivBound (fun y ↦ (A y).pinv) (2 * c⁻¹ ^ 2 * K) x :=
  hA.of_norm_fderiv_le (by positivity)
    (hA.differentiableAt.pinv (injective_of_forall_mul_norm_le hc hAc))
    (norm_fderiv_pinv_le hc hA.differentiableAt hAc)

omit [FiniteDimensional 𝕜 H] [CompleteSpace H] in
/-- `‖(J (A⁺)^*)'‖ ≤ 2 c⁻² ‖A'‖` for a coercive `A` and `‖J‖ ≤ 1`: a component of
`A (A^* A)⁻¹ = (A⁺)^*`. -/
theorem comp_adjoint_pinv {A : V → E →L[𝕜] G} (hA : HasFDerivBound A K x) {c : ℝ} (hc : 0 < c)
    (hAc : ∀ y, c * ‖y‖ ≤ ‖A x y‖) {J : G →L[𝕜] H} (hJ : ‖J‖ ≤ 1) :
    HasFDerivBound (fun y ↦ J ∘L ContinuousLinearMap.adjoint (A y).pinv) (2 * c⁻¹ ^ 2 * K) x :=
  ((const J x).clm_comp (hA.pinv hc hAc).adjoint hJ (norm_adjoint_pinv_le hc hAc)).mono
    (le_of_eq (by ring))

/-- `‖(A A⁺)'‖ ≤ 2 c⁻¹ ‖A'‖` for a coercive `A`. -/
theorem comp_pinv {A : V → E →L[𝕜] G} (hA : HasFDerivBound A K x) {c : ℝ} (hc : 0 < c)
    (hAc : ∀ y, c * ‖y‖ ≤ ‖A x y‖) :
    HasFDerivBound (fun y ↦ A y ∘L (A y).pinv) (2 * c⁻¹ * K) x :=
  hA.of_norm_fderiv_le (by positivity)
    (hA.differentiableAt.hasFDerivAt.comp_pinv
      (injective_of_forall_mul_norm_le hc hAc)).differentiableAt
    (norm_fderiv_comp_pinv_le hc hA.differentiableAt hAc)

/-- `‖((A^* A)⁻¹)'‖ ≤ 4 c⁻³ ‖A'‖` for a coercive `A`. -/
theorem ringInverse_adjoint_comp_self {A : V → E →L[𝕜] G} (hA : HasFDerivBound A K x) {c : ℝ}
    (hc : 0 < c) (hAc : ∀ y, c * ‖y‖ ≤ ‖A x y‖) :
    HasFDerivBound (fun y ↦ Ring.inverse (ContinuousLinearMap.adjoint (A y) ∘L A y))
      (4 * c⁻¹ ^ 3 * K) x :=
  hA.of_norm_fderiv_le (by positivity) (.ringInverse_adjoint_comp_self hc hA.differentiableAt hAc)
    (norm_fderiv_ringInverse_adjoint_comp_self_le hc hA.differentiableAt hAc)

/-- `‖(B⁺ (S⁺)^*)'‖ ≤ 2 c⁻² κ⁻¹ ‖B'‖ + 2 c⁻¹ κ⁻² ‖S'‖` for coercive `B` and `S`. -/
theorem pinv_comp_adjoint_pinv {B : V → E →L[𝕜] G} {S : V → H →L[𝕜] G}
    (hB : HasFDerivBound B K x) (hS : HasFDerivBound S K' x) {c κ : ℝ} (hc : 0 < c)
    (hBc : ∀ y, c * ‖y‖ ≤ ‖B x y‖) (hκ : 0 < κ) (hSc : ∀ z, κ * ‖z‖ ≤ ‖S x z‖) :
    HasFDerivBound (fun y ↦ (B y).pinv ∘L ContinuousLinearMap.adjoint (S y).pinv)
      (2 * c⁻¹ ^ 2 * κ⁻¹ * K + 2 * c⁻¹ * κ⁻¹ ^ 2 * K') x :=
  hB.of_norm_fderiv_le_add hS (by positivity) (by positivity)
    ((hB.differentiableAt.pinv (injective_of_forall_mul_norm_le hc hBc)).clm_comp_restrictScalars
      (hS.differentiableAt.pinv (injective_of_forall_mul_norm_le hκ hSc)).adjoint)
    (norm_fderiv_pinv_comp_adjoint_pinv_le hc hB.differentiableAt hBc hκ hS.differentiableAt hSc)

/-- `‖C'‖ ≤ 4 c⁻³ ‖B'‖ + 2 c⁻² κ⁻¹ ‖S'‖` for `C = B⁺ (1 - S S⁺) (B⁺)^*`. -/
theorem constrainedCov {B : V → E →L[𝕜] G} {S : V → H →L[𝕜] G}
    (hB : HasFDerivBound B K x) (hS : HasFDerivBound S K' x) {c κ : ℝ} (hc : 0 < c)
    (hBc : ∀ y, c * ‖y‖ ≤ ‖B x y‖) (hκ : 0 < κ) (hSc : ∀ z, κ * ‖z‖ ≤ ‖S x z‖) :
    HasFDerivBound (fun y ↦ (B y).constrainedCov (S y))
      (4 * c⁻¹ ^ 3 * K + 2 * c⁻¹ ^ 2 * κ⁻¹ * K') x := by
  have hP := (hS.differentiableAt.hasFDerivAt.comp_pinv
    (injective_of_forall_mul_norm_le hκ hSc)).differentiableAt.const_sub (.id 𝕜 G)
  have hB' := hB.differentiableAt.pinv (injective_of_forall_mul_norm_le hc hBc)
  exact hB.of_norm_fderiv_le_add hS (by positivity) (by positivity)
    (hB'.clm_comp_restrictScalars (hP.clm_comp_restrictScalars hB'.adjoint))
    (norm_fderiv_constrainedCov_le hc hB.differentiableAt hBc hκ hS.differentiableAt hSc)

omit [FiniteDimensional 𝕜 H] in
/-- `‖S'‖ ≤ 2 c⁻² q ‖B'‖ + c⁻¹ ‖Q'‖` for the dual constraint `S = (Q B⁺)^*`, `‖Q‖ ≤ q`. -/
theorem dualConstraint {B : V → E →L[𝕜] G} {Q : V → E →L[𝕜] H} (hB : HasFDerivBound B K x)
    (hQ : HasFDerivBound Q K' x) {c q : ℝ} (hc : 0 < c) (hBc : ∀ y, c * ‖y‖ ≤ ‖B x y‖)
    (hq : ‖Q x‖ ≤ q) :
    HasFDerivBound (fun y ↦ (B y).dualConstraint (Q y)) (2 * c⁻¹ ^ 2 * q * K + c⁻¹ * K') x := by
  have hq0 := (norm_nonneg _).trans hq
  exact hB.of_norm_fderiv_le_add hQ (by positivity) (by positivity)
    (.dualConstraint hc hB.differentiableAt hBc hQ.differentiableAt) fun v ↦
      (norm_fderiv_dualConstraint_le hc hB.differentiableAt hBc hQ.differentiableAt v).trans
        (by gcongr)

end Operators

end HasFDerivBound
