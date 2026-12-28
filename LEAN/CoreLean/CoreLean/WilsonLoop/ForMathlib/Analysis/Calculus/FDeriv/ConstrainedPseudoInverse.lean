module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompCLM
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedPseudoInverse

/-!
# The derivatives of the operators of a constrained minimisation

Let `B(t)` and `S(t)` be families of maps, over `ℝ` or `ℂ`, which depend differentiably on real
parameters and are coercive at the point, `c ‖x‖ ≤ ‖B x‖` and `κ ‖z‖ ≤ ‖S z‖`.  The operators of
`Analysis/InnerProductSpace/ConstrainedPseudoInverse.lean` have the derivatives bounded by

* `‖(B⁺ (S⁺)^*)'‖ ≤ 2 c⁻² κ⁻¹ ‖B'‖ + 2 c⁻¹ κ⁻² ‖S'‖` (the minimiser);
* `‖(S⁺ (S⁺)^*)'‖ ≤ 4 κ⁻³ ‖S'‖` (the inverse of `S^* S`);
* `‖(B⁺ (1 - S S⁺) (B⁺)^*)'‖ ≤ 4 c⁻³ ‖B'‖ + 2 c⁻² κ⁻¹ ‖S'‖` (the constrained covariance).

For the dual constraint `S = (Q B⁺)^*` of a family `Q(t)`,
`‖S'‖ ≤ 2 c⁻² ‖Q‖ ‖B'‖ + c⁻¹ ‖Q'‖` (`norm_fderiv_dualConstraint_le`).  So the three bounds involve
`c`, `κ`, `‖Q‖`, `‖B'‖` and `‖Q'‖` at the point only: they are uniform in the dimensions.

## Main statements

* `norm_fderiv_pinv_comp_adjoint_pinv_le`, `norm_fderiv_ringInverse_adjoint_comp_self_le`,
  `norm_fderiv_constrainedCov_le`: the three bounds for any coercive `S`.
* `norm_fderiv_dualConstraint_le`: the bound of `S'`.
* `norm_fderiv_minimiser_le`, `norm_fderiv_ringInverse_dualConstraint_le`,
  `norm_fderiv_constrainedCov_dualConstraint_le`: the three bounds for the dual constraint.

## Implementation notes

A Mathlib candidate, with `Analysis/Calculus/FDeriv/PseudoInverse.lean`, for
`Mathlib/Analysis/InnerProductSpace/Calculus.lean`, with the other derivatives of the
constructions of inner product spaces.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:current-terms` (d), `S-lem:coercive-step`,
  `S-prop:top-level` (c).
-/

@[expose] public section

open ContinuousLinearMap

noncomputable section

variable {𝕜 E F G V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [FiniteDimensional 𝕜 G] [CompleteSpace G] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
  [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V → E →L[𝕜] F} {S : V → G →L[𝕜] F}
  {Q : V → E →L[𝕜] G} {t : V} {c κ : ℝ}

/-! ### A coercive second factor -/

section Coercive

variable (hc : 0 < c) (hB : DifferentiableAt ℝ B t) (hBc : ∀ x, c * ‖x‖ ≤ ‖B t x‖) (hκ : 0 < κ)
  (hS : DifferentiableAt ℝ S t) (hSc : ∀ z, κ * ‖z‖ ≤ ‖S t z‖)
include hc hB hBc

/-- `‖((B⁺)^*)'‖ ≤ 2 c⁻² ‖B'‖`. -/
theorem norm_fderiv_adjoint_pinv_le (v : V) :
    ‖fderiv ℝ (fun s ↦ adjoint (B s).pinv) t v‖ ≤ 2 * c⁻¹ ^ 2 * ‖fderiv ℝ B t v‖ := by
  rw [fderiv_adjoint_apply, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_pinv_le hc hB hBc v

include hκ hS hSc

/-- **The derivative of the minimiser**: `‖(B⁺ (S⁺)^*)'‖ ≤ 2 c⁻² κ⁻¹ ‖B'‖ + 2 c⁻¹ κ⁻² ‖S'‖`. -/
theorem norm_fderiv_pinv_comp_adjoint_pinv_le (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).pinv ∘L adjoint (S s).pinv) t v‖ ≤
      2 * c⁻¹ ^ 2 * κ⁻¹ * ‖fderiv ℝ B t v‖ + 2 * c⁻¹ * κ⁻¹ ^ 2 * ‖fderiv ℝ S t v‖ := by
  have hB' := hB.pinv (injective_of_forall_mul_norm_le hc hBc)
  have hS' := (hS.pinv (injective_of_forall_mul_norm_le hκ hSc)).adjoint
  refine (norm_fderiv_clm_comp_restrictScalars_apply_le hB' hS' v).trans ?_
  have h₁ := mul_le_mul (norm_pinv_le hc hBc) (norm_fderiv_adjoint_pinv_le hκ hS hSc v)
    (norm_nonneg _) (inv_nonneg.2 hc.le)
  have h₂ := mul_le_mul (norm_fderiv_pinv_le hc hB hBc v) (norm_adjoint_pinv_le hκ hSc)
    (norm_nonneg _) (by positivity)
  linarith

/-- **The derivative of the constrained covariance**:
`‖(B⁺ (1 - S S⁺) (B⁺)^*)'‖ ≤ 4 c⁻³ ‖B'‖ + 2 c⁻² κ⁻¹ ‖S'‖`. -/
theorem norm_fderiv_constrainedCov_le (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).constrainedCov (S s)) t v‖ ≤
      4 * c⁻¹ ^ 3 * ‖fderiv ℝ B t v‖ + 2 * c⁻¹ ^ 2 * κ⁻¹ * ‖fderiv ℝ S t v‖ := by
  have hB' := hB.pinv (injective_of_forall_mul_norm_le hc hBc)
  have hP : DifferentiableAt ℝ (fun s ↦ .id 𝕜 F - S s ∘L (S s).pinv) t :=
    (hS.hasFDerivAt.comp_pinv
      (injective_of_forall_mul_norm_le hκ hSc)).differentiableAt.const_sub _
  have hP' : ‖fderiv ℝ (fun s ↦ .id 𝕜 F - S s ∘L (S s).pinv) t v‖ ≤
      2 * κ⁻¹ * ‖fderiv ℝ S t v‖ := by
    rw [fderiv_const_sub, neg_apply, norm_neg]
    exact norm_fderiv_comp_pinv_le hκ hS hSc v
  have hPB : ‖fderiv ℝ (fun s ↦ (.id 𝕜 F - S s ∘L (S s).pinv) ∘L adjoint (B s).pinv) t v‖ ≤
      1 * (2 * c⁻¹ ^ 2 * ‖fderiv ℝ B t v‖) + 2 * κ⁻¹ * ‖fderiv ℝ S t v‖ * c⁻¹ :=
    (norm_fderiv_clm_comp_restrictScalars_apply_le hP hB'.adjoint v).trans (add_le_add
      (mul_le_mul (norm_id_sub_comp_pinv_le _) (norm_fderiv_adjoint_pinv_le hc hB hBc v)
        (norm_nonneg _) zero_le_one)
      (mul_le_mul hP' (norm_adjoint_pinv_le hc hBc) (norm_nonneg _) (by positivity)))
  have hPB' : ‖(.id 𝕜 F - S t ∘L (S t).pinv) ∘L adjoint (B t).pinv‖ ≤ c⁻¹ :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_id_sub_comp_pinv_le _)).trans (norm_adjoint_pinv_le hc hBc))
  refine (norm_fderiv_clm_comp_restrictScalars_apply_le hB'
    (hP.clm_comp_restrictScalars hB'.adjoint) v).trans ?_
  have h₁ := mul_le_mul (norm_pinv_le hc hBc) hPB (norm_nonneg _) (inv_nonneg.2 hc.le)
  have h₂ := mul_le_mul (norm_fderiv_pinv_le hc hB hBc v) hPB' (norm_nonneg _) (by positivity)
  linarith

omit hc hB hBc [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G] in
/-- Near a point where `S` is coercive, `(S^* S)⁻¹ = S⁺ (S⁺)^*`. -/
private theorem eventuallyEq_ringInverse_adjoint_comp_self :
    (fun s ↦ Ring.inverse (adjoint (S s) ∘L S s)) =ᶠ[nhds t]
      fun s ↦ (S s).pinv ∘L adjoint (S s).pinv := by
  filter_upwards [hS.continuousAt.eventually_mem (isOpen_injective.mem_nhds
    (injective_of_forall_mul_norm_le hκ hSc))] with s hs
  exact ringInverse_adjoint_comp_self hs

omit hc hB hBc in
/-- The inverse of a coercive form is differentiable. -/
theorem DifferentiableAt.ringInverse_adjoint_comp_self :
    DifferentiableAt ℝ (fun s ↦ Ring.inverse (ContinuousLinearMap.adjoint (S s) ∘L S s)) t :=
  have h := hS.pinv (injective_of_forall_mul_norm_le hκ hSc)
  (h.clm_comp_restrictScalars h.adjoint).congr_of_eventuallyEq
    (eventuallyEq_ringInverse_adjoint_comp_self hκ hS hSc)

omit hc hB hBc in
/-- **The derivative of the inverse of a coercive form**: `‖((S^* S)⁻¹)'‖ ≤ 4 κ⁻³ ‖S'‖`. -/
theorem norm_fderiv_ringInverse_adjoint_comp_self_le (v : V) :
    ‖fderiv ℝ (fun s ↦ Ring.inverse (adjoint (S s) ∘L S s)) t v‖ ≤
      4 * κ⁻¹ ^ 3 * ‖fderiv ℝ S t v‖ := by
  rw [(eventuallyEq_ringInverse_adjoint_comp_self hκ hS hSc).fderiv_eq]
  refine (norm_fderiv_pinv_comp_adjoint_pinv_le hκ hS hSc hκ hS hSc v).trans_eq ?_
  ring

end Coercive

/-! ### The dual constraint -/

section DualConstraint

variable (hc : 0 < c) (hB : DifferentiableAt ℝ B t) (hBc : ∀ x, c * ‖x‖ ≤ ‖B t x‖)
  (hQ : DifferentiableAt ℝ Q t)
include hc hB hBc hQ

omit [FiniteDimensional 𝕜 G] in
/-- The dual constraint of differentiable families is differentiable. -/
theorem DifferentiableAt.dualConstraint :
    DifferentiableAt ℝ (fun s ↦ (B s).dualConstraint (Q s)) t :=
  (hQ.clm_comp_restrictScalars (hB.pinv (injective_of_forall_mul_norm_le hc hBc))).adjoint

omit [FiniteDimensional 𝕜 G] in
/-- **The derivative of the dual constraint** `S = (Q B⁺)^*`:
`‖S'‖ ≤ 2 c⁻² ‖Q‖ ‖B'‖ + c⁻¹ ‖Q'‖`. -/
theorem norm_fderiv_dualConstraint_le (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).dualConstraint (Q s)) t v‖ ≤
      2 * c⁻¹ ^ 2 * ‖Q t‖ * ‖fderiv ℝ B t v‖ + c⁻¹ * ‖fderiv ℝ Q t v‖ := by
  have hB' := hB.pinv (injective_of_forall_mul_norm_le hc hBc)
  have h := norm_fderiv_clm_comp_restrictScalars_apply_le hQ hB' v
  have h₁ := mul_le_mul_of_nonneg_left (norm_fderiv_pinv_le hc hB hBc v) (norm_nonneg (Q t))
  have h₂ := mul_le_mul_of_nonneg_left (norm_pinv_le hc hBc) (norm_nonneg (fderiv ℝ Q t v))
  calc _ = ‖adjoint (fderiv ℝ (fun s ↦ Q s ∘L (B s).pinv) t v)‖ :=
        congrArg norm (fderiv_adjoint_apply _ _ _)
    _ = ‖fderiv ℝ (fun s ↦ Q s ∘L (B s).pinv) t v‖ := LinearIsometryEquiv.norm_map _ _
    _ ≤ _ := by linarith

variable (hκ : 0 < κ) (hSc : ∀ z, κ * ‖z‖ ≤ ‖(B t).dualConstraint (Q t) z‖)
include hκ hSc

/-- **The derivative of the minimiser** `H = B⁺ (S⁺)^*` of the form `‖B x‖²` under `Q x = z`:
`‖H'‖ ≤ 2 c⁻² κ⁻¹ (1 + 2 c⁻¹ κ⁻¹ ‖Q‖) ‖B'‖ + 2 c⁻² κ⁻² ‖Q'‖`. -/
theorem norm_fderiv_minimiser_le (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).pinv ∘L adjoint ((B s).dualConstraint (Q s)).pinv) t v‖ ≤
      2 * c⁻¹ ^ 2 * κ⁻¹ * (1 + 2 * c⁻¹ * κ⁻¹ * ‖Q t‖) * ‖fderiv ℝ B t v‖ +
        2 * c⁻¹ ^ 2 * κ⁻¹ ^ 2 * ‖fderiv ℝ Q t v‖ := by
  refine (norm_fderiv_pinv_comp_adjoint_pinv_le hc hB hBc hκ (hB.dualConstraint hc hBc hQ) hSc
    v).trans ?_
  have h := mul_le_mul_of_nonneg_left (norm_fderiv_dualConstraint_le hc hB hBc hQ v)
    (show 0 ≤ 2 * c⁻¹ * κ⁻¹ ^ 2 by positivity)
  linarith

/-- **The derivative of `(Q G Q^*)⁻¹ = (S^* S)⁻¹`**, `G = (B^* B)⁻¹`: it is at most
`8 c⁻² κ⁻³ ‖Q‖ ‖B'‖ + 4 c⁻¹ κ⁻³ ‖Q'‖`. -/
theorem norm_fderiv_ringInverse_dualConstraint_le (v : V) :
    ‖fderiv ℝ (fun s ↦ Ring.inverse
        (adjoint ((B s).dualConstraint (Q s)) ∘L (B s).dualConstraint (Q s))) t v‖ ≤
      8 * c⁻¹ ^ 2 * κ⁻¹ ^ 3 * ‖Q t‖ * ‖fderiv ℝ B t v‖ +
        4 * c⁻¹ * κ⁻¹ ^ 3 * ‖fderiv ℝ Q t v‖ := by
  refine (norm_fderiv_ringInverse_adjoint_comp_self_le hκ (hB.dualConstraint hc hBc hQ) hSc
    v).trans ?_
  have h := mul_le_mul_of_nonneg_left (norm_fderiv_dualConstraint_le hc hB hBc hQ v)
    (show 0 ≤ 4 * κ⁻¹ ^ 3 by positivity)
  linarith

/-- **The derivative of the covariance** `C = G - G Q^* (Q G Q^*)⁻¹ Q G` of the form `‖B x‖²` on
`ker Q`: `‖C'‖ ≤ 4 c⁻³ (1 + c⁻¹ κ⁻¹ ‖Q‖) ‖B'‖ + 2 c⁻³ κ⁻¹ ‖Q'‖`. -/
theorem norm_fderiv_constrainedCov_dualConstraint_le (v : V) :
    ‖fderiv ℝ (fun s ↦ (B s).constrainedCov ((B s).dualConstraint (Q s))) t v‖ ≤
      4 * c⁻¹ ^ 3 * (1 + c⁻¹ * κ⁻¹ * ‖Q t‖) * ‖fderiv ℝ B t v‖ +
        2 * c⁻¹ ^ 3 * κ⁻¹ * ‖fderiv ℝ Q t v‖ := by
  refine (norm_fderiv_constrainedCov_le hc hB hBc hκ (hB.dualConstraint hc hBc hQ) hSc v).trans ?_
  have h := mul_le_mul_of_nonneg_left (norm_fderiv_dualConstraint_le hc hB hBc hQ v)
    (show 0 ≤ 2 * c⁻¹ ^ 2 * κ⁻¹ by positivity)
  linarith

end DualConstraint
