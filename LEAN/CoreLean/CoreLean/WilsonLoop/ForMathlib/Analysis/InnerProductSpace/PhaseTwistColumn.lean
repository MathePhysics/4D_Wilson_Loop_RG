module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiLpColumn

/-!
# The values of a transposed family in the norm of the supremum

Let `s(p)` be a family of operators between the `ℓ²` functions on two finite sets, with values on a
set which carries no phases (`φ' = 0`).  The values of `s(p)^* g` are those of the changed family
`phaseTwist 0 φ s` up to a phase, so they are bounded, with their derivative, by the norms of the
changed family on the `ℓ¹` functions (`PiLp.norm_adjoint_apply_le_columnL`).

## Main statements

* `phaseTwist_apply_zero`: at `p = 0` the change of the phases does nothing.
* `adjoint_apply_eq_exp_smul`: the values of the transposed family.
* `differentiableAt_adjoint_apply_pi`, `norm_adjoint_apply_pi_le`,
  `norm_fderiv_adjoint_apply_pi_le`.
-/

@[expose] public section

noncomputable section

variable {D D' V W P : Type*} [Fintype D] [Fintype D'] [NormedAddCommGroup V]
  [InnerProductSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] [NormedAddCommGroup P] [NormedSpace ℝ P] {φ : D → StrongDual ℝ P}
  {s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W}
  {g : PiLp 2 fun _ : D' ↦ W} {p : P} {R M M' : ℝ}

omit [CompleteSpace V] in
/-- At `p = 0` the phases are `1`. -/
theorem phaseIsometry_apply_zero (f : PiLp 2 fun _ : D ↦ V) : phaseIsometry V φ 0 f = f := by
  ext d
  simp

omit [CompleteSpace V] [CompleteSpace W] in
/-- At `p = 0` the change of the phases does nothing. -/
theorem phaseTwist_apply_zero {φ' : D' → StrongDual ℝ P} : phaseTwist φ' φ s 0 = s 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [phaseTwist_apply, phaseIsometry_apply_zero, LinearIsometryEquiv.symm_apply_eq,
    phaseIsometry_apply_zero]

/-- **The values of the transposed family** are those of the transpose of the changed family, with
the phases of the points. -/
theorem adjoint_apply_eq_exp_smul (d : D) : ContinuousLinearMap.adjoint (s p) g d =
    Complex.exp (Complex.I * φ d p) •
      ContinuousLinearMap.adjoint (phaseTwist (0 : D' → StrongDual ℝ P) φ s p) g d := by
  rw [← congrFun (phaseTwist_adjoint (φ := φ) (φ' := (0 : D' → StrongDual ℝ P)) (s := s)) p,
    phaseTwist_apply, phaseIsometry_zero, ← phaseIsometry_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- The values of a transposed family are bounded by the norm of the changed family on the `ℓ¹`
functions. -/
theorem norm_adjoint_apply_pi_le (hg : ∀ d', ‖g d'‖ ≤ 1)
    (hs : ‖PiLp.columnL (phaseTwist (0 : D' → StrongDual ℝ P) φ s p)‖ ≤ M) :
    ‖fun d ↦ ContinuousLinearMap.adjoint (s p) g d‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hs)).2 fun d ↦ ?_
  rw [adjoint_apply_eq_exp_smul (φ := φ), norm_smul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact ((PiLp.norm_adjoint_apply_le_columnL _ hg d).trans_eq (mul_one _)).trans hs

/-- The value of the transpose at a point, as a real linear map of the operator. -/
private def adjointEval (g : PiLp 2 fun _ : D' ↦ W) (d : D) :
    (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) →L[ℝ] V :=
  ((PiLp.proj 2 (fun _ : D ↦ V) d : _ →L[ℂ] V).restrictScalars ℝ ∘L
    (ContinuousLinearMap.apply ℂ (PiLp 2 fun _ : D ↦ V) g).restrictScalars ℝ) ∘L
      (ContinuousLinearMap.realAdjoint :
        (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) ≃L[ℝ] _).toContinuousLinearMap

private theorem hasFDerivAt_adjoint_apply
    (hd : DifferentiableAt ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p) (d : D) :
    HasFDerivAt (fun p ↦ ContinuousLinearMap.adjoint (s p) g d)
      (Complex.exp (Complex.I * φ d p) • (adjointEval g d ∘L
          fderiv ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p) +
        (Complex.exp (Complex.I * φ d p) • (Complex.I • Complex.ofRealCLM ∘L φ d)).smulRight
          (ContinuousLinearMap.adjoint (phaseTwist (0 : D' → StrongDual ℝ P) φ s p) g d)) p := by
  have h1 := (((Complex.ofRealCLM ∘L φ d).hasFDerivAt (x := p)).const_mul Complex.I).cexp
  have h2 := (adjointEval g d).hasFDerivAt.comp p hd.hasFDerivAt
  refine (h1.smul h2).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  exact adjoint_apply_eq_exp_smul (φ := φ) d

/-- The values of a transposed family are differentiable if the changed family is. -/
theorem differentiableAt_adjoint_apply_pi
    (hd : DifferentiableAt ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p) :
    DifferentiableAt ℝ (fun p d ↦ ContinuousLinearMap.adjoint (s p) g d) p :=
  differentiableAt_pi.2 fun d ↦ (hasFDerivAt_adjoint_apply hd d).differentiableAt

/-- **The derivative of the values of a transposed family** is bounded by the derivative of the
changed family on the `ℓ¹` functions, and by its norm times the size of the phases. -/
theorem norm_fderiv_adjoint_apply_pi_le (hR : 0 ≤ R) (hφ : ∀ d, ‖φ d‖ ≤ R) (hg : ∀ d', ‖g d'‖ ≤ 1)
    (hd : DifferentiableAt ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p) (hM' : 0 ≤ M')
    (hs : ‖PiLp.columnL (phaseTwist (0 : D' → StrongDual ℝ P) φ s p)‖ ≤ M)
    (hs' : ∀ v, ‖PiLp.columnL (fderiv ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p v)‖ ≤
      M' * ‖v‖) :
    ‖fderiv ℝ (fun p d ↦ ContinuousLinearMap.adjoint (s p) g d) p‖ ≤ M' + R * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hs
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun d ↦ ?_
  rw [fderiv_pi fun d ↦ (hasFDerivAt_adjoint_apply hd d).differentiableAt,
    ContinuousLinearMap.pi_apply, (hasFDerivAt_adjoint_apply hd d).fderiv]
  have he : ‖Complex.exp (Complex.I * φ d p)‖ = 1 := by
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have h1 := ((PiLp.norm_adjoint_apply_le_columnL
    (fderiv ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p v) hg d).trans_eq (mul_one _)).trans
      (hs' v)
  have h2 := ((PiLp.norm_adjoint_apply_le_columnL
    (phaseTwist (0 : D' → StrongDual ℝ P) φ s p) hg d).trans_eq (mul_one _)).trans hs
  have h3 : ‖φ d v‖ ≤ R * ‖v‖ := ((φ d).le_opNorm v).trans (by gcongr; exact hφ d)
  refine (norm_add_le (Complex.exp (Complex.I * φ d p) • ContinuousLinearMap.adjoint
      (fderiv ℝ (phaseTwist (0 : D' → StrongDual ℝ P) φ s) p v) g d)
    ((Complex.exp (Complex.I * φ d p) • (Complex.I • ((φ d v : ℝ) : ℂ))) •
      ContinuousLinearMap.adjoint (phaseTwist (0 : D' → StrongDual ℝ P) φ s p) g d)).trans ?_
  rw [add_mul, norm_smul, norm_smul, norm_smul, norm_smul, he, one_mul, one_mul, Complex.norm_I,
    one_mul, Complex.norm_real]
  exact add_le_add h1 ((mul_le_mul h3 h2 (norm_nonneg _) (by positivity)).trans_eq (by ring))
