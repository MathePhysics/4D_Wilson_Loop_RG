module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Bound
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompCLM
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverseIsometry
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.RingInverseSmulConj

/-!
# The change of the phases on the cells of a family of operators

A family `s(p)` of operators between functions on finite sets `D`, `D'`, depending on a parameter
`p` of a real normed space `P`, is changed by diagonal unitary operators `U(p) = diag(e^{iφ_d(p)})`
and `U'(p) = diag(e^{iφ'_{d'}(p)})`, with real linear functionals `φ_d`, `φ'_{d'}` on `P`, to
`U'(p)⁻¹ s(p) U(p)`. This respects composites, adjoints, inverses and pseudo-inverses, and does not
change the norm. The derivatives in `p` differ by at most `(sup |φ'| + sup |φ|) ‖s(p)‖`.

**Use.** The Bloch symbol of a translation-invariant operator at the momentum `p` acts on the values
of a Bloch field on a fundamental cell. For positions `x_d` of the points of the cells and
`φ_d(p) = ⟨p, x_d⟩`, `U(p)⁻¹` changes these values to those of the periodic part
`e^{-i⟨p, x⟩} A(x)` of the field `A`. The entry of the operator between two points then carries the
phase of their actual displacement, also where it crosses the boundary of the cell, so that the
derivative in `p` costs the range of the operator and not the diameter of the cell. The comparison
of the two derivatives holds for every choice of the positions. The Hilbert–Schmidt norms of the
values of a Bloch field are those of its periodic part, so that they are periodic
(`IsHsPeriodic.of_smul` of `Core/CellNorms.lean`); no second notion of a periodic field is needed.

The parameter space is any normed space, and the phases are functionals, so that a symbol which
depends on two momenta, from the momentum `p'` to `p' + p`, is covered with `P` the pairs of momenta
and the functionals `(p', p) ↦ ⟨p', x_d⟩` and `(p', p) ↦ ⟨p' + p, x'_{d'}⟩`.

## Main definitions

* `phaseIsometry φ p`: the diagonal unitary operator `diag(e^{iφ_d(p)})`.
* `phaseTwist φ' φ s`: the family `p ↦ U'(p)⁻¹ s(p) U(p)`.

## Main statements

* `phaseTwist_comp`, `phaseTwist_id`, `phaseTwist_adjoint`, `phaseTwist_ringInverse`,
  `phaseTwist_pinv`, `norm_phaseTwist`, and `phaseTwist_add`, `phaseTwist_sub`,
  `phaseTwist_const_smul`.
* `mul_norm_sq_le_re_inner_phaseTwist`: a lower bound of a form is kept.
* `phaseTwist_single_apply`: the phase `e^{i(φ_d(p) - φ'_{d'}(p))}` of the entry from `d` to `d'`.
* `norm_fderiv_phaseTwist_apply_le`, `norm_fderiv_apply_le_phaseTwist`: the comparison of the
  derivatives, in the two directions; `HasFDerivBound.of_phaseTwist`: the derivative of a bounded
  family from that of the changed family.
-/

@[expose] public section

open scoped InnerProductSpace Ring

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D D' D'' V W U : Type*} [Fintype D]
  [Fintype D'] [Fintype D''] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-! ### The diagonal unitary operators -/

/-- **The diagonal unitary operator `diag(e^{iφ_d(p)})`** on the functions on a finite set `D`, for
real linear functionals `φ_d` of the parameter `p`. -/
def phaseIsometry (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (φ : D → StrongDual ℝ P) (p : P) :
    PiLp 2 (fun _ : D ↦ V) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : D ↦ V) :=
  LinearIsometryEquiv.piLpCongrRight 2 fun d ↦
    { LinearEquiv.smulOfNeZero ℂ V (Complex.exp (Complex.I * φ d p)) (Complex.exp_ne_zero _) with
      norm_map' := fun v ↦ by
        change ‖Complex.exp (Complex.I * φ d p) • v‖ = ‖v‖
        rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul] }

@[simp]
theorem phaseIsometry_apply (φ : D → StrongDual ℝ P) (p : P) (f : PiLp 2 fun _ : D ↦ V) (d : D) :
    phaseIsometry V φ p f d = Complex.exp (Complex.I * φ d p) • f d :=
  rfl

theorem phaseIsometry_phaseIsometry (φ ψ : D → StrongDual ℝ P) (p : P)
    (f : PiLp 2 fun _ : D ↦ V) :
    phaseIsometry V φ p (phaseIsometry V ψ p f) = phaseIsometry V (φ + ψ) p f := by
  ext d
  simp [smul_smul, ← Complex.exp_add, mul_add]

@[simp]
theorem phaseIsometry_zero (p : P) (f : PiLp 2 fun _ : D ↦ V) :
    phaseIsometry V (0 : D → StrongDual ℝ P) p f = f := by
  ext d
  simp

theorem phaseIsometry_symm (φ : D → StrongDual ℝ P) (p : P) :
    (phaseIsometry V φ p).symm = phaseIsometry V (-φ) p := by
  refine LinearIsometryEquiv.ext fun f ↦ (LinearIsometryEquiv.symm_apply_eq _).2 ?_
  rw [phaseIsometry_phaseIsometry, add_neg_cancel, phaseIsometry_zero]

section Derivative

variable [DecidableEq D] (φ : D → StrongDual ℝ P)

/-- The derivative `diag(iφ_d(v))` of the diagonal unitary operators at `p = 0`. -/
def phaseGenerator (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    P →L[ℝ] (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V) :=
  ∑ d, (φ d).smulRight (Complex.I •
    (((PiLp.continuousLinearEquiv 2 ℂ fun _ : D ↦ V).symm : (D → V) →L[ℂ] _) ∘L
      ContinuousLinearMap.single ℂ (fun _ : D ↦ V) d ∘L PiLp.proj 2 (fun _ : D ↦ V) d))

@[simp]
theorem phaseGenerator_apply_apply (v : P) (f : PiLp 2 fun _ : D ↦ V) (d : D) :
    phaseGenerator φ V v f d = (Complex.I * φ d v) • f d := by
  simp [phaseGenerator, Pi.single_apply, Finset.sum_apply,
    mul_smul, smul_comm Complex.I]

variable {φ} in
/-- `‖diag(iφ_d(v))‖ ≤ R ‖v‖` if the functionals have norms at most `R`. -/
theorem norm_phaseGenerator_apply_le {R : ℝ} (hR : 0 ≤ R) (hφ : ∀ d, ‖φ d‖ ≤ R) (v : P) :
    ‖phaseGenerator φ V v‖ ≤ R * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [phaseGenerator_apply_apply, norm_smul, mul_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real]
  gcongr
  exact ((φ d).le_opNorm v).trans (by gcongr; exact hφ d)

/-- **The derivative of the diagonal unitary operators** `U(p) = diag(e^{iφ_d(p)})` in the direction
`v` is `diag(iφ_d(v)) U(p)`. -/
theorem hasFDerivAt_phaseIsometry (p : P) :
    HasFDerivAt (𝕜 := ℝ)
      (fun p ↦ (phaseIsometry V φ p : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V))
      ((((ContinuousLinearMap.compL ℂ _ _ _).flip (phaseIsometry V φ p :
        PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V)).restrictScalars ℝ) ∘L
          phaseGenerator φ V) p := by
  let e (d : D) : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V :=
    ((PiLp.continuousLinearEquiv 2 ℂ fun _ : D ↦ V).symm : (D → V) →L[ℂ] _) ∘L
      ContinuousLinearMap.single ℂ (fun _ : D ↦ V) d ∘L PiLp.proj 2 (fun _ : D ↦ V) d
  have h (d : D) : HasFDerivAt (𝕜 := ℝ) (fun p ↦ Complex.exp (Complex.I * φ d p) • e d)
      ((Complex.exp (Complex.I * φ d p) • (Complex.I • Complex.ofRealCLM ∘L φ d)).smulRight (e d))
      p :=
    ((((Complex.ofRealCLM ∘L φ d).hasFDerivAt.const_mul Complex.I).cexp).smul_const (e d))
  have hs := HasFDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) ↦ h d
  refine (hs.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
  · ext v f d
    simp [e, Pi.single_apply, Finset.sum_apply, smul_smul]
    ring_nf
  · ext f d
    simp [e, Pi.single_apply, Finset.sum_apply]

end Derivative

/-- `‖U'(p) v‖ ≤ R ‖v‖` for the derivative of `U(p) = diag(e^{iφ_d(p)})`, if the functionals have
norms at most `R`. -/
theorem norm_fderiv_phaseIsometry_apply_le {φ : D → StrongDual ℝ P} {R : ℝ} (hR : 0 ≤ R)
    (hφ : ∀ d, ‖φ d‖ ≤ R) (p v : P) :
    ‖fderiv ℝ (fun p ↦ (phaseIsometry V φ p :
      PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V)) p v‖ ≤ R * ‖v‖ := by
  classical
  rw [(hasFDerivAt_phaseIsometry φ p).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ (phaseIsometry V φ p)).trans_le
    (norm_phaseGenerator_apply_le hR hφ v)

/-! ### The change of the phases -/

/-- **The family `p ↦ U'(p)⁻¹ s(p) U(p)`** for the diagonal unitary operators
`U(p) = diag(e^{iφ_d(p)})` and `U'(p) = diag(e^{iφ'_{d'}(p)})`. -/
def phaseTwist (φ' : D' → StrongDual ℝ P) (φ : D → StrongDual ℝ P)
    (s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) (p : P) :
    PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W :=
  ((phaseIsometry W φ' p).symm : PiLp 2 (fun _ : D' ↦ W) →L[ℂ] PiLp 2 fun _ : D' ↦ W) ∘L s p ∘L
    (phaseIsometry V φ p : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V)

variable {φ : D → StrongDual ℝ P} {φ' : D' → StrongDual ℝ P} {φ'' : D'' → StrongDual ℝ P}
  {s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W} {p : P}

theorem phaseTwist_apply (f : PiLp 2 fun _ : D ↦ V) :
    phaseTwist φ' φ s p f = (phaseIsometry W φ' p).symm (s p (phaseIsometry V φ p f)) :=
  rfl

/-- **The entries of the changed family**: the entry from `d` to `d'` has the phase
`e^{i(φ_d(p) - φ'_{d'}(p))}`. -/
theorem phaseTwist_single_apply [DecidableEq D] (d : D) (v : V) (d' : D') :
    phaseTwist φ' φ s p (PiLp.single 2 d v) d' =
      Complex.exp (Complex.I * (φ d p - φ' d' p)) • s p (PiLp.single 2 d v) d' := by
  have h : phaseIsometry V φ p (PiLp.single 2 d v) =
      Complex.exp (Complex.I * φ d p) • PiLp.single 2 d v := by
    ext i
    by_cases hi : i = d
    · subst hi; simp
    · simp [hi]
  rw [phaseTwist_apply, h, map_smul, phaseIsometry_symm, phaseIsometry_apply, PiLp.smul_apply,
    smul_smul, ← Complex.exp_add]
  congr 2
  simp
  ring

/-- Two changes of the phases are one with the sums of the functionals. -/
theorem phaseTwist_phaseTwist (ψ' : D' → StrongDual ℝ P) (ψ : D → StrongDual ℝ P) :
    phaseTwist ψ' ψ (phaseTwist φ' φ s) = phaseTwist (φ' + ψ') (φ + ψ) s := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp only [phaseTwist_apply, phaseIsometry_symm, phaseIsometry_phaseIsometry, neg_add_rev]

@[simp]
theorem phaseTwist_zero : phaseTwist (0 : D' → StrongDual ℝ P) (0 : D → StrongDual ℝ P) s = s := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply, phaseIsometry_symm]

/-- The change of the phases with the opposite functionals is the inverse one. -/
theorem phaseTwist_neg_phaseTwist : phaseTwist (-φ') (-φ) (phaseTwist φ' φ s) = s := by
  rw [phaseTwist_phaseTwist, add_neg_cancel, add_neg_cancel, phaseTwist_zero]

/-- The change of the phases does not change the norm. -/
@[simp]
theorem norm_phaseTwist : ‖phaseTwist φ' φ s p‖ = ‖s p‖ := by
  rw [phaseTwist, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
  exact LinearIsometry.norm_toContinuousLinearMap_comp
    (phaseIsometry W φ' p).symm.toLinearIsometry

/-- **The change of the phases respects composites.** -/
theorem phaseTwist_comp (t : P → PiLp 2 (fun _ : D' ↦ W) →L[ℂ] PiLp 2 fun _ : D'' ↦ U) :
    phaseTwist φ'' φ (fun p ↦ t p ∘L s p) =
      fun p ↦ phaseTwist φ'' φ' t p ∘L phaseTwist φ' φ s p := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply]

theorem phaseTwist_add (t : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :
    phaseTwist φ' φ (fun p ↦ s p + t p) = fun p ↦ phaseTwist φ' φ s p + phaseTwist φ' φ t p := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply]

theorem phaseTwist_sub (t : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :
    phaseTwist φ' φ (fun p ↦ s p - t p) = fun p ↦ phaseTwist φ' φ s p - phaseTwist φ' φ t p := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply]

theorem phaseTwist_const_smul (c : ℂ) (s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :
    phaseTwist φ' φ (fun p ↦ c • s p) = fun p ↦ c • phaseTwist φ' φ s p := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply]

theorem phaseTwist_id :
    phaseTwist φ φ (fun _ ↦ .id ℂ (PiLp 2 fun _ : D ↦ V)) = fun _ ↦ .id ℂ _ := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
  simp [phaseTwist_apply]

/-- **A change of the phases keeps the lower bound of a form.** -/
theorem mul_norm_sq_le_re_inner_phaseTwist (φ : D → StrongDual ℝ P)
    {s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V} {r : ℝ}
    (h : ∀ f, r * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, s p f⟫_ℂ) (f : PiLp 2 fun _ : D ↦ V) :
    r * ‖f‖ ^ 2 ≤ RCLike.re ⟪f, phaseTwist φ φ s p f⟫_ℂ := by
  rw [phaseTwist_apply, ← LinearIsometryEquiv.inner_map_eq_flip,
    ← (phaseIsometry V φ p).norm_map f]
  exact h _

/-- **The change of the phases respects adjoints.** -/
theorem phaseTwist_adjoint [CompleteSpace V] [CompleteSpace W] :
    phaseTwist φ φ' (fun p ↦ (s p).adjoint) = fun p ↦ (phaseTwist φ' φ s p).adjoint := by
  refine funext fun p ↦ (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g f ↦ ?_
  rw [phaseTwist_apply, phaseTwist_apply, ← (phaseIsometry V φ p).inner_map_map,
    LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.adjoint_inner_left,
    ← (phaseIsometry W φ' p).inner_map_map g, LinearIsometryEquiv.apply_symm_apply]

/-- **The change of the phases respects inverses** (`0` where there is none). -/
theorem phaseTwist_ringInverse (s : P → PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V) :
    phaseTwist φ φ (fun p ↦ (s p)⁻¹ʳ) = fun p ↦ (phaseTwist φ φ s p)⁻¹ʳ :=
  funext fun p ↦ map_ringInverse
    ((phaseIsometry V φ p).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv) (s p)

/-- **The change of the phases respects pseudo-inverses.** -/
theorem phaseTwist_pinv [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    phaseTwist φ φ' (fun p ↦ (s p).pinv) = fun p ↦ (phaseTwist φ' φ s p).pinv :=
  funext fun p ↦ ((s p).pinv_comp_linearIsometryEquiv (phaseIsometry V φ p)
    (phaseIsometry W φ' p).symm).symm

/-! ### The comparison of the derivatives -/

theorem DifferentiableAt.phaseTwist (hs : DifferentiableAt ℝ s p) :
    DifferentiableAt ℝ (phaseTwist φ' φ s) p := by
  classical
  have h' := (hasFDerivAt_phaseIsometry (V := W) (-φ') p).differentiableAt
  simp only [← phaseIsometry_symm] at h'
  exact h'.clm_comp_restrictScalars
    (hs.clm_comp_restrictScalars (hasFDerivAt_phaseIsometry φ p).differentiableAt)

/-- **The derivative of the changed family is at most that of the family and
`(sup |φ'| + sup |φ|) ‖s(p)‖`.** -/
theorem norm_fderiv_phaseTwist_apply_le {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hs : DifferentiableAt ℝ s p) (v : P) :
    ‖fderiv ℝ (phaseTwist φ' φ s) p v‖ ≤ ‖fderiv ℝ s p v‖ + (R' + R) * ‖v‖ * ‖s p‖ := by
  classical
  have hU := (hasFDerivAt_phaseIsometry (V := V) φ p).differentiableAt
  have hU' := (hasFDerivAt_phaseIsometry (V := W) (-φ') p).differentiableAt
  have hv := norm_fderiv_phaseIsometry_apply_le (V := V) hR hφ p v
  have hv' := norm_fderiv_phaseIsometry_apply_le (V := W) (φ := -φ') hR' (by simpa using hφ') p v
  have h1 : ‖(phaseIsometry W (-φ') p : PiLp 2 (fun _ : D' ↦ W) →L[ℂ] PiLp 2 fun _ : D' ↦ W)‖ ≤ 1 :=
    (phaseIsometry W (-φ') p).toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 : ‖(phaseIsometry V φ p : PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V)‖ ≤ 1 :=
    (phaseIsometry V φ p).toLinearIsometry.norm_toContinuousLinearMap_le
  have h3 := ContinuousLinearMap.opNorm_comp_linearIsometryEquiv (s p) (phaseIsometry V φ p)
  have h4 := norm_fderiv_clm_comp_restrictScalars_apply_le hs hU v
  have h5 := norm_fderiv_clm_comp_restrictScalars_apply_le hU'
    (hs.clm_comp_restrictScalars hU) v
  have he : _root_.phaseTwist φ' φ s = fun p ↦ (phaseIsometry W (-φ') p :
      PiLp 2 (fun _ : D' ↦ W) →L[ℂ] PiLp 2 fun _ : D' ↦ W) ∘L s p ∘L (phaseIsometry V φ p :
        PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D ↦ V) := by
    simp only [← phaseIsometry_symm]
    rfl
  rw [he]
  calc _ ≤ _ := h5
    _ ≤ 1 * (‖s p‖ * (R * ‖v‖) + ‖fderiv ℝ s p v‖ * 1) + R' * ‖v‖ * ‖s p‖ := by
      rw [h3]
      gcongr
      exact h4.trans (by gcongr)
    _ = _ := by ring

/-- **The derivative of a family is at most that of the changed family and
`(sup |φ'| + sup |φ|) ‖s(p)‖`**, for every choice of the functionals. For the Bloch symbol of an
operator and `φ_d(p) = ⟨p, x_d⟩` the right side has the derivative of the symbol on the periodic
parts of the fields, and the positions `x_d` of the points of the cells are free. -/
theorem norm_fderiv_apply_le_phaseTwist {R R' : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hs : DifferentiableAt ℝ s p) (v : P) :
    ‖fderiv ℝ s p v‖ ≤ ‖fderiv ℝ (phaseTwist φ' φ s) p v‖ + (R' + R) * ‖v‖ * ‖s p‖ := by
  have h := norm_fderiv_phaseTwist_apply_le (φ := -φ) (φ' := -φ') hR hR' (by simpa using hφ)
    (by simpa using hφ') (hs.phaseTwist (φ := φ) (φ' := φ')) v
  rwa [phaseTwist_neg_phaseTwist, norm_phaseTwist] at h

/-- **The derivative of a bounded family from that of the changed family**: the phases, of the sizes
`R` and `R'`, cost `(R' + R) ‖s‖`. -/
theorem HasFDerivBound.of_phaseTwist {R R' M : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R')
    (hφ : ∀ d, ‖φ d‖ ≤ R) (hφ' : ∀ d, ‖φ' d‖ ≤ R') (hn : ‖s p‖ ≤ M)
    (hd : HasFDerivBound (phaseTwist φ' φ s) M p) : HasFDerivBound s ((1 + (R' + R)) * M) p := by
  have hs : DifferentiableAt ℝ s p := by
    have h := hd.differentiableAt.phaseTwist (φ := -φ) (φ' := -φ')
    rwa [phaseTwist_neg_phaseTwist] at h
  have hM := hd.nonneg
  refine ⟨hs, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  refine (norm_fderiv_apply_le_phaseTwist hR hR' hφ hφ' hs v).trans ?_
  exact (add_le_add (hd.norm_fderiv_apply_le v)
    (mul_le_mul_of_nonneg_left hn (by positivity))).trans_eq (by ring)
