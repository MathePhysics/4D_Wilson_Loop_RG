module

public import CoreLean.KernelInverse
public import CoreLean.Schur
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwist

/-!
# Operators with entries which are finite sums of phases

An operator between the `ℓ²` functions on two finite sets `D`, `D'` with values in Hilbert spaces is
given by its entries `K(d', d)`. The symbol of an operator of finite range is a family of this kind
in which every entry is a sum `Σ_r e^{iθ_r(p)} K_r(d', d)` with real linear functionals
`θ_r = θ_{r, d', d}` of the parameter `p` (`phaseSum`). The test of Schur bounds it in terms of the
sums of the norms of the `K_r` over the rows and the columns, and its derivative by the same bound
and the size of the functionals. The change of the phases on the two sets (`phaseTwist`) adds the
functionals: so, if the positions of the points are chosen well, the functionals are small, of the
size of the range of the operator.

## Main definitions

* `PiLp.blockL K`: the operator with the entries `K(d', d)`.
* `phaseSum θ K`: the family with the entries `Σ_r e^{iθ_{r, d', d}(p)} K_r(d', d)`, and
  `phaseSumDeriv θ K p`, its derivative.

## Main statements

* `PiLp.norm_blockL_le`: the test of Schur; `PiLp.blockL_eq_kerApply`: the comparison with the
  operator `kerApply` of a kernel.
* `phaseTwist_phaseSum`: the change of the phases adds the functionals.
* `hasFDerivAt_phaseSum`, `differentiable_phaseSum`, `fderiv_phaseSum_apply`: the derivative.
* `norm_phaseSum_le`, `norm_fderiv_phaseSum_apply_le`: the two bounds.
-/

@[expose] public section

open Finset

noncomputable section

variable {D D' V W : Type*} [Fintype D] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

namespace PiLp

/-- **The operator with the entries `K(d', d)`** between the `ℓ²` functions on two finite sets. -/
def blockL (K : D' → D → V →L[ℂ] W) :
    PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : D' ↦ W).symm : (D' → W) →L[ℂ] _) ∘L
    ContinuousLinearMap.pi fun d' ↦ ∑ d, K d' d ∘L PiLp.proj 2 (fun _ : D ↦ V) d

@[simp]
theorem blockL_apply (K : D' → D → V →L[ℂ] W) (f : PiLp 2 fun _ : D ↦ V) (d' : D') :
    blockL K f d' = ∑ d, K d' d (f d) := by
  simp [blockL, _root_.sum_apply]

/-- Between equal sets `blockL K` is the operator `kerApply K` with the kernel `K`. -/
theorem blockL_eq_kerApply [FiniteDimensional ℂ V] (K : D → D → V →L[ℂ] V) :
    ⇑(blockL K) = CoreLean.kerApply K :=
  funext fun f ↦ PiLp.ext fun d ↦ blockL_apply K f d

/-- **The test of Schur**: `‖K‖ ≤ √(AB)` if the norms of the entries sum to at most `A` over every
row and to at most `B` over every column. -/
theorem norm_blockL_le [Fintype D'] {K : D' → D → V →L[ℂ] W} {A B : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ d', ∑ d, ‖K d' d‖ ≤ A) (hB : ∀ d, ∑ d', ‖K d' d‖ ≤ B) : ‖blockL K‖ ≤ √(A * B) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  have h := CoreLean.Schur.schur (fun _ : D' ↦ 1) (fun _ : D ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ ↦ zero_le_one) K A B hA0 (by simpa using hA) (by simpa using hB) f
  simp only [one_mul, one_smul] at h
  rw [← abs_of_nonneg (norm_nonneg (blockL K f)), ← abs_of_nonneg (norm_nonneg f),
    ← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Real.sqrt_mul' _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by simpa using h)

end PiLp

variable {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R]

/-- **The family of operators with the entries `Σ_r e^{iθ_{r, d', d}(p)} K_r(d', d)`**, with real
linear functionals `θ_{r, d', d}` of the parameter `p`. -/
def phaseSum (θ : R → D' → D → StrongDual ℝ P) (K : R → D' → D → V →L[ℂ] W) (p : P) :
    PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W :=
  PiLp.blockL fun d' d ↦ ∑ r, Complex.exp (Complex.I * θ r d' d p) • K r d' d

variable {θ : R → D' → D → StrongDual ℝ P} {K : R → D' → D → V →L[ℂ] W} {p : P}

theorem phaseSum_apply (f : PiLp 2 fun _ : D ↦ V) (d' : D') :
    phaseSum θ K p f d' =
      ∑ d, ∑ r, Complex.exp (Complex.I * θ r d' d p) • K r d' d (f d) := by
  simp [phaseSum, _root_.sum_apply]

/-- The functionals of the entries which vanish are free. -/
theorem phaseSum_congr {θ' : R → D' → D → StrongDual ℝ P}
    (h : ∀ r d' d, K r d' d ≠ 0 → θ r d' d = θ' r d' d) : phaseSum θ K = phaseSum θ' K := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ PiLp.ext fun d' ↦ ?_
  rw [phaseSum_apply, phaseSum_apply]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hK : K r d' d = 0
  · simp [hK]
  · rw [h r d' d hK]

/-- **The change of the phases adds the functionals.** -/
theorem phaseTwist_phaseSum [Fintype D'] (φ' : D' → StrongDual ℝ P) (φ : D → StrongDual ℝ P) :
    phaseTwist φ' φ (phaseSum θ K) = phaseSum (fun r d' d ↦ θ r d' d + φ d - φ' d') K := by
  refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ PiLp.ext fun d' ↦ ?_
  rw [phaseTwist_apply, phaseIsometry_symm, phaseIsometry_apply, phaseSum_apply, phaseSum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [phaseIsometry_apply, map_smul, smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp
  ring

/-- The operator with the single entry `A` from `d` to `d'`. -/
def singleEntryL [DecidableEq D'] (d' : D') (d : D) (A : V →L[ℂ] W) :
    PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : D' ↦ W).symm : (D' → W) →L[ℂ] _) ∘L
    ContinuousLinearMap.single ℂ (fun _ : D' ↦ W) d' ∘L A ∘L PiLp.proj 2 (fun _ : D ↦ V) d

open scoped Classical in
/-- **The derivative of a sum of phases** at `p`: the entries are multiplied by `iθ_{r, d', d}(v)`
(`phaseSumDeriv_apply`). -/
def phaseSumDeriv [Fintype D'] (θ : R → D' → D → StrongDual ℝ P) (K : R → D' → D → V →L[ℂ] W)
    (p : P) : P →L[ℝ] (PiLp 2 (fun _ : D ↦ V) →L[ℂ] PiLp 2 fun _ : D' ↦ W) :=
  ∑ d', ∑ d, ∑ r, (Complex.exp (Complex.I * θ r d' d p) •
    (Complex.I • Complex.ofRealCLM ∘L θ r d' d)).smulRight (singleEntryL d' d (K r d' d))

theorem phaseSumDeriv_apply [Fintype D'] (v : P) : phaseSumDeriv θ K p v =
    phaseSum θ (fun r d' d ↦ (Complex.I * θ r d' d v) • K r d' d) p := by
  classical
  ext f d'
  simp [phaseSumDeriv, singleEntryL, phaseSum_apply, Pi.single_apply, _root_.sum_apply,
    Finset.sum_apply, smul_smul, mul_assoc]

/-- **A sum of phases is differentiable**, with the derivative `phaseSumDeriv`. -/
theorem hasFDerivAt_phaseSum [Fintype D'] (θ : R → D' → D → StrongDual ℝ P)
    (K : R → D' → D → V →L[ℂ] W) (p : P) :
    HasFDerivAt (phaseSum θ K) (phaseSumDeriv θ K p) p := by
  classical
  refine (HasFDerivAt.fun_sum fun d' _ ↦ HasFDerivAt.fun_sum fun d _ ↦ HasFDerivAt.fun_sum
    fun r _ ↦ (((Complex.ofRealCLM ∘L θ r d' d).hasFDerivAt.const_mul
      Complex.I).cexp).smul_const (singleEntryL d' d (K r d' d))).congr_of_eventuallyEq
        (.of_forall fun p ↦ ?_)
  ext f d'
  simp [singleEntryL, phaseSum_apply, Pi.single_apply, _root_.sum_apply, Finset.sum_apply]

-- The norm of `PiLp` uses `[Fintype D']`, which the linter does not see.
set_option linter.unusedFintypeInType false in
theorem differentiable_phaseSum [Fintype D'] : Differentiable ℝ (phaseSum θ K) := fun p ↦
  (hasFDerivAt_phaseSum θ K p).differentiableAt

-- As for `differentiable_phaseSum`.
set_option linter.unusedFintypeInType false in
theorem fderiv_phaseSum_apply [Fintype D'] (v : P) : fderiv ℝ (phaseSum θ K) p v =
    phaseSum θ (fun r d' d ↦ (Complex.I * θ r d' d v) • K r d' d) p := by
  rw [(hasFDerivAt_phaseSum θ K p).fderiv, phaseSumDeriv_apply]

omit [Fintype D] in
/-- The entries of a sum of phases are bounded by the sums of the norms of the coefficients. -/
theorem norm_sum_exp_smul_le (d' : D') (d : D) :
    ‖∑ r, Complex.exp (Complex.I * θ r d' d p) • K r d' d‖ ≤ ∑ r, ‖K r d' d‖ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

omit [Fintype D] [Fintype R] in
/-- The coefficients of the derivative of a sum of phases (`fderiv_phaseSum_apply`) are bounded by
the size `ρ` of the functionals of the entries which do not vanish. -/
theorem norm_I_mul_smul_le {ρ : ℝ} (hθ : ∀ r d' d, K r d' d ≠ 0 → ‖θ r d' d‖ ≤ ρ)
    (r : R) (d' : D') (d : D) (v : P) :
    ‖(Complex.I * θ r d' d v) • K r d' d‖ ≤ ρ * ‖v‖ * ‖K r d' d‖ := by
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  by_cases hK : K r d' d = 0
  · simp [hK]
  · gcongr
    exact ((θ r d' d).le_opNorm v).trans (by gcongr; exact hθ r d' d hK)

variable [Fintype D'] {A B : ℝ}

/-- **The bound of a sum of phases** by the test of Schur. -/
theorem norm_phaseSum_le (hA0 : 0 ≤ A) (hA : ∀ d', ∑ d, ∑ r, ‖K r d' d‖ ≤ A)
    (hB : ∀ d, ∑ d', ∑ r, ‖K r d' d‖ ≤ B) : ‖phaseSum θ K p‖ ≤ √(A * B) :=
  PiLp.norm_blockL_le hA0
    (fun d' ↦ (sum_le_sum fun d _ ↦ norm_sum_exp_smul_le d' d).trans (hA d'))
    fun d ↦ (sum_le_sum fun d' _ ↦ norm_sum_exp_smul_le d' d).trans (hB d)

/-- **The bound of the derivative of a sum of phases**: `ρ √(AB) ‖v‖`, if the functionals of the
entries which do not vanish have norms at most `ρ`. -/
theorem norm_fderiv_phaseSum_apply_le {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hθ : ∀ r d' d, K r d' d ≠ 0 → ‖θ r d' d‖ ≤ ρ) (hA0 : 0 ≤ A)
    (hA : ∀ d', ∑ d, ∑ r, ‖K r d' d‖ ≤ A) (hB : ∀ d, ∑ d', ∑ r, ‖K r d' d‖ ≤ B) (v : P) :
    ‖fderiv ℝ (phaseSum θ K) p v‖ ≤ ρ * √(A * B) * ‖v‖ := by
  have h (r : R) (d' : D') (d : D) := norm_I_mul_smul_le hθ r d' d v
  have hc : 0 ≤ ρ * ‖v‖ := by positivity
  rw [fderiv_phaseSum_apply]
  refine (norm_phaseSum_le (A := ρ * ‖v‖ * A) (B := ρ * ‖v‖ * B) (by positivity)
    (fun d' ↦ ?_) fun d ↦ ?_).trans_eq ?_
  · refine (sum_le_sum fun d _ ↦ sum_le_sum fun r _ ↦ h r d' d).trans ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hA d') hc
  · refine (sum_le_sum fun d' _ ↦ sum_le_sum fun r _ ↦ h r d' d).trans ?_
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hB d) hc
  · rw [show ρ * ‖v‖ * A * (ρ * ‖v‖ * B) = (ρ * ‖v‖) ^ 2 * (A * B) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
    ring
