module

public import CoreLean.ActivityCond

@[expose] public section

/-! # Matrices with bounds in the operator norm as forms and sources of `ActivityCond`

The operators of `def:fluctuation-activities` are matrices with bounds of their operator norm `‖M‖`; this file gives the
hypotheses of `condI_integral_le` from them.
* `norm_conjM`, `norm_transposeM`: `‖M̄‖ = ‖Mᵀ‖ = ‖M‖`; `norm_reM_le`, `norm_imM_le`: the real and imaginary parts;
* `nsq_mulVec_le`, `nsq_transpose_le`: the bounds `|Pz|² ⩽ k²|z|²`, `|Pᵀz|² ⩽ k²|z|²`;
* `symM M = ½(M + Mᵀ)` with `formAt_symM`: if the real part of the form of `M` is `≥ q` and `‖Im M‖ ≤ η`, then the
  symmetric part satisfies `FormAt q η`. -/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The matrix of the conjugate entries. -/
def conjM (M : Matrix ι ι' ℂ) : Matrix ι ι' ℂ := M.map (starRingEnd ℂ)

omit [Fintype ι] [DecidableEq ι] [DecidableEq ι'] in
lemma conjM_mulVec (M : Matrix ι ι' ℂ) (z : ι' → ℂ) (i : ι) :
    (conjM M *ᵥ z) i = starRingEnd ℂ ((M *ᵥ fun j => starRingEnd ℂ (z j)) i) := by
  simp [conjM, mulVec, dotProduct, map_sum]

lemma norm_conjM_le (M : Matrix ι ι' ℂ) : ‖conjM M‖ ≤ ‖M‖ := by
  rw [l2_opNorm_def (conjM M)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
  have h := l2_opNorm_mulVec M (WithLp.toLp 2 fun j => starRingEnd ℂ (z j))
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    show ‖(conjM M *ᵥ WithLp.ofLp z) i‖ ^ 2 = ‖(M *ᵥ fun j => starRingEnd ℂ (z j)) i‖ ^ 2
    rw [conjM_mulVec, RCLike.norm_conj]
  · congr 1
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp

lemma norm_conjM (M : Matrix ι ι' ℂ) : ‖conjM M‖ = ‖M‖ := by
  refine le_antisymm (norm_conjM_le M) ?_
  have h := norm_conjM_le (conjM M)
  rwa [show conjM (conjM M) = M by ext i j; simp [conjM]] at h

lemma norm_transposeM (M : Matrix ι ι' ℂ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [show Mᵀ = (conjM M)ᴴ by ext i j; simp [conjM], l2_opNorm_conjTranspose, norm_conjM]

/-- The real part as a complex matrix. -/
lemma re_eq (M : Matrix ι ι' ℂ) : (M.map Complex.re).map (Complex.ofRealHom : ℝ →+* ℂ) = (1 / 2 : ℂ) • (M + conjM M) := by
  ext i j
  show ((M i j).re : ℂ) = 1 / 2 * (M i j + starRingEnd ℂ (M i j))
  rw [Complex.add_conj]
  push_cast; ring

/-- The imaginary part as a complex matrix. -/
lemma im_eq (M : Matrix ι ι' ℂ) :
    (M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) = (1 / (2 * Complex.I) : ℂ) • (M - conjM M) := by
  ext i j
  show ((M i j).im : ℂ) = 1 / (2 * Complex.I) * (M i j - starRingEnd ℂ (M i j))
  rw [Complex.sub_conj]
  push_cast
  have := Complex.I_ne_zero
  field_simp

lemma norm_reM_le (M : Matrix ι ι' ℂ) : ‖(M.map Complex.re).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ ‖M‖ := by
  rw [re_eq]
  refine (norm_smul_le _ _).trans ?_
  have h := norm_add_le M (conjM M)
  rw [norm_conjM] at h
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith only [h]

lemma norm_imM_eq (M : Matrix ι ι' ℂ) :
    ‖(M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ 1 / 2 * ‖M - conjM M‖ := by
  rw [im_eq]
  refine (norm_smul_le _ _).trans (le_of_eq ?_)
  congr 1
  simp

lemma norm_imM_le (M : Matrix ι ι' ℂ) : ‖(M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ ‖M‖ := by
  have h := norm_sub_le M (conjM M)
  rw [norm_conjM] at h
  linarith only [h, norm_imM_eq M]

/-- **`|Pz|² ⩽ k²|z|²`** for a real matrix of the norm at most `k`. -/
lemma nsq_mulVec_le (P : Matrix ι ι' ℝ) {k : ℝ} (h : ‖P.map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ k) (z : ι' → ℝ) :
    nsq (P *ᵥ z) ≤ k ^ 2 * nsq z := by
  have hk : 0 ≤ k := (norm_nonneg _).trans h
  have h1 := l2_opNorm_mulVec (P.map (Complex.ofRealHom : ℝ →+* ℂ)) (WithLp.toLp 2 fun j => (z j : ℂ))
  have h2 := h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h3.trans (le_of_eq ?_))
  · show (P *ᵥ z) i ^ 2 = ‖(P.map (Complex.ofRealHom : ℝ →+* ℂ) *ᵥ fun j => (z j : ℂ)) i‖ ^ 2
    have e : (P.map (Complex.ofRealHom : ℝ →+* ℂ) *ᵥ fun j => (z j : ℂ)) i = (((P *ᵥ z) i : ℝ) : ℂ) := by
      simp [mulVec, dotProduct]
    rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · congr 1
    exact Finset.sum_congr rfl fun j _ => by simp

lemma nsq_transpose_le (P : Matrix ι ι' ℝ) {k : ℝ} (h : ‖P.map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ k) (z : ι → ℝ) :
    nsq (Pᵀ *ᵥ z) ≤ k ^ 2 * nsq z :=
  nsq_mulVec_le Pᵀ (by
    rw [show Pᵀ.map (Complex.ofRealHom : ℝ →+* ℂ) = (P.map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ from rfl, norm_transposeM]
    exact h) z

/-- **The symmetric part** of a matrix. -/
def symM (M : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (M + Mᵀ)

omit [DecidableEq ι] [Fintype ι] in
lemma symM_transpose (M : Matrix ι ι ℂ) : (symM M)ᵀ = symM M := by
  rw [symM, transpose_smul, transpose_add, transpose_transpose, add_comm]

omit [DecidableEq ι] in
/-- The symmetric part has the quadratic form of the matrix. -/
lemma qf_symM (M : Matrix ι ι ℂ) (x : ι → ℝ) : qf (symM M) x = qf M x := by
  unfold qf symM
  rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm (cV x) (cV x ᵥ* M),
    ← dotProduct_mulVec, smul_eq_mul]
  ring

/-- **The hypotheses on the form** of `condI_integral_le` for the symmetric part of a matrix. -/
theorem formAt_symM {M : Matrix ι ι ℂ} {q η : ℝ} (hq : 0 < q) (hlow : ∀ x : ι → ℝ, q * nsq x ≤ (qf M x).re)
    (him : ‖(M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ η) : FormAt (symM M) q η := by
  have hlow' : ∀ x, q * nsq x ≤ x ⬝ᵥ (reM (symM M) *ᵥ x) := fun x => by
    rw [← CoreLean.ComplexGauss.re_qf, qf_symM]; exact hlow x
  have hη : 0 ≤ η := (norm_nonneg _).trans him
  refine ⟨⟨symM_transpose M, ?_⟩, hlow', fun x => ?_⟩
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun {x} hx => ?_
    · show (reM (symM M))ᴴ = reM (symM M)
      rw [conjTranspose_eq_transpose_of_trivial, show (reM (symM M))ᵀ = reM (symM M)ᵀ from rfl, symM_transpose]
    · refine lt_of_lt_of_le (mul_pos hq (nsq_pos_of_ne hx)) ?_
      simpa using hlow' x
  · have hn : ‖(imM (symM M)).map (Complex.ofRealHom : ℝ →+* ℂ)‖ ≤ η := by
      have e : (imM (symM M)).map (Complex.ofRealHom : ℝ →+* ℂ) =
          (1 / 2 : ℂ) • ((M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ) +
            ((M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ) := by
        ext i j
        simp only [imM, symM, map_apply, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul,
          Complex.ofRealHom_eq_coe]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul, Complex.add_im]
        push_cast
        ring
      rw [e]
      refine (norm_smul_le _ _).trans ?_
      have h := norm_add_le ((M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ))
        ((M.map Complex.im).map (Complex.ofRealHom : ℝ →+* ℂ))ᵀ
      rw [norm_transposeM] at h
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      linarith only [h, him]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg hη (len_nonneg x), ?_⟩
    rw [mul_pow, len_sq]
    exact nsq_mulVec_le _ hn x

end ComplexGauss
end CoreLean

end
