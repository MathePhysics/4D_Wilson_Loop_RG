module

public import CoreLean.GaussComplex
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.ComplexForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian

@[expose] public section

/-!
# Gaussian measures with a complex form: `lem:complex-gaussian`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:complex-gaussian`) integrates against
`dν_Q = det(Q/2π)^{1/2} e^{-⟨A, QA⟩/2} dA` for a symmetric complex form `Q` with positive definite
real part.  The definitions are coordinate-free, in
`CoreLean/WilsonLoop/ForMathlib/Probability/ComplexGaussian.lean`
(`ProbabilityTheory.complexGaussianIntegral`, `complexGaussianRoot`,
`ContinuousLinearMap.complexInvForm`), for any additive Haar measure `μ` in place of `dA`.  This
file proves the lemma for them, by transport from upstream's matrix version
(`CoreLean.ComplexGauss`, `GaussIntegral.lean`, `GaussComplex.lean`), which is proved, through the
coordinates of a basis (`Module.Basis.complexFormMatrix`, `complexCoords`, `complexFormCoordsL`,
in `CoreLean/WilsonLoop/ForMathlib/LinearAlgebra/Matrix/ComplexForm.lean`).

## Main statements

* The bridge to upstream's matrix forms:
  `ProbabilityTheory.complexGaussianIntegral_eq_integral_coords` (**`ν_Q` in coordinates** is
  upstream's `root(Q_b) ∫ e^{-⟨y, Q_b y⟩/2 - ⟨y, v_b⟩} Φ(b y) dy`, for every basis `b` and every
  additive Haar measure), `complexGaussianRoot_eq_root`,
  `complexGaussianRoot_eq_root_of_orthonormal` (the root is upstream's in orthonormal
  coordinates), `complexInvForm_eq_dotProduct`, `Module.Basis.complexFormMatrix_mem_QSet`,
  `Module.Basis.complexFormMatrix_mem_U0`.
* `lem:complex-gaussian`(i): `complexGaussianIntegral_cexp_neg` (`eq:complex-gaussian`,
  `∫ e^{-⟨A, v⟩} dν_Q = e^{⟨v, Q⁻¹v⟩/2}`) and `complexGaussianIntegral_one` (`ν_Q(E) = 1`);
  `complexGaussianRoot_sq_mul`, `complexGaussianRoot_sq` (the root squares to `det(Q/2π)`);
  `ContinuousLinearMap.isOpen_setOf_isRePosDef`, `differentiableOn_complexGaussianRoot` (the root
  is holomorphic on an open set containing `𝒬`); `complexGaussianRoot_ne_zero`,
  `complexGaussianRoot_unique` (it is the continuous root positive at the real `Q`, with
  `complexGaussianRoot_pos_of_real` of the ForMathlib file).  The
  invertibility of `Q` is `ContinuousLinearMap.isInvertible_complexDualMap`.
* `lem:complex-gaussian`(ii): `integrable_cexp_neg_half_sub_smul`,
  `ComplexGaussianIntegrable.of_norm_le` and `complexGaussian_bound`
  (`eq:complex-gaussian-bound`).
* `lem:complex-gaussian`(iii): `differentiableAt_complexGaussianIntegral`,
  `differentiableOn_complexGaussianIntegral`, and `DifferentiableOn.complexGaussianIntegral` for
  holomorphic families of forms and functionals.

## Implementation notes

* **The Euclidean structure.**  The space `E` is any finite-dimensional real normed space with an
  additive Haar measure.  The Core's Euclidean norm enters (ii) and (iii) only through the bound
  `e^{α‖A‖²/2}` of `Φ` and the condition `Re Q - α ≥ q`; there `‖A‖²` is `Σᵢ (b.equivFun A)ᵢ²` for
  a basis `b`, and the determinants and inverses of the bound are those of the matrices in `b`.
  The basis is the one of any orthonormal coordinates: on a Euclidean space an orthonormal basis
  (`OrthonormalBasis.toBasis_equivFun_dotProduct_self`); on the functions `T → 𝔤` of a set of
  bonds, with the sup norm and the separate pairing `Σ_b tr A(b)A'(b)`
  (`CoreLean.WilsonLoop.fluctPairing`), the basis `Module.Basis.ofEquivFun φ` of any orthonormal
  coordinates `φ` (`CoreLean.WilsonLoop.IsOrthonormalCoords φ`, for instance
  `CoreLean.WilsonLoop.piOrthonormalCoords`).
* **Upstream's proofs.**  A Mathlib version would need upstream's computation of the matrix
  integrals (`CoreLean.ComplexGauss.complex_gaussian`, `complex_gaussian_bound`,
  `complex_gaussian_holomorphic`, `root_holo`) ported; the transport here would then be unchanged.
* **Completeness.**  Upstream assumes the values of `Φ` in a complete space, where the Core says a
  finite-dimensional one; completeness is the weaker hypothesis.
* **Openness in (iii).**  The Core asks for an open set `𝒬' ⊆ 𝒬`; holomorphy is proved here at
  every form `Q₀` with `Re Q₀ - α ≥ q > 0`, in a neighbourhood of `Q₀` in all the forms, so that no
  openness is needed.

## References

* Core, `lem:complex-gaussian`, `eq:complex-gaussian`, `eq:complex-gaussian-bound`.
-/

open MeasureTheory Complex Matrix CoreLean.ComplexGauss

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-! ### Coordinates -/

namespace Module.Basis

variable (b : Module.Basis ι ℝ E)

variable [Fintype ι]

/-- In coordinates `⟨A, QA⟩` is upstream's `qf`. -/
theorem qf_complexFormMatrix (Q : E →L[ℝ] E →L[ℝ] ℂ) (y : ι → ℝ) :
    qf (b.complexFormMatrix Q) y = Q (b.equivFun.symm y) (b.equivFun.symm y) := by
  simp only [qf, dotProduct, mulVec, equivFun_symm_apply, map_sum, map_smul,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    complexFormMatrix_apply, Complex.real_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- In coordinates `⟨A, v⟩` is the dot product. -/
theorem dotProduct_complexCoords (v : E →L[ℝ] ℂ) (y : ι → ℝ) :
    cV y ⬝ᵥ b.complexCoords v = v (b.equivFun.symm y) := by
  simp [dotProduct, equivFun_symm_apply, map_sum, Complex.real_smul]

/-- The Gaussian integrand in coordinates. -/
theorem cexp_complexFormMatrix (Q : E →L[ℝ] E →L[ℝ] ℂ) (v : E →L[ℝ] ℂ) (y : ι → ℝ) :
    cexp (-(1 / 2) * qf (b.complexFormMatrix Q) y - cV y ⬝ᵥ b.complexCoords v) =
      cexp (-Q (b.equivFun.symm y) (b.equivFun.symm y) / 2) * cexp (-v (b.equivFun.symm y)) := by
  rw [qf_complexFormMatrix, dotProduct_complexCoords, ← Complex.exp_add]
  ring_nf

omit [Fintype ι] in
/-- **A form of `𝒬` has its matrix in upstream's `QSet`.** -/
theorem complexFormMatrix_mem_QSet [Finite ι] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ ProbabilityTheory.complexGaussianForms E) : b.complexFormMatrix Q ∈ QSet := by
  classical
  have := Fintype.ofFinite ι
  have hsymm : (b.complexFormMatrix Q)ᵀ = b.complexFormMatrix Q := by
    ext i j
    exact hQ.1 _ _
  refine ⟨hsymm, Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm ?_) fun y hy ↦ ?_⟩
  · rw [← reM_transpose, hsymm]
  · rw [star_trivial, ← re_qf, qf_complexFormMatrix]
    exact hQ.2 _ ((LinearEquiv.map_ne_zero_iff _).2 hy)

/-- The matrix of a form whose real part is positive definite is in upstream's `U₀`. -/
theorem complexFormMatrix_mem_U0 {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsRePosDef) :
    (b.complexFormMatrix Q : ι → ι → ℂ) ∈ U0 := by
  classical
  set M : ι → ι → ℂ := b.complexFormMatrix Q
  have hT : (symP M)ᵀ = symP M := by
    unfold symP
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hS : symP M ∈ QSet := by
    refine ⟨hT, Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_of_symm (by rw [← reM_transpose, hT])) fun y hy ↦ ?_⟩
    rw [star_trivial, ← re_qf, qf_symP]
    exact (b.qf_complexFormMatrix Q y).symm ▸ hQ _ ((LinearEquiv.map_ne_zero_iff _).2 hy)
  obtain ⟨q, hq, h⟩ := QSet_sub_U0 hS
  exact ⟨q, hq, fun y ↦ (h y).trans_eq (by rw [← qf_symP]; rfl)⟩

end Module.Basis

namespace ContinuousLinearMap

/-- **The forms whose real part is positive definite form an open set**; so `𝒬` is open in the
symmetric forms (`lem:complex-gaussian`(i)). -/
theorem isOpen_setOf_isRePosDef [FiniteDimensional ℝ E] :
    IsOpen {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsRePosDef} := by
  classical
  set b := Module.finBasis ℝ E
  convert isOpen_U0.preimage b.complexFormMatrixL.continuous using 1
  ext Q
  refine ⟨b.complexFormMatrix_mem_U0, fun ⟨q, hq, h⟩ x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff b.equivFun).2 hx)
  have hi' : b.equivFun x i ≠ 0 := hi
  have hn : 0 < nsq (b.equivFun x) :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, by positivity⟩
  have := (h (b.equivFun x)).trans_eq (congrArg Complex.re
    ((b.qf_complexFormMatrix Q _).trans (by rw [LinearEquiv.symm_apply_apply])))
  nlinarith

end ContinuousLinearMap

namespace ProbabilityTheory

/-! ### The bridge to upstream's matrix forms -/

section Bridge

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι] (b : Module.Basis ι ℝ E)

/-- **The root in coordinates**: `(∫ e^{-Q/2} dμ)⁻¹ = μ(P_b)⁻¹ root(Q_b)`, `P_b` the
parallelepiped of `b`. -/
theorem complexGaussianRoot_eq_root (Q : E →L[ℝ] E →L[ℝ] ℂ) :
    complexGaussianRoot μ Q = (μ.real (parallelepiped b) : ℂ)⁻¹ * root (b.complexFormMatrix Q) := by
  have h := b.cexp_complexFormMatrix Q 0
  simp only [zero_apply, neg_zero, Complex.exp_zero, mul_one] at h
  rw [complexGaussianRoot, root, Zv, b.integral_eq_smul_integral_equivFun_symm μ,
    Complex.real_smul, mul_inv]
  congr 3
  funext y
  rw [← h, show b.complexCoords 0 = 0 from rfl]

/-- **`ν_Q` in coordinates**, the bridge to upstream's matrix forms: for every basis `b`,
`∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A) = root(Q_b) ∫ e^{-⟨y, Q_b y⟩/2 - ⟨y, v_b⟩} Φ(b y) dy`, the integral of
`CoreLean.ComplexGauss.complex_gaussian_bound`. -/
theorem complexGaussianIntegral_eq_integral_coords (Q : E →L[ℝ] E →L[ℝ] ℂ) (v : E →L[ℝ] ℂ)
    (Φ : E → F) :
    complexGaussianIntegral μ Q (fun x ↦ cexp (-v x) • Φ x) =
      ∫ y, (root (b.complexFormMatrix Q) *
        cexp (-(1 / 2) * qf (b.complexFormMatrix Q) y - cV y ⬝ᵥ b.complexCoords v)) •
          Φ (b.equivFun.symm y) := by
  have hs := (b.measureReal_parallelepiped_pos μ).ne'
  simp_rw [complexGaussianIntegral, complexGaussianRoot_eq_root μ b, smul_smul,
    b.integral_eq_smul_integral_equivFun_symm μ, b.cexp_complexFormMatrix, mul_smul,
    integral_smul, ← Complex.coe_smul, smul_smul, ← mul_assoc]
  rw [mul_comm _ (root _), mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hs), mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The inverse form in coordinates**: `⟨v, Q⁻¹ v⟩ = v_b ⬝ Q_b⁻¹ v_b` for `Q ∈ 𝒬`. -/
theorem complexInvForm_eq_dotProduct [FiniteDimensional ℝ E] [DecidableEq ι]
    {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E) (v : E →L[ℝ] ℂ) :
    Q.complexInvForm v =
      b.complexCoords v ⬝ᵥ ((b.complexFormMatrix Q)⁻¹ *ᵥ b.complexCoords v) := by
  set w := (b.complexFormMatrix Q)⁻¹ *ᵥ b.complexCoords v
  have hdet : IsUnit (b.complexFormMatrix Q).det :=
    isUnit_iff_ne_zero.2 (det_ne_zero (b.complexFormMatrix_mem_QSet hQ))
  have hw : ∀ i, ∑ j, Q (b i) (b j) * w j = v (b i) := fun i ↦ by
    have := congrFun (mulVec_mulVec (b.complexCoords v) (b.complexFormMatrix Q)
      (b.complexFormMatrix Q)⁻¹) i
    rw [mul_nonsing_inv _ hdet, one_mulVec] at this
    simpa [w, mulVec, dotProduct] using this
  have hre : ∀ (f : E →L[ℝ] ℂ) (z : ι → ℂ), f (b.equivFun.symm fun j ↦ (z j).re) +
      I * f (b.equivFun.symm fun j ↦ (z j).im) = ∑ j, f (b j) * z j := fun f z ↦ by
    simp only [Module.Basis.equivFun_symm_apply, map_sum, map_smul, Complex.real_smul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_rhs => rw [← Complex.re_add_im (z j)]
    ring
  rw [ContinuousLinearMap.complexInvForm_eq hQ.1 hQ.2 (w := (b.equivFun.symm fun j ↦ (w j).re,
    b.equivFun.symm fun j ↦ (w j).im)), hre]
  · rfl
  · refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
    simpa only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.complexDualMap_apply] using
      (hre (Q (b i)) w).trans (hw i)

end Bridge

/-! ### `lem:complex-gaussian`(i) -/

section Identity

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **`eq:complex-gaussian`** (`lem:complex-gaussian`(i)): for `Q ∈ 𝒬` and every complex functional
`v = ⟨·, v⟩`, `∫ e^{-⟨A, v⟩} dν_Q(A) = e^{⟨v, Q⁻¹ v⟩/2}`. -/
theorem complexGaussianIntegral_cexp_neg {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (v : E →L[ℝ] ℂ) :
    complexGaussianIntegral μ Q (fun x ↦ cexp (-v x)) = cexp (Q.complexInvForm v / 2) := by
  set b := Module.finBasis ℝ E
  have h := complexGaussianIntegral_eq_integral_coords μ b Q v (fun _ ↦ (1 : ℂ))
  simp only [smul_eq_mul, mul_one] at h
  rw [h, integral_const_mul]
  refine (complex_gaussian (b.complexFormMatrix_mem_QSet hQ) _).trans ?_
  rw [complexInvForm_eq_dotProduct b hQ]
  ring_nf

/-- **`ν_Q(E) = 1`** (`lem:complex-gaussian`(i)), `eq:complex-gaussian` at `v = 0`. -/
theorem complexGaussianIntegral_one {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E) :
    complexGaussianIntegral μ Q (fun _ ↦ (1 : ℂ)) = 1 := by
  simpa using complexGaussianIntegral_cexp_neg μ hQ 0

omit [FiniteDimensional ℝ E] in
/-- **The square of the root** (`lem:complex-gaussian`): `root(Q)² μ(P_b)² = det(Q_b/2π)` for every
basis `b`, `P_b` its parallelepiped. -/
theorem complexGaussianRoot_sq_mul [Fintype ι] [DecidableEq ι] {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) (b : Module.Basis ι ℝ E) :
    complexGaussianRoot μ Q ^ 2 * (μ.real (parallelepiped b) : ℂ) ^ 2 =
      ((2 * Real.pi : ℂ)⁻¹ • b.complexFormMatrix Q).det := by
  have hs : (μ.real (parallelepiped b) : ℂ) ≠ 0 := by
    exact_mod_cast (b.measureReal_parallelepiped_pos μ).ne'
  rw [complexGaussianRoot_eq_root μ b, mul_pow, inv_pow,
    root_sq (b.complexFormMatrix_mem_QSet hQ), mul_comm, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hs), one_mul]

/-- The root does not vanish where the real part of the form is positive definite. -/
theorem complexGaussianRoot_ne_zero {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q.IsRePosDef) :
    complexGaussianRoot μ Q ≠ 0 := by
  classical
  set b := Module.finBasis ℝ E
  rw [complexGaussianRoot_eq_root μ b]
  exact mul_ne_zero (inv_ne_zero (by exact_mod_cast (b.measureReal_parallelepiped_pos μ).ne'))
    (inv_ne_zero ((Z_holo (ι := Fin _)).2 _ (b.complexFormMatrix_mem_U0 hQ)))

/-- **The root is holomorphic** (`lem:complex-gaussian`(i)) on the open set of the forms whose real
part is positive definite, which contains `𝒬`. -/
theorem differentiableOn_complexGaussianRoot :
    DifferentiableOn ℂ (complexGaussianRoot μ) {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsRePosDef} := by
  classical
  set b := Module.finBasis ℝ E
  have hL : Set.MapsTo b.complexFormMatrixL {Q : E →L[ℝ] E →L[ℝ] ℂ | Q.IsRePosDef} U0 :=
    fun _ hQ ↦ b.complexFormMatrix_mem_U0 hQ
  have h := (root_holo (ι := Fin (Module.finrank ℝ E))).comp b.complexFormMatrixL.differentiableOn
    hL
  refine (h.const_mul (μ.real (parallelepiped b) : ℂ)⁻¹).congr fun Q _ ↦ ?_
  exact complexGaussianRoot_eq_root μ b Q

/-- **The root is the continuous root of `det(Q/2π)` on `𝒬` which is positive at the real `Q`**
(`lem:complex-gaussian`, the Core's definition of `det(Q/2π)^{1/2}`): a function `r` continuous on
`𝒬` with `r(Q)² = det(Q/2π)` (`complexGaussianRoot_sq`) which is positive at the real forms of `𝒬`,
the complex forms `M^c` of the positive definite quadratic forms `M`, is `complexGaussianRoot`.
`𝒬` is convex, hence connected, and both are continuous roots of the same function without zeros
(`IsPreconnected.eq_of_sq_eq`; upstream's `CoreLean.ComplexGauss.root_unique` is the same argument
for matrices). -/
theorem complexGaussianRoot_unique {r : (E →L[ℝ] E →L[ℝ] ℂ) → ℂ}
    (hr : ContinuousOn r (complexGaussianForms E))
    (hsq : ∀ Q ∈ complexGaussianForms E, r Q ^ 2 = complexGaussianRoot μ Q ^ 2)
    (hpos : ∀ M : QuadraticForm ℝ E, M.PosDef → ∃ s : ℝ, 0 < s ∧ r M.complexForm = s) :
    Set.EqOn r (complexGaussianRoot μ) (complexGaussianForms E) := by
  obtain ⟨M, hM⟩ := QuadraticForm.exists_posDef (K := ℝ) (V := E)
  refine convex_complexGaussianForms.isPreconnected.eq_of_sq_eq hr
    ((differentiableOn_complexGaussianRoot μ).continuousOn.mono fun Q hQ ↦ hQ.2)
    (fun Q hQ ↦ hsq Q hQ) (fun hQ ↦ complexGaussianRoot_ne_zero μ hQ.2)
    hM.complexForm_mem_complexGaussianForms ?_
  obtain ⟨s, hs, hrs⟩ := hpos M hM
  obtain ⟨s', hs', hrs'⟩ := complexGaussianRoot_pos_of_real μ hM M.complexForm_apply_self
  have h := hsq _ hM.complexForm_mem_complexGaussianForms
  rw [hrs, hrs'] at h ⊢
  exact congrArg _ ((sq_eq_sq₀ hs.le hs'.le).1 (by exact_mod_cast h))

end Identity

/-! ### `lem:complex-gaussian`(ii) and (iii) -/

section Bound

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)

omit [Fintype ι] [DecidableEq ι] in
/-- Upstream's `nsq y` is `y ⬝ y`. -/
private theorem nsq_eq_dotProduct [Fintype ι] (y : ι → ℝ) : nsq y = y ⬝ᵥ y := by
  simp [nsq, dotProduct, sq]

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `Re Q - α` is positive definite for the norm `Σᵢ (b.equivFun A)ᵢ²`, so is the matrix
`Re Q_b - α`. -/
theorem _root_.Module.Basis.posDef_reM_complexFormMatrix_sub {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) {α : ℝ}
    (hM : ∀ x ≠ 0, α * (b.equivFun x ⬝ᵥ b.equivFun x) < (Q x x).re) :
    (reM (b.complexFormMatrix Q) - α • 1).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm ?_) fun y hy ↦ ?_
  · rw [transpose_sub, transpose_smul, transpose_one, ← reM_transpose,
      (b.complexFormMatrix_mem_QSet hQ).1]
  · have h := hM _ ((LinearEquiv.map_ne_zero_iff b.equivFun.symm).2 hy)
    rw [LinearEquiv.apply_symm_apply, ← b.qf_complexFormMatrix, re_qf] at h
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linarith

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℂ F] [CompleteSpace F] [DecidableEq ι] in
/-- The bound of `Φ` in coordinates, in upstream's form. -/
private theorem norm_comp_equivFun_symm_le {Φ : E → F} {α W : ℝ}
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2)) (y : ι → ℝ) :
    ‖Φ (b.equivFun.symm y)‖ ≤ W * Real.exp (1 / 2 * α * nsq y) :=
  (hΦ _).trans_eq (by rw [LinearEquiv.apply_symm_apply, nsq_eq_dotProduct]; ring_nf)

omit [DecidableEq ι] in
/-- **The integrand of `eq:complex-gaussian-bound` is integrable** (`lem:complex-gaussian`(ii)):
for `Q ∈ 𝒬`, `α` with `Re Q - α` positive definite and `Φ` with `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`,
`e^{-⟨A, QA⟩/2 - ⟨A, v⟩} Φ(A)` is integrable.  The norm is `‖A‖² = Σᵢ (b.equivFun A)ᵢ²` for a
basis `b`, as in `complexGaussian_bound`. -/
theorem integrable_cexp_neg_half_sub_smul {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) {α W : ℝ}
    (hM : ∀ x ≠ 0, α * (b.equivFun x ⬝ᵥ b.equivFun x) < (Q x x).re) {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2)) (v : E →L[ℝ] ℂ) :
    Integrable (fun x ↦ cexp (-Q x x / 2 - v x) • Φ x) μ := by
  classical
  refine (b.integrable_iff_integrable_equivFun_symm μ).2 ?_
  have hr : root (b.complexFormMatrix Q) ≠ 0 :=
    inv_ne_zero (Zv_zero_ne (b.complexFormMatrix_mem_QSet hQ))
  refine (((complex_gaussian_bound (b.complexFormMatrix_mem_QSet hQ)
    (b.posDef_reM_complexFormMatrix_sub hQ hM) _
    ((b.aestronglyMeasurable_iff_equivFun_symm μ).1 hΦm) (norm_comp_equivFun_symm_le b hΦ)
    (b.complexCoords v)).1).smul (root (b.complexFormMatrix Q))⁻¹).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Pi.smul_apply, smul_smul, ← mul_assoc, inv_mul_cancel₀ hr, one_mul,
    b.cexp_complexFormMatrix, ← Complex.exp_add, ← sub_eq_add_neg]

omit [DecidableEq ι] in
/-- **Gaussian-bounded integrands are integrable against `ν_Q`** (`lem:complex-gaussian`(ii)), for
the predicate `ComplexGaussianIntegrable`: for `Q ∈ 𝒬`, `α` with `Re Q - α` positive definite and
`Φ` with `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, `e^{-⟨·, v⟩} Φ` is integrable against `ν_Q`
(`integrable_cexp_neg_half_sub_smul`). -/
theorem ComplexGaussianIntegrable.of_norm_le {Q : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms E) {α W : ℝ}
    (hM : ∀ x ≠ 0, α * (b.equivFun x ⬝ᵥ b.equivFun x) < (Q x x).re) {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2)) (v : E →L[ℝ] ℂ) :
    ComplexGaussianIntegrable μ Q (fun x ↦ cexp (-v x) • Φ x) :=
  complexGaussianIntegrable_cexp_smul_iff.2 (integrable_cexp_neg_half_sub_smul μ b hQ hM hΦm hΦ v)

/-- **`eq:complex-gaussian-bound`** (`lem:complex-gaussian`(ii)): for `Q ∈ 𝒬`, `α` with
`Re Q - α` positive definite and `Φ` with `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`,
`‖∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A)‖` is at most
`W |det Q|^{1/2} det(Re Q - α)^{-1/2} e^{⟨Re v, (Re Q - α)⁻¹ Re v⟩/2}`.
The Euclidean norm is `‖A‖² = Σᵢ (b.equivFun A)ᵢ²` for the basis `b` of any orthonormal
coordinates, and the determinants and the inverse are those of the matrices in `b`: on a Euclidean
space `b` is an orthonormal basis (`OrthonormalBasis.toBasis_equivFun_dotProduct_self`); on the
functions `T → 𝔤`, with the sup norm and the pairing `CoreLean.WilsonLoop.fluctPairing`, it is
`Module.Basis.ofEquivFun φ` for orthonormal coordinates `φ`
(`CoreLean.WilsonLoop.IsOrthonormalCoords φ`, e.g. `CoreLean.WilsonLoop.piOrthonormalCoords`). -/
theorem complexGaussian_bound {Q : E →L[ℝ] E →L[ℝ] ℂ} (hQ : Q ∈ complexGaussianForms E)
    {α W : ℝ} (hM : ∀ x ≠ 0, α * (b.equivFun x ⬝ᵥ b.equivFun x) < (Q x x).re) {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2)) (v : E →L[ℝ] ℂ) :
    ‖complexGaussianIntegral μ Q (fun x ↦ cexp (-v x) • Φ x)‖ ≤
      W * (√‖(b.complexFormMatrix Q).det‖ / √(reM (b.complexFormMatrix Q) - α • 1).det) *
        Real.exp (1 / 2 * (reV (b.complexCoords v) ⬝ᵥ
          ((reM (b.complexFormMatrix Q) - α • 1)⁻¹ *ᵥ reV (b.complexCoords v)))) := by
  rw [complexGaussianIntegral_eq_integral_coords μ b]
  exact (complex_gaussian_bound (b.complexFormMatrix_mem_QSet hQ)
    (b.posDef_reM_complexFormMatrix_sub hQ hM) _
    ((b.aestronglyMeasurable_iff_equivFun_symm μ).1 hΦm) (norm_comp_equivFun_symm_le b hΦ)
    (b.complexCoords v)).2

omit [MeasurableSpace E] [BorelSpace E] in
/-- `⟨y, (M - α)y⟩ = ⟨y, My⟩ - α|y|²` for upstream's `qf`. -/
private theorem qf_sub_smul_one (M : ι → ι → ℂ) (α : ℝ) (y : ι → ℝ) :
    qf (Matrix.of (M - fun i j ↦ (α : ℂ) * (1 : Matrix ι ι ℂ) i j)) y =
      qf (Matrix.of M) y - ((α * nsq y : ℝ) : ℂ) := by
  rw [← qf_sub]
  congr 1
  simp only [qf, nsq, dotProduct, mulVec, of_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj]) (by simp)]
  simp only [cV, Matrix.one_apply_eq]
  push_cast
  ring

omit [DecidableEq ι] in
/-- **Holomorphy in `(Q, v)`** (`lem:complex-gaussian`(iii)), at a point: if `Re Q₀ - α ≥ q > 0`,
`α ≥ 0`, and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, then `(Q, v) ↦ ∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A)` is holomorphic
near `(Q₀, v₀)`, for every `v₀`.  As in `complexGaussian_bound`, `‖A‖² = Σᵢ (b.equivFun A)ᵢ²` for
the basis `b` of any orthonormal coordinates.  The forms near `Q₀` need not be symmetric. -/
theorem differentiableAt_complexGaussianIntegral {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ) {W α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2))
    {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} (hQ₀ : ∀ x, (α + q) * (b.equivFun x ⬝ᵥ b.equivFun x) ≤ (Q₀ x x).re)
    (v₀ : E →L[ℝ] ℂ) :
    DifferentiableAt ℂ (fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦
      complexGaussianIntegral μ p.1 (fun x ↦ cexp (-p.2 x) • Φ x)) (Q₀, v₀) := by
  classical
  set Φ' := fun y : ι → ℝ ↦ Φ (b.equivFun.symm y)
  have hΦ' : ∀ y, ‖Φ' y‖ ≤ W * Real.exp (1 / 2 * α * nsq y) := norm_comp_equivFun_symm_le b hΦ
  set D : ι → ι → ℂ := fun i j ↦ (α : ℂ) * (1 : Matrix ι ι ℂ) i j
  set M₀ : ι → ι → ℂ := b.complexFormMatrix Q₀
  -- near the matrix of `Q₀` the bound holds with `q / 2`
  have h0 : ∀ y, q * nsq y ≤ (qf (Matrix.of (M₀ - D)) y).re := fun y ↦ by
    have h := hQ₀ (b.equivFun.symm y)
    rw [LinearEquiv.apply_symm_apply, ← nsq_eq_dotProduct, ← b.qf_complexFormMatrix] at h
    rw [qf_sub_smul_one, Complex.sub_re, Complex.ofReal_re]
    change _ ≤ (qf (b.complexFormMatrix Q₀) y).re - _
    linarith
  have hball : ∀ M ∈ Metric.ball M₀ (q / (2 * (Fintype.card ι + 1))), ∀ y,
      (qf (Matrix.of M) y).re - α * nsq y ≥ q / 2 * nsq y := fun M hM y ↦ by
    have h := lower_near hq h0 (Q := M - D) (by rwa [dist_sub_right]) y
    rwa [qf_sub_smul_one, Complex.sub_re, Complex.ofReal_re] at h
  have hg := complex_gaussian_holomorphic Φ' ((b.aestronglyMeasurable_iff_equivFun_symm μ).1
    hΦm) hα (half_pos hq) hΦ' Metric.isOpen_ball hball
  have hgat := hg.differentiableAt ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds
    (x := b.complexFormCoordsL (Q₀, v₀)) ⟨Metric.mem_ball_self (by positivity), trivial⟩)
  refine (hgat.comp _ b.complexFormCoordsL.differentiableAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  exact complexGaussianIntegral_eq_integral_coords μ b p.1 p.2 Φ

omit [DecidableEq ι] in
/-- **Holomorphy in `(Q, v)`** (`lem:complex-gaussian`(iii)): if `Re Q - α ≥ q > 0` on a set `U` of
forms (open in the Core; not needed here), `α ≥ 0`, and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, then
`∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A)` is a holomorphic function of `(Q, v) ∈ U × E^c`.  The norm is as in
`complexGaussian_bound`. -/
theorem differentiableOn_complexGaussianIntegral {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ) {W α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2))
    {U : Set (E →L[ℝ] E →L[ℝ] ℂ)}
    (hUq : ∀ Q ∈ U, ∀ x, (α + q) * (b.equivFun x ⬝ᵥ b.equivFun x) ≤ (Q x x).re) :
    DifferentiableOn ℂ (fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦
      complexGaussianIntegral μ p.1 (fun x ↦ cexp (-p.2 x) • Φ x)) (U ×ˢ Set.univ) :=
  fun p hp ↦ (differentiableAt_complexGaussianIntegral μ b hΦm hα hq hΦ (hUq p.1 hp.1)
    p.2).differentiableWithinAt

omit [DecidableEq ι] in
/-- **Holomorphy along holomorphic families** (`lem:complex-gaussian`(iii), as
`def:fluctuation-activities`(iv) uses it): for forms `Q(s)` and functionals `v(s)` holomorphic in a
parameter `s` on a set `S`, with `Re Q(s) - α ≥ q > 0`, the integral
`∫ e^{-⟨A, v(s)⟩} Φ(A) dν_{Q(s)}(A)` is holomorphic on `S`.  The norm is as in
`complexGaussian_bound`. -/
theorem _root_.DifferentiableOn.complexGaussianIntegral {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℂ P] {S : Set P} {Q : P → E →L[ℝ] E →L[ℝ] ℂ} {v : P → E →L[ℝ] ℂ}
    (hQd : DifferentiableOn ℂ Q S) (hvd : DifferentiableOn ℂ v S) {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ) {W α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2))
    (hQS : ∀ s ∈ S, ∀ x, (α + q) * (b.equivFun x ⬝ᵥ b.equivFun x) ≤ (Q s x x).re) :
    DifferentiableOn ℂ
      (fun s ↦ complexGaussianIntegral μ (Q s) (fun x ↦ cexp (-v s x) • Φ x)) S :=
  fun s hs ↦ by
    -- elaborated without the expected type, whose unification with the composite times out
    have h := (differentiableAt_complexGaussianIntegral μ b hΦm hα hq hΦ (hQS s hs)
      (v s)).comp_differentiableWithinAt s ((hQd s hs).prodMk (hvd s hs))
    exact h

end Bound

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The root is upstream's root in orthonormal coordinates**: on a Euclidean space with its
Lebesgue measure, `complexGaussianRoot volume Q = root(Q_b)` for every orthonormal basis `b`. -/
theorem complexGaussianRoot_eq_root_of_orthonormal [Fintype ι] (Q : V →L[ℝ] V →L[ℝ] ℂ)
    (b : OrthonormalBasis ι ℝ V) :
    complexGaussianRoot volume Q = root (b.toBasis.complexFormMatrix Q) := by
  rw [complexGaussianRoot_eq_root volume b.toBasis, OrthonormalBasis.coe_toBasis, measureReal_def,
    b.volume_parallelepiped]
  simp

/-- **The root squares to `det(Q/2π)`** (`lem:complex-gaussian`) on a Euclidean space with its
Lebesgue measure, the determinant taken in any orthonormal basis. -/
theorem complexGaussianRoot_sq [Fintype ι] [DecidableEq ι] {Q : V →L[ℝ] V →L[ℝ] ℂ}
    (hQ : Q ∈ complexGaussianForms V) (b : OrthonormalBasis ι ℝ V) :
    complexGaussianRoot volume Q ^ 2 =
      ((2 * Real.pi : ℂ)⁻¹ • b.toBasis.complexFormMatrix Q).det := by
  rw [complexGaussianRoot_eq_root_of_orthonormal Q b,
    root_sq (b.toBasis.complexFormMatrix_mem_QSet hQ)]

end Euclidean

end ProbabilityTheory
