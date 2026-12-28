module

public import CoreLean.GaussComplex
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PiL2
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.Holomorphic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.ComplexForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import CoreLean.WilsonLoop.ForMathlib.Probability.ComplexGaussian

/-!
# Gaussian measures with a complex form: `lem:complex-gaussian`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:complex-gaussian`) integrates against
`dν_Q = det(Q/2π)^{1/2} e^{-⟨A, QA⟩/2} dA` for a symmetric complex form `Q` with positive definite
real part.  The definitions are coordinate-free, in
`CoreLean/WilsonLoop/ForMathlib/Probability/ComplexGaussian.lean`
(`ProbabilityTheory.complexGaussianIntegral`, `complexGaussianRoot`,
`ContinuousLinearMap.complexInvForm`), for any additive Haar measure `μ` in place of `dA`.  This
file proves the parts (i) and (iii) of the lemma for them: (i) by transport from upstream's matrix
version (`CoreLean.ComplexGauss`, `GaussIntegral.lean`, `GaussComplex.lean`), which is proved,
through the coordinates of a basis (`Module.Basis.complexFormMatrix`, `complexCoords`, in
`CoreLean/WilsonLoop/ForMathlib/LinearAlgebra/Matrix/ComplexForm.lean`), and (iii) from the
holomorphy of the root of (i) and that of the integral with the Gaussian density, without
coordinates (`CoreLean/WilsonLoop/ForMathlib/Analysis/SpecialFunctions/Gaussian/Holomorphic.lean`).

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
  `ContinuousLinearMap.isOpen_setOf_isRePosDef` and `exists_isOpen_forall_mul_norm_sq_le` (a lower
  bound of the real part is stable), `differentiableOn_complexGaussianRoot` (the root is
  holomorphic on an open set containing `𝒬`); `complexGaussianRoot_ne_zero`,
  `complexGaussianRoot_unique` (it is the continuous root positive at the real `Q`, with
  `complexGaussianRoot_pos_of_real` of the ForMathlib file).  The
  invertibility of `Q` is `ContinuousLinearMap.isInvertible_complexDualMap`.
* `lem:complex-gaussian`(ii), `eq:complex-gaussian-bound`, is in
  `CoreLean/WilsonLoop/Core/ComplexGaussianBound.lean`, without a basis
  (`norm_complexGaussianIntegral_le`, `ComplexGaussianIntegrable.of_norm_le_exp_half`).
* `lem:complex-gaussian`(iii): `differentiableAt_complexGaussianIntegral`,
  `differentiableOn_complexGaussianIntegral`, and `DifferentiableOn.complexGaussianIntegral` for
  holomorphic families of forms and functionals.

## Implementation notes

* **The Euclidean structure.**  The space `E` is any finite-dimensional real normed space with an
  additive Haar measure.  The Core's Euclidean norm enters (iii) only through the bound
  `e^{α‖A‖²/2}` of `Φ` and the condition `Re Q - α ≥ q`; there `‖A‖²` is `Σᵢ (b.equivFun A)ᵢ²` for
  a basis `b`.
  The basis is the one of any orthonormal coordinates: on a Euclidean space an orthonormal basis
  (`OrthonormalBasis.toBasis_equivFun_dotProduct_self`); on the functions `T → 𝔤` of a set of
  bonds, with the sup norm and the separate pairing `Σ_b tr A(b)A'(b)`
  (`CoreLean.WilsonLoop.fluctPairing`), the basis `Module.Basis.ofEquivFun φ` of any orthonormal
  coordinates `φ` (`CoreLean.WilsonLoop.IsOrthonormalCoords φ`, for instance
  `CoreLean.WilsonLoop.piOrthonormalCoords`).
* **Upstream's proofs.**  A Mathlib version would need upstream's computation of the matrix
  integrals (`CoreLean.ComplexGauss.complex_gaussian`, `root_holo`) ported; the transport here
  would then be unchanged.  Upstream's `complex_gaussian_holomorphic`, (iii) in coordinates for one
  integrand with values in a complete space, is not used: the activities need (iii) for integrands
  which depend on the parameter, and the proof of that covers it, for values in any normed space.
* **Openness in (iii).**  The Core asks for an open set `𝒬' ⊆ 𝒬`; holomorphy is proved here at
  every form `Q₀` with `Re Q₀ - α ≥ q > 0`, in a neighbourhood of `Q₀` in all the forms, so that no
  openness is needed.

## References

* Core, `lem:complex-gaussian`(i),(iii), `eq:complex-gaussian`.
-/

@[expose] public section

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

/-- **A lower bound of the real part of a form is stable**: `Re Q₀ ≥ r` in the norm `‖e x‖`, `e` an
isomorphism with a normed space, holds near `Q₀` with every `q < r`. -/
theorem exists_isOpen_forall_mul_norm_sq_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (e : E ≃L[ℝ] V) {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} {q r : ℝ} (hqr : q < r)
    (hQ₀ : ∀ x, r * ‖e x‖ ^ 2 ≤ (Q₀ x x).re) :
    ∃ U : Set (E →L[ℝ] E →L[ℝ] ℂ), IsOpen U ∧ Q₀ ∈ U ∧
      ∀ Q ∈ U, ∀ x, q * ‖e x‖ ^ 2 ≤ (Q x x).re := by
  set k := ‖(e.symm : V →L[ℝ] E)‖
  refine ⟨{Q | ‖Q - Q₀‖ * k ^ 2 < r - q}, isOpen_lt (by fun_prop) continuous_const,
    by simpa using hqr, fun Q (hQ : ‖Q - Q₀‖ * k ^ 2 < r - q) x ↦ ?_⟩
  have hk : ‖x‖ ≤ k * ‖e x‖ := by simpa using (e.symm : V →L[ℝ] E).le_opNorm (e x)
  have h₁ : |((Q - Q₀) x x).re| ≤ ‖Q - Q₀‖ * k ^ 2 * ‖e x‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans (((Q - Q₀).le_opNorm₂ x x).trans ?_)
    rw [mul_assoc, mul_assoc, ← mul_pow, ← sq]
    gcongr
  have h₂ := mul_le_mul_of_nonneg_right hQ.le (sq_nonneg ‖e x‖)
  have h₃ : (Q x x).re = (Q₀ x x).re + ((Q - Q₀) x x).re := by simp
  linarith [hQ₀ x, (abs_le.1 h₁).1]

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

/-! ### `lem:complex-gaussian`(iii) -/

section Holomorphy

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype ι] (b : Module.Basis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] in
/-- The value at `A` is a holomorphic function of a real linear map to a complex space.  (`fun_prop`
does not prove it: the maps are linear over `ℝ` and the derivative is over `ℂ`.) -/
private theorem differentiable_apply (A : E) : Differentiable ℂ fun f : E →L[ℝ] F ↦ f A :=
  (IsLinearMap.with_bound ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ ‖A‖ fun f ↦
    (f.le_opNorm A).trans_eq (mul_comm _ _)).differentiable

/-- `(Q, v) ↦ ∫ e^{-Q(A, A)/2 - ⟨A, v⟩} Φ(A) dμ(A)` is holomorphic near `(Q₀, v₀)` if `Re Q₀ ≥ r`
and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, `α < r`, in the Euclidean norm `‖e A‖`
(`differentiableOn_integral_cexp_neg_half_sub_smul`, the parameter being `(Q, v)`). -/
private theorem differentiableAt_integral_cexp_neg_half_sub_smul {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ E] (e : E ≃L[ℝ] V)
    {Φ : E → F} (hΦm : AEStronglyMeasurable Φ μ) {W α r : ℝ} (hαr : α < r)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * ‖e x‖ ^ 2 / 2)) {Q₀ : E →L[ℝ] E →L[ℝ] ℂ}
    (hQ₀ : ∀ x, r * ‖e x‖ ^ 2 ≤ (Q₀ x x).re) (v₀ : E →L[ℝ] ℂ) :
    DifferentiableAt ℂ (fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦
      ∫ x, cexp (-p.1 x x / 2 - p.2 x) • Φ x ∂μ) (Q₀, v₀) := by
  obtain ⟨q, hαq, hqr⟩ := exists_between hαr
  obtain ⟨U, hU, hQU, hUq⟩ := ContinuousLinearMap.exists_isOpen_forall_mul_norm_sq_le e hqr hQ₀
  have h₁ : ∀ A, Differentiable ℂ fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦ p.1 A A := fun A ↦
    (differentiable_apply (F := ℂ) A).comp
      ((differentiable_apply (F := E →L[ℝ] ℂ) A).comp differentiable_fst)
  have h₂ : ∀ A, Differentiable ℂ fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦ p.2 A := fun A ↦
    (differentiable_apply (F := ℂ) A).comp differentiable_snd
  have h₃ : ∀ p ∈ Prod.fst ⁻¹' U, ∃ C, ∀ᶠ p' : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) in
      nhdsWithin p (Prod.fst ⁻¹' U), ∀ A, ‖p'.2 A‖ ≤ C * ‖e A‖ := fun p _ ↦ by
    refine ⟨(‖p.2‖ + 1) * ‖(e.symm : V →L[ℝ] E)‖, ?_⟩
    filter_upwards [nhdsWithin_le_nhds <| continuous_snd.norm.continuousAt.eventually_lt_const
      (lt_add_one ‖p.2‖)] with p' hp' A
    have hA : ‖A‖ ≤ ‖(e.symm : V →L[ℝ] E)‖ * ‖e A‖ := by
      simpa using (e.symm : V →L[ℝ] E).le_opNorm (e A)
    rw [mul_assoc]
    exact (p'.2.le_of_opNorm_le hp'.le A).trans (by gcongr)
  have hU' : IsOpen (Prod.fst ⁻¹' U : Set ((E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ))) :=
    hU.preimage continuous_fst
  -- the families as functions with given types: their unification with the projections times out
  let Q : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) → E →L[ℝ] E →L[ℝ] ℂ := Prod.fst
  let w : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) → E →L[ℝ] ℂ := Prod.snd
  have hb : ∀ p ∈ Prod.fst ⁻¹' U, ∃ C W, ∀ᶠ p' in nhdsWithin p (Prod.fst ⁻¹' U),
      IsGaussianBounded μ e (Q p') (w p') Φ q α C W := fun p hp ↦ by
    obtain ⟨C, hC⟩ := h₃ p hp
    refine ⟨C, W, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with p' hp' hU
    exact { re_form_ge := hUq p'.1 hU, norm_functional_le := hp', aestronglyMeasurable := hΦm,
            norm_integrand_le := hΦ }
  have h := differentiableOn_integral_cexp_neg_half_sub_smul μ e hU' (Q := Q) (w := w)
    (Φ := fun _ ↦ Φ) (fun A ↦ (h₁ A).differentiableOn) (fun A ↦ (h₂ A).differentiableOn)
    (fun A ↦ differentiableOn_const _) hαq hb
  exact h.differentiableAt (hU'.mem_nhds (x := (Q₀, v₀)) hQU)

/-- **Holomorphy in `(Q, v)`** (`lem:complex-gaussian`(iii)), at a point: if `Re Q₀ - α ≥ q > 0`,
`α ≥ 0`, and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, then `(Q, v) ↦ ∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A)` is holomorphic
near `(Q₀, v₀)`, for every `v₀`.  The Euclidean norm is `‖A‖² = Σᵢ (b.equivFun A)ᵢ²` for the basis
`b` of any orthonormal coordinates.  The forms near `Q₀` need not be symmetric.  It is the product
of the root (`differentiableOn_complexGaussianRoot`) and of the integral with the density. -/
theorem differentiableAt_complexGaussianIntegral {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ) {W α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2))
    {Q₀ : E →L[ℝ] E →L[ℝ] ℂ} (hQ₀ : ∀ x, (α + q) * (b.equivFun x ⬝ᵥ b.equivFun x) ≤ (Q₀ x x).re)
    (v₀ : E →L[ℝ] ℂ) :
    DifferentiableAt ℂ (fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦
      complexGaussianIntegral μ p.1 (fun x ↦ cexp (-p.2 x) • Φ x)) (Q₀, v₀) := by
  have := Module.Finite.of_basis b
  let e : E ≃L[ℝ] EuclideanSpace ℝ ι :=
    (b.equivFun.trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm).toContinuousLinearEquiv
  have he : ∀ x, b.equivFun x ⬝ᵥ b.equivFun x = ‖e x‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  simp_rw [he] at hΦ hQ₀
  have hint := differentiableAt_integral_cexp_neg_half_sub_smul μ e hΦm
    (lt_add_of_pos_right α hq) hΦ hQ₀ v₀
  have hroot := (differentiableOn_complexGaussianRoot μ).differentiableAt
    (ContinuousLinearMap.isOpen_setOf_isRePosDef.mem_nhds fun x hx ↦ (hQ₀ x).trans_lt' <| by
      have : 0 < ‖e x‖ := norm_pos_iff.2 (by simpa using hx)
      positivity)
  refine ((hroot.comp (Q₀, v₀) differentiableAt_fst).fun_smul hint).congr_of_eventuallyEq
    (.of_forall fun p ↦ ?_)
  simp_rw [complexGaussianIntegral, Function.comp_apply, smul_smul, ← Complex.exp_add,
    ← sub_eq_add_neg]

/-- **Holomorphy in `(Q, v)`** (`lem:complex-gaussian`(iii)): if `Re Q - α ≥ q > 0` on a set `U` of
forms (open in the Core; not needed here), `α ≥ 0`, and `‖Φ(A)‖ ≤ W e^{α‖A‖²/2}`, then
`∫ e^{-⟨A, v⟩} Φ(A) dν_Q(A)` is a holomorphic function of `(Q, v) ∈ U × E^c`.  The norm is as in
`differentiableAt_complexGaussianIntegral`. -/
theorem differentiableOn_complexGaussianIntegral {Φ : E → F}
    (hΦm : AEStronglyMeasurable Φ μ) {W α q : ℝ} (hα : 0 ≤ α) (hq : 0 < q)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (α * (b.equivFun x ⬝ᵥ b.equivFun x) / 2))
    {U : Set (E →L[ℝ] E →L[ℝ] ℂ)}
    (hUq : ∀ Q ∈ U, ∀ x, (α + q) * (b.equivFun x ⬝ᵥ b.equivFun x) ≤ (Q x x).re) :
    DifferentiableOn ℂ (fun p : (E →L[ℝ] E →L[ℝ] ℂ) × (E →L[ℝ] ℂ) ↦
      complexGaussianIntegral μ p.1 (fun x ↦ cexp (-p.2 x) • Φ x)) (U ×ˢ Set.univ) :=
  fun p hp ↦ (differentiableAt_complexGaussianIntegral μ b hΦm hα hq hΦ (hUq p.1 hp.1)
    p.2).differentiableWithinAt

/-- **Holomorphy along holomorphic families** (`lem:complex-gaussian`(iii), as
`def:fluctuation-activities`(iv) uses it): for forms `Q(s)` and functionals `v(s)` holomorphic in a
parameter `s` on a set `S`, with `Re Q(s) - α ≥ q > 0`, the integral
`∫ e^{-⟨A, v(s)⟩} Φ(A) dν_{Q(s)}(A)` is holomorphic on `S`.  The norm is as in
`differentiableAt_complexGaussianIntegral`. -/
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

end Holomorphy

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
