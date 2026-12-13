import CoreLean.WilsonLoop.Core.PlaneWaveSymbol

/-!
# The symbol at a plane wave as second derivatives along real curves

The symbol `planeWaveSymbol F q` of a function `F` of the real fields at the plane wave of `q` is
the matrix of the form `c ↦ K⁻⁴ Π(B^*, B)` at the complex field `B = c e^{ip·y}`
(`star_dotProduct_planeWaveSymbol_mulVec`).  For a real function this form is a sum of second
derivatives of `F` along straight lines of real fields: `Π(B^*, B) = Π(ℜB) + Π(ℑB)` for the real
and imaginary parts of the components (`polarisationForm_eq_add_re_im`), and on a real component
`X` it is `(dim 𝔤)⁻¹ Σ_a ∂_t² F(t X T_a)|_{t=0}` over an orthonormal basis `T_a` of `𝔤`
(`polarisationForm_ofReal_eq_sum_deriv_deriv`).  This is how the source's symbols, "the
second-order Taylor coefficient in the field `B`" (Supplement `S-sec:symbols`, "Symbols"), are
second derivatives along the curves `t ↦ t B` of real plane waves, to which the calculus of
`log det` (`ForMathlib/Analysis/Calculus/Deriv/Det.lean`) applies.

## Main statements

* `Matrix.star_dotProduct_mulVec_eq_add_re_im`: `V^* M V = (ℜV)^* M (ℜV) + (ℑV)^* M (ℑV)` for a
  symmetric matrix `M`.
* `polarisationForm_eq_add_re_im`: `Π(V^*, V) = Π(ℜV) + Π(ℑV)`.
* `polarisation_self_eq_deriv_deriv`: `Π(Z, Z) = ∂_t² F(t Z)|_{t=0}`.
* `polarisationForm_ofReal_eq_sum_deriv_deriv`: `Π(X) = (dim E)⁻¹ Σ_a ∂_t² F(t X T_a)|_{t=0}`.
* `star_dotProduct_planeWaveSymbol_mulVec_eq_sum_deriv_deriv`: the symbol at the plane wave of
  `q` as second derivatives along the real and imaginary parts of the plane wave.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-sec:k-step-total`.
-/

open Finset Matrix Filter Module
open scoped Topology

noncomputable section

/-- **The form of a symmetric matrix at a complex vector is the sum of the forms at its real and
imaginary parts**: `V^* M V = (ℜV)^* M (ℜV) + (ℑV)^* M (ℑV)` for `Mᵀ = M`. -/
theorem Matrix.star_dotProduct_mulVec_eq_add_re_im {β : Type*} [Fintype β] {M : Matrix β β ℂ}
    (hM : Mᵀ = M) (V : β → ℂ) :
    star V ⬝ᵥ (M *ᵥ V) = star (fun b ↦ ((V b).re : ℂ)) ⬝ᵥ (M *ᵥ fun b ↦ ((V b).re : ℂ)) +
      star (fun b ↦ ((V b).im : ℂ)) ⬝ᵥ (M *ᵥ fun b ↦ ((V b).im : ℂ)) := by
  set X : β → ℂ := fun b ↦ ((V b).re : ℂ)
  set Y : β → ℂ := fun b ↦ ((V b).im : ℂ)
  have hV : V = X + Complex.I • Y := funext fun b ↦ by
    simp only [X, Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, Complex.re_add_im]
  have hX : star X = X := funext fun b ↦ by simp [X]
  have hY : star Y = Y := funext fun b ↦ by simp [Y]
  have hXY : Y ⬝ᵥ (M *ᵥ X) = X ⬝ᵥ (M *ᵥ Y) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  rw [hV, star_add, star_smul, hX, hY, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, hXY,
    Complex.star_def, Complex.conj_I, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (-(Y ⬝ᵥ (M *ᵥ Y))) * Complex.I_sq

namespace CoreLean.WilsonLoop

/-- **The polarisation on the diagonal is the second derivative along the line**:
`Π(Z, Z) = ∂_t² F(t Z)|_{t=0}` for `F` of class `C²` at `0` (`polarisation_eq_deriv_deriv`). -/
theorem polarisation_self_eq_deriv_deriv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V → W} (hF : ContDiffAt ℝ 2 F 0) (Z : V) :
    polarisation F Z Z = deriv (deriv fun t : ℝ ↦ F (t • Z)) 0 := by
  rw [polarisation_eq_deriv_deriv hF]
  congr 1
  funext s
  simp_rw [← add_smul]
  rw [deriv_comp_const_add (fun t : ℝ ↦ F (t • Z)), add_zero]

section Form

variable {β E : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : (β → E) → ℝ}

/-- The matrix of the coefficients is symmetric for `F` of class `C²` at `0`. -/
theorem transpose_polarisationMatrix (hF : ContDiffAt ℝ 2 F 0) :
    (polarisationMatrix F)ᵀ = polarisationMatrix F := by
  ext b b'
  simp [polarisationCoeff_comm hF b' b]

/-- **The form at a complex field is the sum of the forms at its real and imaginary parts**:
`Π(V^*, V) = Π(ℜV) + Π(ℑV)`, the coefficients being real and symmetric
(`Matrix.star_dotProduct_mulVec_eq_add_re_im`). -/
theorem polarisationForm_eq_add_re_im (hF : ContDiffAt ℝ 2 F 0) (V : β → ℂ) :
    polarisationForm F V = polarisationForm F (fun b ↦ ((V b).re : ℂ)) +
      polarisationForm F (fun b ↦ ((V b).im : ℂ)) := by
  simp only [polarisationForm_eq_star_dotProduct_mulVec]
  exact Matrix.star_dotProduct_mulVec_eq_add_re_im (transpose_polarisationMatrix hF) V

/-- **The form at a real component is a sum of second derivatives along straight lines**:
`Π(X) = (dim E)⁻¹ Σ_a ∂_t² F(t X T_a)|_{t=0}` over the orthonormal basis `T_a` of `E` of
`polarisationCoeff`, for `F` of class `C²` at `0`. -/
theorem polarisationForm_ofReal_eq_sum_deriv_deriv (hF : ContDiffAt ℝ 2 F 0) (X : β → ℝ) :
    polarisationForm F (fun b ↦ (X b : ℂ)) =
      (((finrank ℝ E : ℝ)⁻¹ * ∑ a,
        deriv (deriv fun t : ℝ ↦ F (t • fun b ↦ X b • stdOrthonormalBasis ℝ E a)) 0 : ℝ) : ℂ) := by
  simp_rw [← polarisation_self_eq_deriv_deriv hF]
  have hsum (a) : (fun b ↦ X b • stdOrthonormalBasis ℝ E a) =
      ∑ b, X b • Pi.single b (stdOrthonormalBasis ℝ E a) := by
    ext b'
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : polarisationForm F (fun b ↦ (X b : ℂ)) =
      ((∑ b, ∑ b', X b * polarisationCoeff F b b' * X b' : ℝ) : ℂ) := by
    simp [polarisationForm]
  rw [h1]
  simp_rw [hsum]
  congr 1
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, polarisationCoeff, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, b']; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun b' _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
  ring

end Form

variable {K : ℕ} [NeZero K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {F : (Fin 4 × Site K → E) → ℝ}

/-- **The symbol at a plane wave as second derivatives along real plane waves** (Supplement
`S-sec:symbols`, "Symbols"):
`c^* Π̂_q c = K⁻⁴ (dim E)⁻¹ Σ_a [∂_t² F(t (ℜB) T_a) + ∂_t² F(t (ℑB) T_a)]` at `t = 0`,
for the plane wave `B = c e^{ip·y}` of the label `q` and the orthonormal basis `T_a` of `E` of
`polarisationCoeff`. -/
theorem star_dotProduct_planeWaveSymbol_mulVec_eq_sum_deriv_deriv (hF : ContDiffAt ℝ 2 F 0)
    (q : Site K) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (planeWaveSymbol F q *ᵥ c) = ((K : ℂ) ^ 4)⁻¹ *
      ((((finrank ℝ E : ℝ)⁻¹ * ∑ a, deriv (deriv fun t : ℝ ↦
          F (t • fun b ↦ (planeWaveField q c b).re • stdOrthonormalBasis ℝ E a)) 0 : ℝ) : ℂ) +
        (((finrank ℝ E : ℝ)⁻¹ * ∑ a, deriv (deriv fun t : ℝ ↦
          F (t • fun b ↦ (planeWaveField q c b).im • stdOrthonormalBasis ℝ E a)) 0 : ℝ) : ℂ)) := by
  rw [star_dotProduct_planeWaveSymbol_mulVec, polarisationForm_eq_add_re_im hF,
    polarisationForm_ofReal_eq_sum_deriv_deriv hF, polarisationForm_ofReal_eq_sum_deriv_deriv hF]

end CoreLean.WilsonLoop
