/-
Orthogonal substitutions in the integrals of the fluctuation activities (`eq:conditioned-term` of BALABAN_CORE.tex), between
two sets of indices: the substitution of the gauge transformations with values in `G` (`thm:fluctuation-integral`(ii)) and of
the grid maps (`prop:activity-locality`).

* `IsOrth O`: `OᵀO = 1`, `OOᵀ = 1`; `IsOrth.vol`, `IsOrth.gam`: `x ↦ Ox` preserves the Lebesgue and the standard Gaussian measure;
* `condI_orth`, `condI_gam_orth`: the conditioned term and its Gaussian average.
-/
module

public import CoreLean.GaussCondVec
public import CoreLean.ActivityMat

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Complex WithLp Matrix
open scoped Matrix Classical

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- A real matrix as a complex one, between two sets of indices. -/
abbrev cR (P : Matrix ι₂ ι₁ ℝ) : Matrix ι₂ ι₁ ℂ := P.map (Complex.ofRealHom : ℝ →+* ℂ)

lemma cV_cR (P : Matrix ι₂ ι₁ ℝ) (y : ι₁ → ℝ) : cV (P *ᵥ y) = cR P *ᵥ cV y := by
  funext i
  simp [cV, cR, mulVec, dotProduct]

/-- **An orthogonal matrix between two sets of indices.** -/
structure IsOrth (O : Matrix ι₂ ι₁ ℝ) : Prop where
  left : Oᵀ * O = 1
  right : O * Oᵀ = 1

namespace IsOrth

variable {O : Matrix ι₂ ι₁ ℝ} (hO : IsOrth O)

include hO

/-- The linear isometry of an orthogonal matrix. -/
def equiv : EuclideanSpace ℝ ι₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι₂ where
  toFun x := toLp 2 (O *ᵥ ofLp x)
  invFun x := toLp 2 (Oᵀ *ᵥ ofLp x)
  left_inv x := by
    show toLp 2 (Oᵀ *ᵥ (O *ᵥ ofLp x)) = x
    rw [mulVec_mulVec, hO.left, one_mulVec]
  right_inv x := by
    show toLp 2 (O *ᵥ (Oᵀ *ᵥ ofLp x)) = x
    rw [mulVec_mulVec, hO.right, one_mulVec]
  map_add' x y := by
    show toLp 2 (O *ᵥ (ofLp x + ofLp y)) = _
    rw [mulVec_add]; rfl
  map_smul' c x := by
    show toLp 2 (O *ᵥ (c • ofLp x)) = _
    rw [mulVec_smul]; rfl
  norm_map' x := by
    have h : ∀ y : ι₂ → ℝ, ‖toLp 2 y‖ ^ 2 = y ⬝ᵥ y := fun y => by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => sq _
    have h' : ∀ y : ι₁ → ℝ, ‖toLp 2 y‖ ^ 2 = y ⬝ᵥ y := fun y => by
      rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => sq _
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖toLp 2 (O *ᵥ ofLp x)‖ ^ 2 = ‖toLp 2 (ofLp x)‖ ^ 2
    rw [h, h', dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO.left, one_mulVec]

lemma vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι₂ → ℝ) → E) :
    ∫ x, f x = ∫ x : ι₁ → ℝ, f (O *ᵥ x) := by
  have h1 := (PiLp.volume_preserving_ofLp ι₂).integral_comp (MeasurableEquiv.toLp 2 (ι₂ → ℝ)).symm.measurableEmbedding f
  have h2 := (hO.equiv.measurePreserving).integral_comp hO.equiv.toHomeomorph.measurableEmbedding
    fun x : EuclideanSpace ℝ ι₂ => f (ofLp x)
  have h3 := (PiLp.volume_preserving_ofLp ι₁).integral_comp (MeasurableEquiv.toLp 2 (ι₁ → ℝ)).symm.measurableEmbedding
    fun x => f (O *ᵥ x)
  exact h1.symm.trans (h2.symm.trans h3)

lemma gam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι₂ → ℝ) → E) :
    ∫ x, f x ∂(ComplexGauss.gam ι₂) = ∫ x, f (O *ᵥ x) ∂(ComplexGauss.gam ι₁) := by
  rw [← integral_gam, ← integral_gam, ← stdGaussian_map hO.equiv]
  exact hO.equiv.toHomeomorph.measurableEmbedding.integral_map _

lemma cleft : (cR O)ᵀ * cR O = 1 := by
  have h := congrArg (fun M : Matrix ι₁ ι₁ ℝ => M.map (Complex.ofRealHom : ℝ →+* ℂ)) hO.left
  simp only [Matrix.map_mul] at h
  exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))

lemma cright : cR O * (cR O)ᵀ = 1 := by
  have h := congrArg (fun M : Matrix ι₂ ι₂ ℝ => M.map (Complex.ofRealHom : ℝ →+* ℂ)) hO.right
  simp only [Matrix.map_mul] at h
  exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))

lemma dot (u v : ι₁ → ℂ) : (cR O *ᵥ u) ⬝ᵥ (cR O *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO.cleft, one_mulVec]

variable {Q₁ : Matrix ι₁ ι₁ ℂ} {Q₂ : Matrix ι₂ ι₂ ℂ} (hQ : Q₂ * cR O = cR O * Q₁)

include hQ

lemma form : Q₂ = cR O * Q₁ * (cR O)ᵀ := by
  rw [← hQ, Matrix.mul_assoc, hO.cright, Matrix.mul_one]

lemma form' : Q₁ = (cR O)ᵀ * Q₂ * cR O := by
  rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hO.cleft, Matrix.one_mul]

lemma inv : Q₂⁻¹ * cR O = cR O * Q₁⁻¹ := by
  by_cases h : IsUnit Q₁.det
  · have e : Q₂⁻¹ = cR O * Q₁⁻¹ * (cR O)ᵀ := by
      refine Matrix.inv_eq_left_inv ?_
      calc cR O * Q₁⁻¹ * (cR O)ᵀ * Q₂ = cR O * Q₁⁻¹ * ((cR O)ᵀ * cR O) * Q₁ * (cR O)ᵀ := by
            rw [hO.form hQ]; simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hO.cleft, Matrix.mul_one, Matrix.mul_assoc (cR O), Matrix.nonsing_inv_mul _ h, Matrix.mul_one, hO.cright]
    rw [e, Matrix.mul_assoc, hO.cleft, Matrix.mul_one]
  · have h2 : ¬ IsUnit Q₂.det := fun h2 => h (by
      refine Matrix.isUnit_det_of_left_inverse (B := (cR O)ᵀ * Q₂⁻¹ * cR O) ?_
      calc (cR O)ᵀ * Q₂⁻¹ * cR O * Q₁ = (cR O)ᵀ * (Q₂⁻¹ * (cR O * Q₁)) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [← hQ, ← Matrix.mul_assoc Q₂⁻¹, Matrix.nonsing_inv_mul _ h2, Matrix.one_mul, hO.cleft])
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h2, Matrix.zero_mul, Matrix.mul_zero]

lemma qf (x : ι₁ → ℝ) : ComplexGauss.qf Q₂ (O *ᵥ x) = ComplexGauss.qf Q₁ x := by
  unfold ComplexGauss.qf
  rw [cV_cR, mulVec_mulVec, hQ, ← mulVec_mulVec, hO.dot]

lemma root : ComplexGauss.root Q₂ = ComplexGauss.root Q₁ := by
  unfold ComplexGauss.root Zv
  rw [hO.vol]
  simp only [hO.qf hQ, dotProduct_zero]

/-- **The conditioned term after an orthogonal substitution.** -/
theorem condI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : ι₁ → ℂ) (Φ : (ι₂ → ℝ) → E) :
    ComplexGauss.condI Q₂ (cR O *ᵥ v) Φ = ComplexGauss.condI Q₁ v fun x => Φ (O *ᵥ x) := by
  unfold ComplexGauss.condI
  rw [hO.vol, mulVec_mulVec, hO.inv hQ, ← mulVec_mulVec, hO.dot, hO.root hQ]
  simp only [hO.qf hQ, cV_cR, hO.dot]

/-- **The Gaussian average of the conditioned term after orthogonal substitutions of both variables.** -/
theorem condI_gam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P : Matrix κ₂ κ₁ ℝ} (hP : IsOrth P)
    {B₁ : Matrix ι₁ κ₁ ℂ} {B₂ : Matrix ι₂ κ₂ ℂ} (hB : B₂ * cR P = cR O * B₁) (r : ι₁ → ℂ) (Φ : (ι₂ → ℝ) → E) :
    ∫ X, ComplexGauss.condI Q₂ (B₂ *ᵥ cV X + cR O *ᵥ r) Φ ∂(ComplexGauss.gam κ₂) =
      ∫ X, ComplexGauss.condI Q₁ (B₁ *ᵥ cV X + r) (fun x => Φ (O *ᵥ x)) ∂(ComplexGauss.gam κ₁) := by
  rw [hP.gam]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  show ComplexGauss.condI Q₂ (B₂ *ᵥ cV (P *ᵥ X) + cR O *ᵥ r) Φ = _
  rw [cV_cR, mulVec_mulVec, hB, ← mulVec_mulVec, ← mulVec_add, hO.condI hQ]

end IsOrth

/-- The symmetric part is transported. -/
lemma symM_orth {O : Matrix ι₂ ι₁ ℝ} (hO : IsOrth O) {M₁ : Matrix ι₁ ι₁ ℂ} {M₂ : Matrix ι₂ ι₂ ℂ}
    (h : M₂ * cR O = cR O * M₁) : symM M₂ * cR O = cR O * symM M₁ := by
  have e : M₂ᵀ * cR O = cR O * M₁ᵀ := by
    rw [hO.form h, transpose_mul, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [hO.cleft, Matrix.mul_one]
  unfold symM
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, e]

end ComplexGauss
end CoreLean

end
