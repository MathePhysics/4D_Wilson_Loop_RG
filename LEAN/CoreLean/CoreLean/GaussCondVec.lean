/-
`lem:gaussian-conditioning` of BALABAN_CORE.tex for functions with values in a complete normed space, in the form in which
`lem:fluctuation-identity`(i) uses it: the variables are the disjoint union of two sets, and the conditioned integral is the one
of `eq:conditioned-term` for the restriction `Q` of the form and the source `BX`, `B = Γ₁₂T`.
-/
module

public import CoreLean.ActivityCond

@[expose] public section

open MeasureTheory Filter ProbabilityTheory Complex WithLp
open scoped Matrix Classical

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι₁ ι₂ ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι']

lemma integral_gam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (ι' → ℝ) → E) :
    ∫ X, f (ofLp X) ∂(stdGaussian (EuclideanSpace ℝ ι')) = ∫ X, f X ∂(gam ι') := by
  rw [← map_pi_eq_stdGaussian]
  exact (MeasurableEquiv.toLp 2 (ι' → ℝ)).measurableEmbedding.integral_map fun X : EuclideanSpace ℝ ι' => f (ofLp X)

/-- The conditioned term of a real form and a real source is the conditional integrand. -/
lemma condI_real {Γ : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} (hΓ : Γ.PosDef) (f : (ι₁ → ℝ) → ℂ) (b : ι₂ → ℝ) :
    condI (cM (G11 Γ)) (cV (G12 Γ *ᵥ b)) f = hcond Γ f b := by
  unfold condI hcond nuI
  rw [cM_inv (G11_posDef hΓ).det_pos.ne', ← cV_mulVec, dot_cV]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **`lem:gaussian-conditioning`** for functions with values in a complete normed space. -/
theorem conditioning_vec (e : ι₁ ⊕ ι₂ ≃ ι) {Γ : Matrix ι ι ℝ} (hΓ : Γ.PosDef) (T : Matrix ι ι' ℝ) (hT : T * Tᵀ = Γ⁻¹)
    {Φ : (ι₁ → ℝ) → E} (hΦm : StronglyMeasurable Φ) {K : ℝ} (hΦ : ∀ x, ‖Φ x‖ ≤ K) {Q : Matrix ι₁ ι₁ ℂ}
    (hQ : ∀ i j, Q i j = Γ (e (Sum.inl i)) (e (Sum.inl j))) {B : Matrix ι₁ ι' ℂ}
    (hB : ∀ i k, B i k = ((∑ j, Γ (e (Sum.inl i)) (e (Sum.inr j)) * T (e (Sum.inr j)) k : ℝ) : ℂ))
    (hint : Integrable (fun X => condI Q (B *ᵥ cV X + 0) Φ) (gam ι')) :
    ∫ x, Φ (fun i => x (e (Sum.inl i))) ∂(multivariateGaussian 0 Γ⁻¹) = ∫ X, condI Q (B *ᵥ cV X + 0) Φ ∂(gam ι') := by
  obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ, Γ' = Γ.submatrix e e := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : Matrix (ι₁ ⊕ ι₂) ι' ℝ, T' = T.submatrix e id := ⟨_, rfl⟩
  have hP : Γ'.PosDef := by rw [hΓ']; exact hΓ.submatrix e.injective
  have hTT : T' * T'ᵀ = Γ'⁻¹ := by
    rw [hT', hΓ', Matrix.inv_submatrix_equiv, ← hT]
    ext i j; rfl
  have hQ' : Q = cM (G11 Γ') := by ext i j; rw [hQ, hΓ']; rfl
  have hv : ∀ X : ι' → ℝ, B *ᵥ cV X + 0 = cV (G12 Γ' *ᵥ fun j => (T' *ᵥ X) (Sum.inr j)) := fun X => by
    rw [add_zero]
    funext i
    simp only [Matrix.mulVec, dotProduct, cV, hB, hΓ', hT', G12, Matrix.submatrix_apply, id]
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have hm : Measurable fun X : EuclideanSpace ℝ ι' => (toLp 2 (T *ᵥ ofLp X) : EuclideanSpace ℝ ι) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))).measurable
  have hm' : Measurable fun X : EuclideanSpace ℝ ι' => (toLp 2 (T' *ᵥ ofLp X) : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :=
    ((PiLp.continuous_toLp 2 _).comp (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))).measurable
  have hr : ∀ i : ι₁, Continuous fun x : EuclideanSpace ℝ ι => x (e (Sum.inl i)) := fun i =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  have hr' : ∀ i : ι₁, Continuous fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) => x (Sum.inl i) := fun i =>
    (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)
  have hM : StronglyMeasurable fun x : EuclideanSpace ℝ ι => Φ fun i => x (e (Sum.inl i)) :=
    hΦm.comp_measurable (continuous_pi hr).measurable
  have hM' : StronglyMeasurable fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) => Φ fun i => x (Sum.inl i) :=
    hΦm.comp_measurable (continuous_pi hr').measurable
  -- the measure in the two groups of variables
  have h1 : ∫ x, Φ (fun i => x (e (Sum.inl i))) ∂(multivariateGaussian 0 Γ⁻¹) =
      ∫ x, Φ (fun i => x (Sum.inl i)) ∂(multivariateGaussian 0 Γ'⁻¹) := by
    rw [← stdGaussian_map_eq Γ⁻¹ hΓ.inv.posSemidef T hT, ← stdGaussian_map_eq Γ'⁻¹ hP.inv.posSemidef T' hTT,
      integral_map hm.aemeasurable hM.aestronglyMeasurable, integral_map hm'.aemeasurable hM'.aestronglyMeasurable, hT']
    rfl
  rw [h1]
  have hQm : Q ∈ QSet := by rw [hQ']; exact cM_mem_of_posDef (G11_posDef hP)
  have hin : ∀ v : ι₁ → ℂ, Integrable (fun x => (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ x) := fun v =>
    (complex_gaussian_bound hQm (α := 0) (W := K) (by rw [zero_smul, sub_zero]; exact hQm.2) Φ hΦm.aestronglyMeasurable
      (fun x => by rw [mul_zero, zero_mul, Real.exp_zero, mul_one]; exact hΦ x) v).1
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun ℓ => ?_
  have hi1 : Integrable (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) => Φ fun i => x (Sum.inl i)) (multivariateGaussian 0 Γ'⁻¹) :=
    Integrable.of_bound hM'.aestronglyMeasurable K (Eventually.of_forall fun x => hΦ _)
  have hℓ : ∀ v, ℓ (condI Q v Φ) = condI Q v fun x => ℓ (Φ x) := fun v => by
    unfold condI
    rw [map_smul, ← ℓ.integral_comp_comm (hin v)]
    simp only [map_smul]
  rw [← ℓ.integral_comp_comm hi1, ← ℓ.integral_comp_comm hint]
  have h2 := gaussian_conditioning hP T' hTT (fun x => ℓ (Φ x)) (ℓ.continuous.comp_stronglyMeasurable hΦm).measurable
    (B := ‖ℓ‖ * K) fun x => (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hΦ x) (norm_nonneg _))
  refine h2.trans ((integral_gam fun X => hcond Γ' (fun x => ℓ (Φ x)) fun j => (T' *ᵥ X) (Sum.inr j)).trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  show _ = ℓ (condI Q (B *ᵥ cV X + 0) Φ)
  rw [hℓ, hv, hQ', condI_real hP]

end ComplexGauss
end CoreLean

end
