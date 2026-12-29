module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The change of variables `y ↦ R • y ∘ e` in a finite power of a normed space

For an equivalence `e : ι ≃ ι'` of finite types, `R > 0` and a finite-dimensional real normed space
`F`, the integral of a function over a set `s` of functions `ι → F`, for the product of an additive
Haar measure of `F`, is `R ^ (#ι * dim F)` times the integral over the functions `y : ι' → F` with
`R • y ∘ e ∈ s` of its value at `R • y ∘ e`.  A Mathlib candidate, next to
`MeasureTheory.Measure.setIntegral_comp_smul_of_pos`
(`Mathlib/MeasureTheory/Measure/Haar/NormedSpace.lean`).

## Main statements

* `MeasureTheory.setIntegral_eq_smul_setIntegral_smul_comp_equiv`.
* `MeasureTheory.setLIntegral_eq_mul_setLIntegral_smul_comp_equiv`: the same for lower integrals.
-/

@[expose] public section

open Module

open scoped ENNReal Pointwise

namespace MeasureTheory

variable {ι ι' F E : Type*} [Fintype ι] [Fintype ι'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **The change of variables `x = R • y ∘ e` in a finite power of a normed space**: for
`e : ι ≃ ι'` and `R > 0`,
`∫_{x ∈ s} f(x) dx = R ^ (#ι dim F) ∫_{R • y ∘ e ∈ s} f(R • y ∘ e) dy`,
for a product of an additive Haar measure of `F`. -/
theorem setIntegral_eq_smul_setIntegral_smul_comp_equiv (μ : Measure F) [μ.IsAddHaarMeasure]
    (e : ι ≃ ι') {R : ℝ} (hR : 0 < R) (s : Set (ι → F)) (f : (ι → F) → E) :
    ∫ x in s, f x ∂(Measure.pi fun _ ↦ μ) =
      R ^ (Fintype.card ι * finrank ℝ F) •
        ∫ y in (fun (y : ι' → F) i ↦ R • y (e i)) ⁻¹' s, f (fun i ↦ R • y (e i))
          ∂(Measure.pi fun _ ↦ μ) := by
  have he := (measurePreserving_piCongrLeft (fun _ : ι' ↦ μ) e).symm
  have h₁ := he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x ↦ f (R • x)) ((fun x : ι → F ↦ R • x) ⁻¹' s)
  have h₂ := Measure.setIntegral_comp_smul_of_pos (Measure.pi fun _ : ι ↦ μ) f
    ((fun x : ι → F ↦ R • x) ⁻¹' s) hR
  have hs : R • ((fun x : ι → F ↦ R • x) ⁻¹' s) = s := by
    rw [← Set.image_smul, Set.image_preimage_eq _ (MulAction.surjective₀ hR.ne')]
  rw [hs, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₂
  rw [← inv_smul_eq_iff₀ (pow_pos hR _).ne', ← h₂]
  exact h₁.symm

/-- **The change of variables `x = R • y ∘ e` in a finite power of a normed space, for lower
integrals** (`setIntegral_eq_smul_setIntegral_smul_comp_equiv`): for `e : ι ≃ ι'` and `R > 0`,
`∫⁻_{x ∈ s} f(x) dx = R ^ (#ι dim F) ∫⁻_{R • y ∘ e ∈ s} f(R • y ∘ e) dy`,
for a product of an additive Haar measure of `F` and every function `f`. -/
theorem setLIntegral_eq_mul_setLIntegral_smul_comp_equiv (μ : Measure F) [μ.IsAddHaarMeasure]
    (e : ι ≃ ι') {R : ℝ} (hR : 0 < R) (s : Set (ι → F)) (f : (ι → F) → ℝ≥0∞) :
    ∫⁻ x in s, f x ∂(Measure.pi fun _ ↦ μ) =
      ENNReal.ofReal (R ^ (Fintype.card ι * finrank ℝ F)) *
        ∫⁻ y in (fun (y : ι' → F) i ↦ R • y (e i)) ⁻¹' s, f (fun i ↦ R • y (e i))
          ∂(Measure.pi fun _ ↦ μ) := by
  have he := (measurePreserving_piCongrLeft (fun _ : ι' ↦ μ) e).symm
  have h₁ := he.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x ↦ f (R • x)) ((fun x : ι → F ↦ R • x) ⁻¹' s)
  have h₂ := Measure.setLIntegral_comp_smul_of_pos (Measure.pi fun _ : ι ↦ μ) f
    ((fun x : ι → F ↦ R • x) ⁻¹' s) hR
  have hs : R • ((fun x : ι → F ↦ R • x) ⁻¹' s) = s := by
    rw [← Set.image_smul, Set.image_preimage_eq _ (MulAction.surjective₀ hR.ne')]
  rw [hs, finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₂
  refine Eq.trans ?_ (congrArg _ (h₂.symm.trans h₁.symm))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (pow_pos hR _).ne',
    ENNReal.ofReal_one, one_mul]

end MeasureTheory
