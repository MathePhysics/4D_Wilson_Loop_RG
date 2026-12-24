module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.BilinTrace
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.SphereMoments

@[expose] public section

/-!
# Spherical moments of linear and bilinear maps — vector-valued moments, trace

Let `E` be a finite-dimensional real inner product space of dimension `d`, `μ` an additive Haar
measure on `E`, `σ = μ.toSphere` the induced measure on the unit sphere `S`, of total mass `|S|`,
and `V` a real Banach space.  The scalar moments of `σ` of orders 2 and 4
(`CoreLean/WilsonLoop/ForMathlib/MeasureTheory/Integral/SphereMoments.lean`) give the moments of
linear maps `L : E →L[ℝ] V` and bilinear maps `B : E →L[ℝ] E →L[ℝ] V`:

* `∫_S ⟪u, ω⟫ L ω dσ = |S| / d · L u`;
* `∫_S B ω ω dσ = |S| / d · tr B`;
* `∫_S ⟪u, ω⟫ ⟪v, ω⟫ B ω ω dσ = |S| / (d (d + 2)) · (⟪u, v⟫ tr B + B u v + B v u)`;

with the trace `tr B = ∑ᵢ B bᵢ bᵢ` of `ContinuousLinearMap.bilinTrace`.  In coordinates these
are the contractions of `B_μν` with `⟨ω_μ ω_ν⟩ = δ_μν / d` and
`⟨ω_μ ω_ν ω_ϱ ω_σ⟩ = (δ_μν δ_ϱσ + δ_μϱ δ_νσ + δ_μσ δ_νϱ) / (d (d + 2))`.

## Main statements

* `MeasureTheory.integral_inner_smul_apply_toSphere`: `∫ ⟪u, ω⟫ L ω dσ = |S| / d · L u`.
* `MeasureTheory.integral_apply_apply_toSphere`: `∫ B ω ω dσ = |S| / d · tr B`.
* `MeasureTheory.integral_inner_mul_inner_smul_apply_apply_toSphere`: the fourth moment.

## Implementation notes

The integrands are expanded in an orthonormal basis `b` (`OrthonormalBasis.map_eq_sum_inner_smul`,
`OrthonormalBasis.apply_apply_eq_sum_inner_mul_inner_smul`), so that each integral is a finite sum
of scalar moments times the vectors `L bᵢ` and `B bᵢ bⱼ`.  The statements hold for every `d`: when
`d = 0` both sides vanish (`σ = 0`, and division by `0` is `0`).

## References

* Balaban supplement, `lem:angular-coefficient`, step "Angular averages": the averages of the
  convective numerator `(2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν` over `S³`.
-/

open Set Metric MeasureTheory Measure Module
open scoped RealInnerProductSpace

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace MeasureTheory

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] [CompleteSpace V]

/-- The integral over the sphere of a finite sum of continuous functions times vectors. -/
private theorem integral_toSphere_sum_smul {ι : Type*} (s : Finset ι)
    {f : ι → sphere (0 : E) 1 → ℝ} (hf : ∀ i, Continuous (f i)) (v : ι → V) :
    ∫ ω, ∑ i ∈ s, f i ω • v i ∂μ.toSphere = ∑ i ∈ s, (∫ ω, f i ω ∂μ.toSphere) • v i := by
  rw [integral_finsetSum s (f := fun i ω ↦ f i ω • v i) fun i _ ↦
    ((hf i).smul continuous_const).integrable_toSphere μ]
  simp_rw [integral_smul_const]

/-- The integral over the sphere of a finite double sum of continuous functions times vectors. -/
private theorem integral_toSphere_sum_sum_smul {ι : Type*} (s : Finset ι)
    {f : ι → ι → sphere (0 : E) 1 → ℝ} (hf : ∀ i j, Continuous (f i j)) (v : ι → ι → V) :
    ∫ ω, ∑ i ∈ s, ∑ j ∈ s, f i j ω • v i j ∂μ.toSphere =
      ∑ i ∈ s, ∑ j ∈ s, (∫ ω, f i j ω ∂μ.toSphere) • v i j := by
  rw [integral_finsetSum s (f := fun i ω ↦ ∑ j ∈ s, f i j ω • v i j) fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ (hf i j).smul continuous_const).integrable_toSphere μ]
  exact Finset.sum_congr rfl fun i _ ↦ integral_toSphere_sum_smul μ s (hf i) (v i)

/-- **The first moment of a linear map**: `∫ ⟪u, ω⟫ L ω dσ = |S| / d · L u`. -/
theorem integral_inner_smul_apply_toSphere (L : E →L[ℝ] V) (u : E) :
    ∫ ω, ⟪u, (ω : E)⟫ • L ω ∂μ.toSphere = (μ.toSphere.real univ / finrank ℝ E) • L u := by
  set b := stdOrthonormalBasis ℝ E
  have h (ω : sphere (0 : E) 1) :
      ⟪u, (ω : E)⟫ • L ω = ∑ i, (⟪u, (ω : E)⟫ * ⟪b i, (ω : E)⟫) • L (b i) := by
    rw [b.map_eq_sum_inner_smul L, Finset.smul_sum]
    simp_rw [smul_smul]
  simp_rw [h]
  rw [integral_toSphere_sum_smul μ _ fun i ↦ by fun_prop, b.map_eq_sum_inner_smul L u,
    Finset.smul_sum]
  simp_rw [integral_inner_mul_inner_toSphere, smul_smul, real_inner_comm u]
  congr! 2
  ring

/-- **The second moment of a bilinear map**: `∫ B ω ω dσ = |S| / d · tr B`. -/
theorem integral_apply_apply_toSphere (B : E →L[ℝ] E →L[ℝ] V) :
    ∫ ω, B ω ω ∂μ.toSphere = (μ.toSphere.real univ / finrank ℝ E) • B.bilinTrace := by
  classical
  set b := stdOrthonormalBasis ℝ E
  have h (ω : sphere (0 : E) 1) := b.apply_apply_eq_sum_inner_mul_inner_smul B ω ω
  simp_rw [h]
  rw [integral_toSphere_sum_sum_smul μ _ fun i j ↦ by fun_prop, B.bilinTrace_eq_sum b,
    Finset.smul_sum]
  simp_rw [b.integral_inner_mul_inner_toSphere μ]
  simp only [ite_mul, one_mul, zero_mul, ite_div, zero_div, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **The fourth moment of a bilinear map**:
`∫ ⟪u, ω⟫ ⟪v, ω⟫ B ω ω dσ = |S| / (d (d + 2)) · (⟪u, v⟫ tr B + B u v + B v u)`. -/
theorem integral_inner_mul_inner_smul_apply_apply_toSphere (B : E →L[ℝ] E →L[ℝ] V) (u v : E) :
    ∫ ω, (⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫) • B ω ω ∂μ.toSphere =
      (μ.toSphere.real univ / (finrank ℝ E * (finrank ℝ E + 2))) •
        (⟪u, v⟫ • B.bilinTrace + B u v + B v u) := by
  set b := stdOrthonormalBasis ℝ E
  have h (ω : sphere (0 : E) 1) : (⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫) • B ω ω =
      ∑ i, ∑ j, (⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ * ⟪b i, (ω : E)⟫ * ⟪b j, (ω : E)⟫) •
        B (b i) (b j) := by
    rw [b.apply_apply_eq_sum_inner_mul_inner_smul B, Finset.smul_sum]
    simp_rw [Finset.smul_sum, smul_smul, mul_assoc]
  have htr : B.bilinTrace = ∑ i, ∑ j, ⟪b i, b j⟫ • B (b i) (b j) := by
    simp [B.bilinTrace_eq_sum b, b.inner_eq_ite, ite_smul]
  simp_rw [h]
  rw [integral_toSphere_sum_sum_smul μ _ fun i j ↦ by fun_prop, htr,
    b.apply_apply_eq_sum_inner_mul_inner_smul B u v,
    b.apply_apply_eq_sum_inner_mul_inner_smul B v u]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_inner_mul_inner_mul_inner_mul_inner_toSphere]
  rw [real_inner_comm u (b i), real_inner_comm u (b j), real_inner_comm v (b i),
    real_inner_comm v (b j)]
  module

end MeasureTheory
