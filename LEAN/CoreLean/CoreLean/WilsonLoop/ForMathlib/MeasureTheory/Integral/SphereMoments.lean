module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical moments of orders 2 and 4 — sphere measure, rotation invariance, polarisation

Let `E` be a finite-dimensional real inner product space of dimension `d`, `μ` an additive Haar
measure on `E` and `σ = μ.toSphere` the induced measure on the unit sphere `S`, of total mass
`|S| = σ(S)`.  This file computes the moments of `σ`:

* `∫_S ⟪u, ω⟫ ⟪v, ω⟫ dσ = ⟪u, v⟫ |S| / d`;
* `∫_S ⟪u, ω⟫ ⟪v, ω⟫ ⟪w, ω⟫ ⟪z, ω⟫ dσ
    = (⟪u, v⟫⟪w, z⟫ + ⟪u, w⟫⟪v, z⟫ + ⟪u, z⟫⟪v, w⟫) |S| / (d (d + 2))`;
* the odd moments vanish;

with the averages `⨍_S ⟪u, ω⟫ ⟪v, ω⟫ dσ = ⟪u, v⟫ / d` and
`⨍_S ⟪u, ω⟫ ⟪v, ω⟫ ⟪w, ω⟫ ⟪z, ω⟫ dσ = (⟪u, v⟫⟪w, z⟫ + ⟪u, w⟫⟪v, z⟫ + ⟪u, z⟫⟪v, w⟫) / (d (d + 2))`,
the coordinate forms `∫ ω_i ω_j dσ = δ_ij |S| / d` and
`∫ ω_i ω_j ω_k ω_l dσ = (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk) |S| / (d (d + 2))`, the shell forms
`∫_{a < ‖x‖ ≤ b} ⟪u, x⟫ ⟪v, x⟫ / ‖x‖^{d+2} dx = ⟪u, v⟫ |S| / d · log (b / a)`, and the area
`|S^{d-1}|` of the unit sphere of Lebesgue measure.

## Main statements

* `MeasureTheory.integral_inner_pow_toSphere_eq_norm_pow_mul`:
  `∫ ⟪u, ω⟫^n dσ = ‖u‖^n ∫ ⟪e, ω⟫^n dσ`, `‖e‖ = 1`;
  `MeasureTheory.integral_inner_pow_toSphere_of_odd`: the odd moments vanish.
* `MeasureTheory.integral_inner_sq_toSphere`, `MeasureTheory.integral_inner_mul_inner_toSphere`.
* `MeasureTheory.integral_inner_pow_four_toSphere`,
  `MeasureTheory.integral_inner_sq_mul_inner_sq_toSphere`,
  `MeasureTheory.integral_inner_mul_inner_mul_inner_mul_inner_toSphere`.
* `OrthonormalBasis.integral_inner_mul_inner_toSphere`,
  `OrthonormalBasis.integral_inner_mul_inner_mul_inner_mul_inner_toSphere`, and
  `EuclideanSpace.integral_apply_mul_apply_toSphere`,
  `EuclideanSpace.integral_apply_mul_apply_mul_apply_mul_apply_toSphere`.
* The averages `MeasureTheory.average_inner_mul_inner_toSphere`,
  `MeasureTheory.average_inner_mul_inner_mul_inner_mul_inner_toSphere`, with their
  `OrthonormalBasis` forms and the forms `EuclideanSpace.average_apply_mul_apply_toSphere`,
  `EuclideanSpace.average_apply_mul_apply_mul_apply_mul_apply_toSphere` (`δ / 4` and
  `(δδ + δδ + δδ) / 24` when `d = 4`), and `MeasureTheory.Measure.toSphere_real_univ_pos`:
  `0 < |S|` in a nontrivial space.
* `MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_div_norm_pow`,
  `MeasureTheory.setIntegral_preimage_norm_Ioc_inner_sq_div_norm_pow`,
  `MeasureTheory.setIntegral_preimage_norm_Ioc_inner_mul_inner_mul_inner_mul_inner_div_norm_pow`:
  the shell forms.
* `InnerProductSpace.volume_toSphere_real_univ`: `|S^{d-1}| = d π^{d/2} / Γ(d/2 + 1)`, with
  `InnerProductSpace.volume_toSphere_univ` (the value of the measure),
  `InnerProductSpace.volume_toSphere_real_univ_of_dim_even` (`2k π^k / k!` when `d = 2k`),
  `InnerProductSpace.volume_toSphere_real_univ_of_dim_odd`, and
  `InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four`: `|S³| = 2π²`.

## Implementation notes

The proofs follow the Balaban supplement (`lem:angular-coefficient`): rotation invariance makes
`u ↦ ∫ ⟪u, ω⟫^n dσ` a multiple of `‖u‖^n` (a reflection carries `u` to any `v` of the same norm);
the trace identity `∑ᵢ ⟪bᵢ, ω⟫² = 1` for an orthonormal basis fixes the constants, and the
polarisation identities `(a + b)⁴ + (a - b)⁴ = 2a⁴ + 2b⁴ + 12a²b²` and
`16abcd = ((a + b)² - (a - b)²)((c + d)² - (c - d)²)` give the mixed moments.  The statements
hold for every `d`: when `d = 0` both sides vanish (`σ = 0`, and division by `0` is `0`).

A Mathlib candidate, for `Mathlib/MeasureTheory/Constructions/HaarToSphere.lean` or a new file
`Mathlib/MeasureTheory/Integral/SphereMoments.lean`.

## References

* Balaban supplement, `lem:angular-coefficient`: `⟨ω_μ ω_ν⟩ = δ_μν / 4` and
  `⟨ω_μ ω_ν ω_ϱ ω_σ⟩ = (δ_μν δ_ϱσ + δ_μϱ δ_νσ + δ_μσ δ_νϱ) / 24` for the average over `S³`, and
  `(2π)^{-4} |S³| = 1 / (8π²)`; `lem:infrared`, `Σ(ξ) = (2π)^{-4} ∫_{S³} f₂(ω, ξ) dσ(ω)`.
-/

@[expose] public section

open Set Metric MeasureTheory Measure Real Module
open scoped RealInnerProductSpace


noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

namespace MeasureTheory

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `∑ᵢ ⟪bᵢ, ω⟫² = 1` on the unit sphere, for an orthonormal basis `b`. -/
private theorem sum_inner_sq_eq_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ω : sphere (0 : E) 1) : ∑ i, ⟪b i, (ω : E)⟫ ^ 2 = 1 := by
  rw [b.sum_sq_inner_right, mem_sphere_zero_iff_norm.1 ω.2, one_pow]

/-- **Rotation invariance of the moments**: `∫ ⟪u, ω⟫^n dσ` depends on `u` through `‖u‖` only. -/
theorem integral_inner_pow_toSphere_of_norm_eq {u v : E} (h : ‖u‖ = ‖v‖) (n : ℕ) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ n ∂μ.toSphere = ∫ ω, ⟪v, (ω : E)⟫ ^ n ∂μ.toSphere := by
  rw [← Submodule.reflection_sub h]
  simp_rw [LinearIsometryEquiv.inner_map_eq_flip]
  exact (integral_toSphere_comp_linearIsometryEquiv μ _ fun x ↦ ⟪u, x⟫ ^ n).symm

/-- **The moments are homogeneous**: `∫ ⟪u, ω⟫^n dσ = ‖u‖^n ∫ ⟪e, ω⟫^n dσ` for a unit vector
`e`. -/
theorem integral_inner_pow_toSphere_eq_norm_pow_mul {e : E} (he : ‖e‖ = 1) (u : E) (n : ℕ) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ n ∂μ.toSphere = ‖u‖ ^ n * ∫ ω, ⟪e, (ω : E)⟫ ^ n ∂μ.toSphere := by
  rw [integral_inner_pow_toSphere_of_norm_eq μ (v := ‖u‖ • e) (by simp [norm_smul, he]) n,
    ← integral_const_mul]
  simp_rw [real_inner_smul_left, mul_pow]

/-- `∫ ⟪u, ω⟫^n dσ = 0` for odd `n`. -/
theorem integral_inner_pow_toSphere_of_odd {n : ℕ} (hn : Odd n) (u : E) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ n ∂μ.toSphere = 0 :=
  integral_toSphere_eq_zero_of_odd μ (g := fun x ↦ ⟪u, x⟫ ^ n) fun x ↦ by
    simp only [inner_neg_right, hn.neg_pow]

/-- **The second moment of the sphere measure**: `∫ ⟪u, ω⟫² dσ = ‖u‖² |S| / d`. -/
theorem integral_inner_sq_toSphere (u : E) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ 2 ∂μ.toSphere = ‖u‖ ^ 2 * μ.toSphere.real univ / finrank ℝ E := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  set b := stdOrthonormalBasis ℝ E
  set e := b ⟨0, Module.finrank_pos⟩
  have hsum : ∑ i, ∫ ω, ⟪b i, (ω : E)⟫ ^ 2 ∂μ.toSphere = μ.toSphere.real univ := by
    rw [← integral_finsetSum _ fun i _ ↦ Continuous.integrable_toSphere μ (by fun_prop)]
    simp [sum_inner_sq_eq_one]
  have heq : ∀ i, ∫ ω, ⟪b i, (ω : E)⟫ ^ 2 ∂μ.toSphere = ∫ ω, ⟪e, (ω : E)⟫ ^ 2 ∂μ.toSphere :=
    fun i ↦ integral_inner_pow_toSphere_of_norm_eq μ (by rw [b.norm_eq_one, b.norm_eq_one]) 2
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [integral_inner_pow_toSphere_eq_norm_pow_mul μ (e := e) (b.norm_eq_one _) u, ← hsum]
  field_simp

/-- **The second moment, bilinear form**: `∫ ⟪u, ω⟫ ⟪v, ω⟫ dσ = ⟪u, v⟫ |S| / d`. -/
theorem integral_inner_mul_inner_toSphere (u v : E) :
    ∫ ω, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ ∂μ.toSphere = ⟪u, v⟫ * μ.toSphere.real univ / finrank ℝ E := by
  have h : ∀ ω : sphere (0 : E) 1, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ =
      (⟪u + v, (ω : E)⟫ ^ 2 - ⟪u - v, (ω : E)⟫ ^ 2) / 4 := fun ω ↦ by
    rw [inner_add_left, inner_sub_left]; ring
  have hi : ∀ w : E, Integrable (fun ω : sphere (0 : E) 1 ↦ ⟪w, (ω : E)⟫ ^ 2) μ.toSphere :=
    fun w ↦ Continuous.integrable_toSphere μ (by fun_prop)
  simp_rw [h]
  rw [integral_div, integral_sub (hi _) (hi _), integral_inner_sq_toSphere,
    integral_inner_sq_toSphere, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The mixed fourth moment in terms of the fourth moment `∫ ⟪e, ω⟫⁴ dσ` of a unit vector:
`∫ ⟪u, ω⟫² ⟪v, ω⟫² dσ = (‖u‖² ‖v‖² + 2⟪u, v⟫²) ∫ ⟪e, ω⟫⁴ dσ / 3`, by
`(a + b)⁴ + (a - b)⁴ = 2a⁴ + 2b⁴ + 12a²b²`. -/
private theorem integral_inner_sq_mul_inner_sq_toSphere_aux {e : E} (he : ‖e‖ = 1) (u v : E) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ 2 * ⟪v, (ω : E)⟫ ^ 2 ∂μ.toSphere =
      (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪u, v⟫ ^ 2) * (∫ ω, ⟪e, (ω : E)⟫ ^ 4 ∂μ.toSphere) / 3 := by
  have h : ∀ ω : sphere (0 : E) 1, ⟪u, (ω : E)⟫ ^ 2 * ⟪v, (ω : E)⟫ ^ 2 =
      (⟪u + v, (ω : E)⟫ ^ 4 + ⟪u - v, (ω : E)⟫ ^ 4 - 2 * ⟪u, (ω : E)⟫ ^ 4 -
        2 * ⟪v, (ω : E)⟫ ^ 4) / 12 := fun ω ↦ by
    rw [inner_add_left, inner_sub_left]; ring
  simp_rw [h]
  rw [integral_div,
    integral_sub (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_),
    integral_sub (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_),
    integral_add (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_),
    integral_const_mul, integral_const_mul]
  · rw [integral_inner_pow_toSphere_eq_norm_pow_mul μ he (u + v),
      integral_inner_pow_toSphere_eq_norm_pow_mul μ he (u - v),
      integral_inner_pow_toSphere_eq_norm_pow_mul μ he u,
      integral_inner_pow_toSphere_eq_norm_pow_mul μ he v]
    have h4 : ∀ w : E, ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := fun w ↦ by ring
    rw [h4 (u + v), h4 (u - v), h4 u, h4 v, norm_add_sq_real, norm_sub_sq_real]
    ring
  all_goals fun_prop

/-- `∑ᵢ ∑ⱼ (1 + 2 δᵢⱼ) = d (d + 2)`. -/
private theorem sum_sum_one_add_two_ite {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ i : ι, ∑ j : ι, (1 + 2 * (if i = j then (1 : ℝ) else 0)) =
      Fintype.card ι * (Fintype.card ι + 2) := by
  simp [Finset.sum_add_distrib, mul_add, mul_comm]

/-- **The fourth moment of the sphere measure**: `∫ ⟪u, ω⟫⁴ dσ = 3 ‖u‖⁴ |S| / (d (d + 2))`. -/
theorem integral_inner_pow_four_toSphere (u : E) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ 4 ∂μ.toSphere =
      3 * ‖u‖ ^ 4 * μ.toSphere.real univ / (finrank ℝ E * (finrank ℝ E + 2)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  classical
  set b := stdOrthonormalBasis ℝ E
  set e := b ⟨0, Module.finrank_pos⟩
  have he : ‖e‖ = 1 := b.norm_eq_one _
  set m := ∫ ω, ⟪e, (ω : E)⟫ ^ 4 ∂μ.toSphere
  have hint : ∀ i j, Integrable (fun ω : sphere (0 : E) 1 ↦ ⟪b i, (ω : E)⟫ ^ 2 *
      ⟪b j, (ω : E)⟫ ^ 2) μ.toSphere := fun i j ↦ Continuous.integrable_toSphere μ (by fun_prop)
  have hsum : ∑ i, ∑ j, ∫ ω, ⟪b i, (ω : E)⟫ ^ 2 * ⟪b j, (ω : E)⟫ ^ 2 ∂μ.toSphere =
      μ.toSphere.real univ := by
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    simp_rw [← Finset.sum_mul_sum, sum_inner_sq_eq_one, one_mul]
    simp
  have hterm : ∀ i j, ∫ ω, ⟪b i, (ω : E)⟫ ^ 2 * ⟪b j, (ω : E)⟫ ^ 2 ∂μ.toSphere =
      (1 + 2 * (if i = j then 1 else 0)) * (m / 3) := fun i j ↦ by
    rw [integral_inner_sq_mul_inner_sq_toSphere_aux μ he, b.norm_eq_one, b.norm_eq_one,
      b.inner_eq_ite]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_mul, sum_sum_one_add_two_ite, Fintype.card_fin] at hsum
  have hd : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [integral_inner_pow_toSphere_eq_norm_pow_mul μ he u, ← hsum]
  change ‖u‖ ^ 4 * m = _
  field_simp

/-- **The mixed fourth moment**: `∫ ⟪u, ω⟫² ⟪v, ω⟫² dσ = (‖u‖² ‖v‖² + 2⟪u, v⟫²) |S| / (d (d + 2))`.
-/
theorem integral_inner_sq_mul_inner_sq_toSphere (u v : E) :
    ∫ ω, ⟪u, (ω : E)⟫ ^ 2 * ⟪v, (ω : E)⟫ ^ 2 ∂μ.toSphere =
      (‖u‖ ^ 2 * ‖v‖ ^ 2 + 2 * ⟪u, v⟫ ^ 2) * μ.toSphere.real univ /
        (finrank ℝ E * (finrank ℝ E + 2)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [(Measure.toSphere_eq_zero_iff μ).2 hE]
  obtain ⟨e, he⟩ : ∃ e : E, ‖e‖ = 1 := exists_norm_eq E zero_le_one
  rw [integral_inner_sq_mul_inner_sq_toSphere_aux μ he, integral_inner_pow_four_toSphere, he]
  ring

/-- **The fourth moment, multilinear form**:
`∫ ⟪u, ω⟫ ⟪v, ω⟫ ⟪w, ω⟫ ⟪z, ω⟫ dσ = (⟪u, v⟫⟪w, z⟫ + ⟪u, w⟫⟪v, z⟫ + ⟪u, z⟫⟪v, w⟫) |S| / (d (d + 2))`,
by `16abcd = ((a + b)² - (a - b)²)((c + d)² - (c - d)²)`. -/
theorem integral_inner_mul_inner_mul_inner_mul_inner_toSphere (u v w z : E) :
    ∫ ω, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ * ⟪w, (ω : E)⟫ * ⟪z, (ω : E)⟫ ∂μ.toSphere =
      (⟪u, v⟫ * ⟪w, z⟫ + ⟪u, w⟫ * ⟪v, z⟫ + ⟪u, z⟫ * ⟪v, w⟫) * μ.toSphere.real univ /
        (finrank ℝ E * (finrank ℝ E + 2)) := by
  set P : E → E → ℝ := fun x y ↦ ∫ ω, ⟪x, (ω : E)⟫ ^ 2 * ⟪y, (ω : E)⟫ ^ 2 ∂μ.toSphere
  have h : ∀ ω : sphere (0 : E) 1, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ * ⟪w, (ω : E)⟫ * ⟪z, (ω : E)⟫ =
      (⟪u + v, (ω : E)⟫ ^ 2 * ⟪w + z, (ω : E)⟫ ^ 2 - ⟪u + v, (ω : E)⟫ ^ 2 * ⟪w - z, (ω : E)⟫ ^ 2
        - ⟪u - v, (ω : E)⟫ ^ 2 * ⟪w + z, (ω : E)⟫ ^ 2
        + ⟪u - v, (ω : E)⟫ ^ 2 * ⟪w - z, (ω : E)⟫ ^ 2) / 16 := fun ω ↦ by
    simp only [inner_add_left, inner_sub_left]; ring
  have hP : ∫ ω, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ * ⟪w, (ω : E)⟫ * ⟪z, (ω : E)⟫ ∂μ.toSphere =
      (P (u + v) (w + z) - P (u + v) (w - z) - P (u - v) (w + z) + P (u - v) (w - z)) / 16 := by
    simp_rw [h]
    rw [integral_div,
      integral_add (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_),
      integral_sub (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_),
      integral_sub (Continuous.integrable_toSphere μ ?_) (Continuous.integrable_toSphere μ ?_)]
    all_goals fun_prop
  simp only [hP, P, integral_inner_sq_mul_inner_sq_toSphere, norm_add_sq_real, norm_sub_sq_real,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

end MeasureTheory

/-! ### Coordinate forms -/

namespace OrthonormalBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- **The second moments in an orthonormal basis**: `∫ ωᵢ ωⱼ dσ = δᵢⱼ |S| / d`, with
`ωᵢ = ⟪bᵢ, ω⟫`. -/
theorem integral_inner_mul_inner_toSphere (i j : ι) :
    ∫ ω, ⟪b i, (ω : E)⟫ * ⟪b j, (ω : E)⟫ ∂μ.toSphere =
      (if i = j then 1 else 0) * μ.toSphere.real univ / finrank ℝ E := by
  rw [MeasureTheory.integral_inner_mul_inner_toSphere, b.inner_eq_ite]

/-- **The fourth moments in an orthonormal basis**:
`∫ ωᵢ ωⱼ ωₖ ωₗ dσ = (δᵢⱼ δₖₗ + δᵢₖ δⱼₗ + δᵢₗ δⱼₖ) |S| / (d (d + 2))`, with `ωᵢ = ⟪bᵢ, ω⟫`. -/
theorem integral_inner_mul_inner_mul_inner_mul_inner_toSphere (i j k l : ι) :
    ∫ ω, ⟪b i, (ω : E)⟫ * ⟪b j, (ω : E)⟫ * ⟪b k, (ω : E)⟫ * ⟪b l, (ω : E)⟫ ∂μ.toSphere =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * μ.toSphere.real univ /
        (finrank ℝ E * (finrank ℝ E + 2)) := by
  rw [MeasureTheory.integral_inner_mul_inner_mul_inner_mul_inner_toSphere]
  simp only [b.inner_eq_ite]

end OrthonormalBasis

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : Measure (EuclideanSpace ℝ ι))
  [ν.IsAddHaarMeasure]

/-- **The second moments in coordinates**: `∫ ωᵢ ωⱼ dσ = δᵢⱼ |S| / d` on the unit sphere of
`ℝ^ι`, `d = card ι`. -/
theorem integral_apply_mul_apply_toSphere (i j : ι) :
    ∫ ω, (ω : EuclideanSpace ℝ ι) i * (ω : EuclideanSpace ℝ ι) j ∂ν.toSphere =
      (if i = j then 1 else 0) * ν.toSphere.real univ / Fintype.card ι := by
  simpa only [EuclideanSpace.basisFun_inner, finrank_euclideanSpace] using
    (EuclideanSpace.basisFun ι ℝ).integral_inner_mul_inner_toSphere ν i j

/-- **The fourth moments in coordinates**:
`∫ ωᵢ ωⱼ ωₖ ωₗ dσ = (δᵢⱼ δₖₗ + δᵢₖ δⱼₗ + δᵢₗ δⱼₖ) |S| / (d (d + 2))` on the unit sphere of `ℝ^ι`,
`d = card ι`; for `d = 4`, the moments `(δδ + δδ + δδ) / 24` of the average over `S³` in
`lem:angular-coefficient` of the Balaban supplement. -/
theorem integral_apply_mul_apply_mul_apply_mul_apply_toSphere (i j k l : ι) :
    ∫ ω, (ω : EuclideanSpace ℝ ι) i * (ω : EuclideanSpace ℝ ι) j * (ω : EuclideanSpace ℝ ι) k *
        (ω : EuclideanSpace ℝ ι) l ∂ν.toSphere =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) * ν.toSphere.real univ /
        (Fintype.card ι * (Fintype.card ι + 2)) := by
  simpa only [EuclideanSpace.basisFun_inner, finrank_euclideanSpace] using
    (EuclideanSpace.basisFun ι ℝ).integral_inner_mul_inner_mul_inner_mul_inner_toSphere ν i j k l

end EuclideanSpace

/-! ### Averages over the sphere -/

namespace MeasureTheory

variable [Nontrivial E]

/-- The sphere of a nontrivial space has positive measure: `0 < |S|`. -/
theorem Measure.toSphere_real_univ_pos : 0 < μ.toSphere.real univ := by
  rw [toSphere_real_apply_univ, measureReal_def]
  exact mul_pos (Nat.cast_pos.2 finrank_pos)
    (ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne)

/-- The sphere of a nontrivial space has nonzero measure: `|S| ≠ 0`. -/
theorem Measure.toSphere_real_univ_ne_zero : μ.toSphere.real univ ≠ 0 :=
  (μ.toSphere_real_univ_pos).ne'

/-- **The second moment of the uniform average over the sphere**:
`⨍ ⟪u, ω⟫ ⟪v, ω⟫ dσ = ⟪u, v⟫ / d`. -/
theorem average_inner_mul_inner_toSphere (u v : E) :
    ⨍ ω, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ ∂μ.toSphere = ⟪u, v⟫ / finrank ℝ E := by
  rw [average_eq, integral_inner_mul_inner_toSphere, smul_eq_mul, mul_div_right_comm,
    mul_left_comm, inv_mul_cancel₀ μ.toSphere_real_univ_ne_zero, mul_one]

/-- **The fourth moment of the uniform average over the sphere**:
`⨍ ⟪u, ω⟫ ⟪v, ω⟫ ⟪w, ω⟫ ⟪z, ω⟫ dσ = (⟪u, v⟫⟪w, z⟫ + ⟪u, w⟫⟪v, z⟫ + ⟪u, z⟫⟪v, w⟫) / (d (d + 2))`.
-/
theorem average_inner_mul_inner_mul_inner_mul_inner_toSphere (u v w z : E) :
    ⨍ ω, ⟪u, (ω : E)⟫ * ⟪v, (ω : E)⟫ * ⟪w, (ω : E)⟫ * ⟪z, (ω : E)⟫ ∂μ.toSphere =
      (⟪u, v⟫ * ⟪w, z⟫ + ⟪u, w⟫ * ⟪v, z⟫ + ⟪u, z⟫ * ⟪v, w⟫) /
        (finrank ℝ E * (finrank ℝ E + 2)) := by
  rw [average_eq, integral_inner_mul_inner_mul_inner_mul_inner_toSphere, smul_eq_mul,
    mul_div_right_comm, mul_left_comm, inv_mul_cancel₀ μ.toSphere_real_univ_ne_zero, mul_one]

end MeasureTheory

namespace OrthonormalBasis

variable [Nontrivial E] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- **The averages `⟨ωᵢ ωⱼ⟩ = δᵢⱼ / d`** over the sphere, with `ωᵢ = ⟪bᵢ, ω⟫`. -/
theorem average_inner_mul_inner_toSphere (i j : ι) :
    ⨍ ω, ⟪b i, (ω : E)⟫ * ⟪b j, (ω : E)⟫ ∂μ.toSphere =
      (if i = j then 1 else 0) / finrank ℝ E := by
  rw [MeasureTheory.average_inner_mul_inner_toSphere, b.inner_eq_ite]

/-- **The averages `⟨ωᵢ ωⱼ ωₖ ωₗ⟩ = (δᵢⱼ δₖₗ + δᵢₖ δⱼₗ + δᵢₗ δⱼₖ) / (d (d + 2))`** over the
sphere, with `ωᵢ = ⟪bᵢ, ω⟫`. -/
theorem average_inner_mul_inner_mul_inner_mul_inner_toSphere (i j k l : ι) :
    ⨍ ω, ⟪b i, (ω : E)⟫ * ⟪b j, (ω : E)⟫ * ⟪b k, (ω : E)⟫ * ⟪b l, (ω : E)⟫ ∂μ.toSphere =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) /
        (finrank ℝ E * (finrank ℝ E + 2)) := by
  rw [MeasureTheory.average_inner_mul_inner_mul_inner_mul_inner_toSphere]
  simp only [b.inner_eq_ite]

end OrthonormalBasis

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (ν : Measure (EuclideanSpace ℝ ι))
  [ν.IsAddHaarMeasure]

/-- **The averages `⟨ωᵢ ωⱼ⟩ = δᵢⱼ / d`** over the unit sphere of `ℝ^ι`, `d = card ι`; for
`d = 4`, the moments `δ / 4` of `lem:angular-coefficient` of the Balaban supplement. -/
theorem average_apply_mul_apply_toSphere (i j : ι) :
    ⨍ ω, (ω : EuclideanSpace ℝ ι) i * (ω : EuclideanSpace ℝ ι) j ∂ν.toSphere =
      (if i = j then 1 else 0) / Fintype.card ι := by
  simpa only [EuclideanSpace.basisFun_inner, finrank_euclideanSpace] using
    (EuclideanSpace.basisFun ι ℝ).average_inner_mul_inner_toSphere ν i j

/-- **The averages `⟨ωᵢ ωⱼ ωₖ ωₗ⟩ = (δᵢⱼ δₖₗ + δᵢₖ δⱼₗ + δᵢₗ δⱼₖ) / (d (d + 2))`** over the unit
sphere of `ℝ^ι`, `d = card ι`; for `d = 4`, the moments `(δδ + δδ + δδ) / 24` of
`lem:angular-coefficient` of the Balaban supplement. -/
theorem average_apply_mul_apply_mul_apply_mul_apply_toSphere (i j k l : ι) :
    ⨍ ω, (ω : EuclideanSpace ℝ ι) i * (ω : EuclideanSpace ℝ ι) j * (ω : EuclideanSpace ℝ ι) k *
        (ω : EuclideanSpace ℝ ι) l ∂ν.toSphere =
      ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
        (if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0)) /
        (Fintype.card ι * (Fintype.card ι + 2)) := by
  simpa only [EuclideanSpace.basisFun_inner, finrank_euclideanSpace] using
    (EuclideanSpace.basisFun ι ℝ).average_inner_mul_inner_mul_inner_mul_inner_toSphere ν i j k l

end EuclideanSpace

/-! ### Shell forms -/

namespace MeasureTheory

/-- **The second moment on a shell, bilinear form**:
`∫_{a < ‖x‖ ≤ b} ⟪u, x⟫ ⟪v, x⟫ / ‖x‖^{d+2} dμ = ⟪u, v⟫ |S| / d · log (b / a)` for `0 < a ≤ b`. -/
theorem setIntegral_preimage_norm_Ioc_inner_mul_inner_div_norm_pow {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (u v : E) :
    ∫ x in norm ⁻¹' Ioc a b, ⟪u, x⟫ * ⟪v, x⟫ / ‖x‖ ^ (finrank ℝ E + 2) ∂μ =
      ⟪u, v⟫ * μ.toSphere.real univ / finrank ℝ E * Real.log (b / a) := by
  simp_rw [div_eq_inv_mul (_ * ⟪v, _⟫), ← smul_eq_mul (a := (‖_‖ ^ _)⁻¹)]
  rw [setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous μ ha hab fun ω _ r _ ↦ by
    simp only [real_inner_smul_right, smul_eq_mul]; ring,
    integral_inner_mul_inner_toSphere, smul_eq_mul, mul_comm]

/-- **The second moment on a shell**:
`∫_{a < ‖x‖ ≤ b} ⟪u, x⟫² / ‖x‖^{d+2} dμ = ‖u‖² |S| / d · log (b / a)` for `0 < a ≤ b`. -/
theorem setIntegral_preimage_norm_Ioc_inner_sq_div_norm_pow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (u : E) :
    ∫ x in norm ⁻¹' Ioc a b, ⟪u, x⟫ ^ 2 / ‖x‖ ^ (finrank ℝ E + 2) ∂μ =
      ‖u‖ ^ 2 * μ.toSphere.real univ / finrank ℝ E * Real.log (b / a) := by
  simp_rw [sq ⟪u, _⟫]
  rw [setIntegral_preimage_norm_Ioc_inner_mul_inner_div_norm_pow μ ha hab,
    real_inner_self_eq_norm_sq]

/-- **The fourth moments on a shell**:
`∫_{a < ‖x‖ ≤ b} ⟪u, x⟫ ⟪v, x⟫ ⟪w, x⟫ ⟪z, x⟫ / ‖x‖^{d+4} dμ
  = (⟪u, v⟫⟪w, z⟫ + ⟪u, w⟫⟪v, z⟫ + ⟪u, z⟫⟪v, w⟫) |S| / (d (d + 2)) · log (b / a)`. -/
theorem setIntegral_preimage_norm_Ioc_inner_mul_inner_mul_inner_mul_inner_div_norm_pow {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (u v w z : E) :
    ∫ x in norm ⁻¹' Ioc a b, ⟪u, x⟫ * ⟪v, x⟫ * ⟪w, x⟫ * ⟪z, x⟫ / ‖x‖ ^ (finrank ℝ E + 4) ∂μ =
      (⟪u, v⟫ * ⟪w, z⟫ + ⟪u, w⟫ * ⟪v, z⟫ + ⟪u, z⟫ * ⟪v, w⟫) * μ.toSphere.real univ /
        (finrank ℝ E * (finrank ℝ E + 2)) * Real.log (b / a) := by
  simp_rw [div_eq_inv_mul (_ * ⟪z, _⟫), ← smul_eq_mul (a := (‖_‖ ^ _)⁻¹)]
  rw [setIntegral_preimage_norm_Ioc_inv_norm_pow_smul_of_homogeneous μ ha hab fun ω _ r _ ↦ by
    simp only [real_inner_smul_right, smul_eq_mul]; ring,
    integral_inner_mul_inner_mul_inner_mul_inner_toSphere, smul_eq_mul, mul_comm]

end MeasureTheory

/-! ### The area of the unit sphere -/

namespace InnerProductSpace

open scoped Nat

/-- **The area of the unit sphere**: `|S^{d-1}| = d π^{d/2} / Γ(d/2 + 1)` for the sphere measure
of `volume`. -/
theorem volume_toSphere_real_univ :
    (volume : Measure E).toSphere.real univ =
      finrank ℝ E * (√π ^ finrank ℝ E / Gamma (finrank ℝ E / 2 + 1)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  rw [toSphere_real_apply_univ, measureReal_def, InnerProductSpace.volume_ball,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-- **The area of the unit sphere**, as a value of the measure:
`σ(S^{d-1}) = d π^{d/2} / Γ(d/2 + 1)`. -/
theorem volume_toSphere_univ :
    (volume : Measure E).toSphere univ =
      ENNReal.ofReal (finrank ℝ E * (√π ^ finrank ℝ E / Gamma (finrank ℝ E / 2 + 1))) := by
  rw [← volume_toSphere_real_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The area of the unit sphere in even dimension** `d = 2k`: `|S^{2k-1}| = 2k π^k / k!`. -/
theorem volume_toSphere_real_univ_of_dim_even {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    (volume : Measure E).toSphere.real univ = 2 * k * π ^ k / k ! := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain rfl : k = 0 := by rw [finrank_zero_of_subsingleton] at hk; omega
    simp [finrank_zero_of_subsingleton]
  rw [toSphere_real_apply_univ, measureReal_def, volume_ball_of_dim_even hk, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), hk, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]

/-- **The area of the unit sphere in odd dimension** `d = 2k + 1`:
`|S^{2k}| = (2k + 1) π^k 2^{k+1} / (2k + 1)!!`. -/
theorem volume_toSphere_real_univ_of_dim_odd {k : ℕ} (hk : finrank ℝ E = 2 * k + 1) :
    (volume : Measure E).toSphere.real univ =
      (2 * k + 1) * (π ^ k * 2 ^ (k + 1) / (2 * k + 1)‼) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rw [toSphere_real_apply_univ, measureReal_def, volume_ball_of_dim_odd hk, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), hk]
  push_cast
  rfl

/-- **The area of the unit sphere `S³`** of a four-dimensional space is `2π²`. -/
theorem volume_toSphere_real_univ_of_finrank_eq_four (h : finrank ℝ E = 4) :
    (volume : Measure E).toSphere.real univ = 2 * π ^ 2 := by
  rw [volume_toSphere_real_univ_of_dim_even (k := 2) (by omega), Nat.factorial_two,
    Nat.cast_ofNat]
  ring

end InnerProductSpace
