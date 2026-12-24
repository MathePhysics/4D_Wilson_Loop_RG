module

public import CoreLean.KernelInverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # The inverse of a coercive real matrix with exponentially decaying entries

The scalar case of `lem:kernel-inverse` (`KernelInverse.kernel_inverse` with the values in `ℂ`): a real matrix `Γ`
on a finite set with `x·Γx ≥ γ|x|²` and `|Γ_{ij}| ≤ κe^{−δd(i, j)}` is invertible and
`|Γ⁻¹_{ij}| ≤ (2/γ)e^{−θd(i, j)}`, `θ = min{δ/2, γδ/(6κK)}`, where `K` bounds the sums `Σ_j e^{−(δ/4)d(i, j)}`. This is
the step "the decay of the inverse" of the proof of `thm:unit-lattice`(ii). -/

open Real

namespace CoreLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar kernel of a real matrix. -/
noncomputable def scalKer (Γ : Matrix ι ι ℝ) : ι → ι → (ℂ →L[ℂ] ℂ) :=
  fun i j => ((Γ i j : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

lemma norm_scalKer (Γ : Matrix ι ι ℝ) (i j : ι) : ‖scalKer Γ i j‖ = |Γ i j| := by
  simp only [scalKer, norm_smul, Complex.norm_real, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one]

lemma kerApply_scalKer (Γ : Matrix ι ι ℝ) (μ : L2 ι ℂ) (i : ι) :
    (kerApply (scalKer Γ) μ).ofLp i = ∑ j, ((Γ i j : ℝ) : ℂ) * μ.ofLp j := by
  simp [scalKer, kerApply_apply]

/-- Coercivity on the complex vectors from the coercivity on the real ones (`re⟨μ, Γμ⟩ = x·Γx + y·Γy`). -/
lemma coercive_scal (Γ : Matrix ι ι ℝ) {γ : ℝ}
    (hcoer : ∀ x : ι → ℝ, γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Γ.mulVec x)) (μ : L2 ι ℂ) :
    γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKer Γ) μ)) := by
  set x : ι → ℝ := fun i => (μ.ofLp i).re with hx
  set y : ι → ℝ := fun i => (μ.ofLp i).im with hy
  have hre : RCLike.re (inner ℂ μ (kerApply (scalKer Γ) μ)) = x ⬝ᵥ (Γ.mulVec x) + y ⬝ᵥ (Γ.mulVec y) := by
    rw [PiLp.inner_apply]
    simp only [kerApply_scalKer, map_sum, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, RCLike.re_to_complex, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hx, hy]
    ring
  have hnorm : ‖μ‖ ^ 2 = ∑ i, x i ^ 2 + ∑ i, y i ^ 2 := by
    rw [norm_sq_L2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hx, hy]; ring
  rw [hre, hnorm, mul_add]
  exact add_le_add (hcoer x) (hcoer y)

/-- **The inverse of a coercive real matrix with decaying entries decays.** -/
theorem matrix_inverse_decay {Bsp : Type*} [PseudoMetricSpace Bsp] (fe : ι → Bsp)
    {δ κ γ K : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) (hγ : 0 < γ) (hK0 : 0 < K)
    (hK : ∀ i, ∑ j, Real.exp (-(δ / 4) * dist (fe i) (fe j)) ≤ K)
    (Γ : Matrix ι ι ℝ) (hent : ∀ i j, |Γ i j| ≤ κ * Real.exp (-δ * dist (fe i) (fe j)))
    (hcoer : ∀ x : ι → ℝ, γ * ∑ i, x i ^ 2 ≤ x ⬝ᵥ (Γ.mulVec x)) :
    IsUnit Γ ∧ ∀ i j, |Γ⁻¹ i j| ≤
      2 / γ * Real.exp (-(min (δ / 2) (min (δ / 2) (γ * δ / (6 * κ * K)))) * dist (fe i) (fe j)) := by
  -- invertibility: `Γx = 0` forces `x = 0`
  have hinj : Function.Injective Γ.mulVec := by
    intro x x' hxx'
    have h0 : Γ.mulVec (x - x') = 0 := by rw [Matrix.mulVec_sub, hxx', sub_self]
    have hc := hcoer (x - x')
    rw [h0, dotProduct_zero] at hc
    have hs : ∑ i, (x - x') i ^ 2 = 0 := by
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((x - x') i)
      nlinarith
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ((x - x') i)).1 hs i (Finset.mem_univ i)
    have := pow_eq_zero_iff (two_ne_zero) |>.1 this
    simpa [sub_eq_zero] using this
  have hU : IsUnit Γ := Matrix.mulVec_injective_iff_isUnit.1 hinj
  refine ⟨hU, ?_⟩
  have hdet : IsUnit Γ.det := (Matrix.isUnit_iff_isUnit_det Γ).1 hU
  obtain ⟨-, hsol⟩ := kernel_inverse fe hδ hκ hγ (half_pos hδ) hK0 hK (scalKer Γ) 0
    (fun i j => by rw [norm_scalKer]; exact hent i j) (coercive_scal Γ hcoer)
    (fun y θ _ _ μ => by
      have h0 : kerApply (conjKer θ (fun c => dist (fe c) y) (0 : ι → ι → (ℂ →L[ℂ] ℂ))) μ = 0 := by
        ext c; simp [conjKer, kerApply_apply]
      rw [h0, norm_zero]; positivity)
  intro i j
  set u : L2 ι ℂ := WithLp.toLp 2 fun k => ((Γ⁻¹ k j : ℝ) : ℂ) with hu
  have hku : kerApply (scalKer Γ + 0) u = single j 1 := by
    rw [add_zero]
    ext i'
    rw [kerApply_scalKer]
    have hm := congrFun (congrFun (Matrix.mul_nonsing_inv Γ hdet) i') j
    simp only [Matrix.mul_apply, Matrix.one_apply] at hm
    simp only [hu, WithLp.ofLp_toLp, single, Pi.single_apply]
    have : (∑ k, ((Γ i' k : ℝ) : ℂ) * ((Γ⁻¹ k j : ℝ) : ℂ)) = ((∑ k, Γ i' k * Γ⁻¹ k j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, hm]
    split_ifs <;> simp
  have h := hsol i j u 1 hku
  simp only [hu, WithLp.ofLp_toLp, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one] at h
  exact h

end CoreLean
