module

public import CoreLean.NearCauchy
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! # `prop:near-pairs`, NP14: the remainder of the first order along a segment

Proof of `prop:near-pairs`, `eq:near-linear-quadratic`: "`𝐫_τ ≔ 𝐡_τ − τℓ = ∫_0^τ(τ − s)D²𝓗(sB(0))[B(0), B(0)]ds`", and
its bound by the bound of the second derivative.

The form used (`first_order_remainder`): let `φ` be holomorphic at the points `sv`, `s ∈ [0, 1]`, with `φ(0) = 0`, `L` a
continuous linear map, and `‖L(D²φ(sv)[v, v])‖ ⩽ M` for `s ∈ [0, 1]`. Then `‖L(φ(τv)) − τL(Dφ(0)v)‖ ⩽ Mτ²` for
`τ ∈ [0, 1]`: by the mean-value inequality, `‖L(Dφ(tv)v) − L(Dφ(0)v)‖ ⩽ Mt`, and again for `t ↦ L(φ(tv)) − tL(Dφ(0)v)`,
whose derivative is `L(Dφ(tv)v) − L(Dφ(0)v)` (`norm_image_sub_le_of_norm_deriv_le_segment'`).
* `hasDerivAt_line`, `first_order_remainder`. -/

open Set

noncomputable section

namespace CoreLean
namespace NearCauchy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The derivative of `t ↦ ψ(t·v)` on the real line, for `ψ` complex differentiable at `t·v`. -/
theorem hasDerivAt_line (ψ : E → F) (v : E) (t : ℝ) (hψ : DifferentiableAt ℂ ψ ((t : ℂ) • v)) :
    HasDerivAt (fun s : ℝ => ψ ((s : ℂ) • v)) (fderiv ℂ ψ ((t : ℂ) • v) v) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) • v) v t := by
    have := ((hasDerivAt_id t).ofReal_comp).smul_const v
    simpa using this
  exact (hψ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h1

/-- **The remainder of the first order along a segment** (see the module documentation). -/
theorem first_order_remainder {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace F]
    (φ : E → F) (v : E) (hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → AnalyticAt ℂ φ ((s : ℂ) • v)) (hφ0 : φ 0 = 0)
    (L : F →L[ℂ] H) {M : ℝ} (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖L (fderiv ℂ (fderiv ℂ φ) ((s : ℂ) • v) v v)‖ ≤ M)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    ‖L (φ ((τ : ℂ) • v)) - (τ : ℂ) • L (fderiv ℂ φ 0 v)‖ ≤ M * τ ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl zero_le_one)
  -- the first derivative along the segment
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => L (fderiv ℂ φ ((s : ℂ) • v) v))
      (L (fderiv ℂ (fderiv ℂ φ) ((t : ℂ) • v) v v)) t := fun t ht => by
    have h := hasDerivAt_line (fderiv ℂ φ) v t (hφ t ht.1 ht.2).fderiv.differentiableAt
    have h2 := ((ContinuousLinearMap.apply ℂ F v).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h
    exact (L.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h2
  have hD1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖L (fderiv ℂ φ ((t : ℂ) • v) v) - L (fderiv ℂ φ ((0 : ℝ) • v) v)‖ ≤
      M * (t - 0) := by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s : ℝ => L (fderiv ℂ φ ((s : ℂ) • v) v))
      (fun t ht => (hd1 t ht).hasDerivWithinAt) (fun t ht => hM t ht.1 ht.2.le)
    intro t ht
    simpa using this t ht
  -- the remainder along the segment
  let g : ℝ → H := fun s => L (φ ((s : ℂ) • v)) - (s : ℂ) • L (fderiv ℂ φ 0 v)
  have hdg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (L (fderiv ℂ φ ((t : ℂ) • v) v) - L (fderiv ℂ φ 0 v)) t :=
    fun t ht => by
      have h := hasDerivAt_line φ v t (hφ t ht.1 ht.2).differentiableAt
      have h1 := (L.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • L (fderiv ℂ φ 0 v)) (L (fderiv ℂ φ 0 v)) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).smul_const (L (fderiv ℂ φ 0 v))
      exact h1.sub h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) τ, ‖L (fderiv ℂ φ ((t : ℂ) • v) v) - L (fderiv ℂ φ 0 v)‖ ≤ M * τ := by
    intro t ht
    have h := hD1 t ⟨ht.1, ht.2.le.trans hτ1⟩
    simp only [zero_smul, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2.le hM0)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun t ht => (hdg t ⟨ht.1, ht.2.trans hτ1⟩).hasDerivWithinAt) hbound τ ⟨hτ0, le_rfl⟩
  have hg0 : g 0 = 0 := by
    simp only [g, Complex.ofReal_zero, zero_smul, hφ0, map_zero, sub_zero]
  rw [hg0, sub_zero, sub_zero] at hmvt
  calc ‖L (φ ((τ : ℂ) • v)) - (τ : ℂ) • L (fderiv ℂ φ 0 v)‖ = ‖g τ‖ := rfl
    _ ≤ M * τ * τ := hmvt
    _ = M * τ ^ 2 := by ring

end NearCauchy
end CoreLean

end
