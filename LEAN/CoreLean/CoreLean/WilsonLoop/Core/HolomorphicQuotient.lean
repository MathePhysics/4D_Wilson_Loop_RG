module

public import CoreLean.HolomorphicEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic

/-!
# The mixed variation of a quotient of holomorphic families of units

`lem:holomorphic-estimates`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds a
holomorphic function of two variables which vanishes when one of them does by the product of the
two sizes (upstream's `CoreLean.RelativeAverage.holomorphic_estimates`).  This file applies it to
the quotients `D(x, y) D(0, y)⁻¹` of a holomorphic family of units of a normed algebra.

## Main statements

* `CoreLean.WilsonLoop.norm_quotient_sub_quotient_le`: the quotients at `y` and at `0` differ by at
  most `12 q ‖x‖‖y‖/ϱ²`, for a family within `q ≤ 1/8` of a unit on the balls of radius `ϱ`.

## References

* Core, `lem:holomorphic-estimates`(i), `prop:wilson-local-complex` (its proof, Step 1).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **The mixed variation of a quotient of holomorphic families of units** (Core,
`lem:holomorphic-estimates`(i), as used in the proof of `prop:wilson-local-complex`, Step 1): if `D`
is holomorphic on the product of the balls of radius `ϱ` and stays within `q ≤ 1/8` of a unit `E`,
then the quotients `D(x, y) D(0, y)⁻¹` at `y` and at `0` differ by at most `12 q ‖x‖‖y‖/ϱ²`. -/
theorem norm_quotient_sub_quotient_le {E₁ E₂ R : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedRing R] [NormedAlgebra ℂ R]
    {D : E₁ × E₂ → Rˣ} (E : Rˣ) {ϱ q : ℝ} (hϱ : 0 < ϱ) (hq : q ≤ 1 / 8)
    (hD : DifferentiableOn ℂ (fun p ↦ (D p : R)) (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ))
    (hE : ∀ p ∈ Metric.ball (0 : E₁) ϱ ×ˢ Metric.ball (0 : E₂) ϱ, ‖((D p * E⁻¹ : Rˣ) : R) - 1‖ ≤ q)
    {x : E₁} (hx : x ∈ Metric.ball 0 ϱ) {y : E₂} (hy : y ∈ Metric.ball 0 ϱ) :
    ‖((D (x, y) * (D (0, y))⁻¹ : Rˣ) : R) - ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R)‖ ≤
      12 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ) := by
  have h₁ : (0 : E₁) ∈ Metric.ball (0 : E₁) ϱ := Metric.mem_ball_self hϱ
  have h₂ : (0 : E₂) ∈ Metric.ball (0 : E₂) ϱ := Metric.mem_ball_self hϱ
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hE (0, 0) ⟨h₁, h₂⟩)
  have hk {x : E₁} (hx : x ∈ Metric.ball 0 ϱ) :
      ‖((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1‖ ≤ 3 * q := by
    have h := Units.norm_mul_inv_sub_one_le _ _ (hE (x, 0) ⟨hx, h₂⟩) (hE (0, 0) ⟨h₁, h₂⟩)
      (by linarith)
    rw [← Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the difference before the division by `D(0, y)`
  have hest := (RelativeAverage.holomorphic_estimates (M := 6 * q)
    (f := fun p : E₁ × E₂ ↦ ((D p * E⁻¹ : Rˣ) : R) -
      ((D (p.1, 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, p.2) * E⁻¹ : Rˣ) : R)) hϱ hϱ ?_ ?_).1 ?_ ?_
      x hx y hy
  · have hv := Units.norm_mul_inv_sub_one_le (1 : R) _ (by simp : ‖(1 : R) - 1‖ ≤ 0)
      (hE (0, y) ⟨h₁, hy⟩) (by linarith)
    have hv' : (0 + q) / (1 - q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set f := ((D (x, y) * E⁻¹ : Rˣ) : R) -
      ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, y) * E⁻¹ : Rˣ) : R)
    have e : ((D (x, y) * (D (0, y))⁻¹ : Rˣ) : R) - ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) =
        f + f * (1 * ((D (0, y) * E⁻¹)⁻¹ : Rˣ) - 1) := by
      rw [one_mul, mul_sub, mul_one, add_sub_cancel, sub_mul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul, mul_inv_cancel_right, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left]
    rw [e]
    calc _ ≤ ‖f‖ + ‖f‖ * 1 := (norm_add_le _ _).trans (by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact hv.trans hv'))
      _ ≤ 2 * (6 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ)) := by linarith
      _ = _ := by ring
  · have hD₁ : DifferentiableOn ℂ (fun p : E₁ × E₂ ↦ (D (p.1, 0) : R))
        (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ) :=
      hD.comp (differentiable_fst.prodMk (differentiable_const _)).differentiableOn
        fun p hp ↦ ⟨hp.1, h₂⟩
    have hD₂ : DifferentiableOn ℂ (fun p : E₁ × E₂ ↦ (D (0, p.2) : R))
        (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ) :=
      hD.comp ((differentiable_const _).prodMk differentiable_snd).differentiableOn
        fun p hp ↦ ⟨h₁, hp.2⟩
    simp only [Units.val_mul]
    exact (hD.mul_const _).sub ((hD₁.mul_const _).mul (hD₂.mul_const _))
  · intro x' hx' y' hy'
    have e : ((D (x', y') * E⁻¹ : Rˣ) : R) -
        ((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, y') * E⁻¹ : Rˣ) : R) =
        (((D (x', y') * E⁻¹ : Rˣ) : R) - 1) - (((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1) -
          (((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1) * (((D (0, y') * E⁻¹ : Rˣ) : R) - 1) -
          (((D (0, y') * E⁻¹ : Rˣ) : R) - 1) := by noncomm_ring
    have h := hE (x', y') ⟨hx', hy'⟩
    have h' := hE (0, y') ⟨h₁, hy'⟩
    dsimp only
    rw [e]
    calc _ ≤ q + 3 * q + 3 * q * q + q :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add h (hk hx'))) ((norm_mul_le _ _).trans
              (mul_le_mul (hk hx') h' (norm_nonneg _) (by positivity))))) h')
      _ ≤ 6 * q := by nlinarith
  · intro x'
    simp only
    rw [← Units.val_mul, ← mul_assoc, inv_mul_cancel_right, sub_self]
  · intro y'
    simp only
    rw [mul_inv_cancel, Units.val_one, one_mul, sub_self]

end CoreLean.WilsonLoop
