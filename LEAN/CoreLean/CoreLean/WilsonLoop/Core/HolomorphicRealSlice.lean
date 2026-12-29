module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealSlice
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# Holomorphic estimates from real bond data

## Main statements

* `CoreLean.WilsonLoop.norm_le_of_real_bonds` bounds a holomorphic map at a complex
  bond field in terms of its bounds on the ball and on the real fields in the ball.
* `CoreLean.WilsonLoop.norm_le_of_real_bonds_exp`: the case of an exponentially small bound on the
  real fields.

## Implementation notes

Apply `RealForm.norm_le_of_real_slice` to the pointwise real form of the Lie algebra.
The real and imaginary parts are the Hermitian components of each matrix.

## References

* Core, `lem:holomorphic-estimates`(v), `def:group`(i), `prop:wilson-local-complex`.
-/

public section

open Complex Metric

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped Matrix.Norms.L2Operator ComplexStarModule

/-- **The estimate for logarithms of bond data** (Core, `lem:holomorphic-estimates`(v)).
For a finite set `ι` of bonds, use the sup of the operator norms on `ι → 𝔤^c`. A field is
real when each value belongs to `𝔤` (`def:group`(i)). The sup norms of the real and imaginary
parts of `𝔠` are bounded separately, as in part (v). -/
theorem norm_le_of_real_bonds {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {ι : Type*} [Fintype ι] {g : (ι → G.lieCSubmodule hG) → Z} {r M ε : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hM : ∀ B ∈ ball 0 r, ‖g B‖ ≤ M)
    (hε : ∀ B ∈ ball 0 r, (∀ b, (B b).val ∈ G.lie) → ‖g B‖ ≤ ε)
    {𝔠 : ι → G.lieCSubmodule hG}
    (hRe : ‖fun b ↦ ℜ (𝔠 b).val‖ ≤ r / 4) (hIm : ‖fun b ↦ ℑ (𝔠 b).val‖ ≤ r / 4) :
    ‖g 𝔠‖ ≤ M ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  let e := RealForm.pi fun _ : ι ↦ LieSpace.realForm hG
  let x : ι → LieSpace hG := fun b ↦ LieSpace.mk _ (realPart_mem_lie (𝔠 b).property)
  let y : ι → LieSpace hG := fun b ↦ LieSpace.mk _ (imaginaryPart_mem_lie (𝔠 b).property)
  have he : e.incl x + I • e.incl y = 𝔠 := by
    funext b
    apply Subtype.ext
    simp only [Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower,
      e, RealForm.pi_incl_apply, LieSpace.coe_realForm_incl_apply, x, y, LieSpace.val_mk]
    exact realPart_add_I_smul_imaginaryPart _
  rw [← he]
  refine e.norm_le_of_real_slice hr (fun _ _ _ _ hz ↦ mem_ball_zero_iff.mpr hz) hg hM
    (fun u hu ↦ hε _ (mem_ball_zero_iff.mpr hu) ?_) ?_ ?_
  · intro b
    simp only [e, RealForm.pi_incl_apply, LieSpace.coe_realForm_incl_apply]
    exact LieSpace.val_mem _
  all_goals
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun b ↦ ?_
    rw [← Submodule.norm_coe]
    simp only [e, RealForm.pi_incl_apply, LieSpace.coe_realForm_incl_apply, x, y, LieSpace.val_mk]
  · exact (norm_le_pi_norm _ b).trans hRe
  · exact (norm_le_pi_norm _ b).trans hIm

/-- The estimate on the real slice for a bound `2q` on the polydisc and `C₀qe^{-x}` at the real
points (Core, `lem:holomorphic-estimates`(iv), (v)). -/
private theorem rpow_mul_rpow_exp_le {q C₀ x : ℝ} (hq : 0 ≤ q) (hC₀ : 0 ≤ C₀) :
    (2 * q) ^ (3 / 4 : ℝ) * (C₀ * q * Real.exp (-x)) ^ (1 / 4 : ℝ) ≤
      (2 + C₀) * q * Real.exp (-(x / 4)) := by
  have hy : 0 ≤ (2 + C₀) * q := by positivity
  calc _ ≤ ((2 + C₀) * q) ^ (3 / 4 : ℝ) * ((2 + C₀) * q * Real.exp (-x)) ^ (1 / 4 : ℝ) := by
        gcongr <;> linarith
    _ = ((2 + C₀) * q) ^ (3 / 4 : ℝ) * ((2 + C₀) * q) ^ (1 / 4 : ℝ) * Real.exp (-(x / 4)) := by
        rw [Real.mul_rpow hy (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc]
        congr 3
        ring
    _ = _ := by
        rw [← Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)]
        norm_num

/-- **The estimate on the real slice for an exponentially small bound** (Core,
`lem:holomorphic-estimates`(v)): if `g` is holomorphic on the ball of the radius `r`, at most `2q`
there, and at most `C₀qe^{-x}` at the real fields, then it is at most `(2 + C₀)qe^{-x/4}` on the
ball of the radius `r/4`. -/
theorem norm_le_of_real_bonds_exp {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {ι : Type*} [Fintype ι] {g : (ι → G.lieCSubmodule hG) → Z} {r q C₀ x : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r)) (hq : 0 ≤ q) (hC₀ : 0 ≤ C₀)
    (hM : ∀ B ∈ ball 0 r, ‖g B‖ ≤ 2 * q)
    (hε : ∀ B ∈ ball 0 r, (∀ b, (B b).val ∈ G.lie) → ‖g B‖ ≤ C₀ * q * Real.exp (-x))
    {𝔠 : ι → G.lieCSubmodule hG} (h𝔠 : ‖𝔠‖ ≤ r / 4) :
    ‖g 𝔠‖ ≤ (2 + C₀) * q * Real.exp (-(x / 4)) := by
  have hpart (f : Matrix (Fin N) (Fin N) ℂ → selfAdjoint (Matrix (Fin N) (Fin N) ℂ))
      (hf : ∀ Y, ‖f Y‖ ≤ ‖Y‖) : ‖fun b ↦ f (𝔠 b).val‖ ≤ r / 4 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦
      (hf _).trans ((norm_le_pi_norm 𝔠 b).trans h𝔠)
  exact (norm_le_of_real_bonds hr hg hM hε (hpart _ realPart.norm_le)
    (hpart _ imaginaryPart.norm_le)).trans (rpow_mul_rpow_exp_le hq hC₀)

end CoreLean.WilsonLoop
