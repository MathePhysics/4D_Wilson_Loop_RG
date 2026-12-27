module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Square
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# Holomorphic estimates from the real slice

## Main statements

* `RealForm.norm_le_of_real_slice` is Core `lem:holomorphic-estimates`(v) for a real form
  of a complex normed space.
* `CoreLean.WilsonLoop.norm_le_of_real_bonds` applies it on the ball of logarithms of
  bond data with values in the complexified Lie algebra.

## Implementation notes

The square of half side one about `i` on the line `ζ ↦ x + ζ y` lies both in the domain
of part (v) and in the open ball of radius `r`. This allows either domain in applications.
The real form of the bond fields is the pointwise real form of the Lie algebra.

## References

* Core, `lem:holomorphic-estimates`(v), `def:group`(i).
-/

public section

open Complex Metric Set

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- **The real slice estimate** (Core, `lem:holomorphic-estimates`(v)). The real subspace
is the image of `e.incl`, and the norms of both components are taken in `X`. In these
coordinates the source takes `D = {x + i y | ‖x‖ < r, ‖y‖ < r}`. The hypothesis `hD` asks
only that the points of this set of norm less than `r` belong to `D`, so the open ball
itself also works. No dimension restriction or comparison of `ε` with `M` is needed. -/
theorem RealForm.norm_le_of_real_slice {E X : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (e : RealForm E X)
    {D : Set X} {g : X → Z} {r M ε : ℝ} (hr : 0 < r)
    (hD : ∀ u v : E, ‖e.incl u‖ < r → ‖e.incl v‖ < r →
      ‖e.incl u + I • e.incl v‖ < r → e.incl u + I • e.incl v ∈ D)
    (hg : DifferentiableOn ℂ g D) (hM : ∀ z ∈ D, ‖g z‖ ≤ M)
    (hε : ∀ u : E, ‖e.incl u‖ < r → ‖g (e.incl u)‖ ≤ ε)
    {x y : E} (hx : ‖e.incl x‖ ≤ r / 4) (hy : ‖e.incl y‖ ≤ r / 4) :
    ‖g (e.incl x + I • e.incl y)‖ ≤ M ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  have real_bound (t : ℝ) (ht : |t| ≤ 1) : ‖e.incl (x + t • y)‖ < r := by
    rw [map_add, map_smul]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_of_le_one_left (norm_nonneg (e.incl y)) ht]
  have mem (z : ℂ) (hu : |z.re| ≤ 1) (hv : |z.im| ≤ 1) :
      e.incl x + (I + z) • e.incl y ∈ D := by
    have hz : ‖z‖ < 2 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      linarith [sq_norm_sub_sq_re z, (sq_le_one_iff_abs_le_one _).mpr hu,
        (sq_le_one_iff_abs_le_one _).mpr hv]
    have hζ : ‖I + z‖ < 3 := (norm_add_le _ _).trans_lt (by rw [norm_I]; linarith)
    have hball : ‖e.incl x + (I + z) • e.incl y‖ < r := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul]
      linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg (I + z)),
        mul_lt_mul_of_pos_right hζ hr]
    rw [e.smul_incl, e.equiv_apply, ← add_assoc, ← map_add] at hball ⊢
    refine hD _ _ (real_bound _ (by simpa)) ?_ hball
    rw [map_smul, norm_smul, Real.norm_eq_abs, add_im, I_im]
    have ht : |1 + z.im| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (e.incl y))]
  refine norm_le_at_center_of_square (φ := fun ζ ↦ g (e.incl x + ζ • e.incl y))
    (c := I) (a := 1) zero_lt_one ?_ ?_ ?_
  · have hd : Differentiable ℂ (fun z : ℂ ↦ e.incl x + (I + z) • e.incl y) := by
      fun_prop
    refine (hg.comp hd.differentiableOn ?_).diffContOnCl
    intro z hz
    rw [closure_reProdIm, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hz
    exact mem z (abs_le.mpr hz.1) (abs_le.mpr hz.2)
  · intro z hu hv
    rw [e.smul_incl, e.equiv_apply]
    simpa [hv] using hε _ (real_bound z.re hu)
  · intro z hz
    apply hM
    rcases hz with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact mem z hu (by simp [hv])
    · exact mem z hu.le hv

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped Matrix.Norms.L2Operator ComplexStarModule

/-- **The estimate for logarithms of bond data** (Core, `lem:holomorphic-estimates`(v)).
For a finite set `ι` of bonds, use the sup of the operator norms on `ι → 𝔤^c`. A field is
real when each value belongs to `𝔤` (`def:group`(i)). The real and imaginary parts each
have norm at most that of the field, so a single bound on `𝔠` suffices. -/
theorem norm_le_of_real_bonds {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {ι : Type*} [Fintype ι] {g : (ι → G.lieCSubmodule hG) → Z} {r M ε : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hM : ∀ B ∈ ball 0 r, ‖g B‖ ≤ M)
    (hε : ∀ B ∈ ball 0 r, (∀ b, (B b).val ∈ G.lie) → ‖g B‖ ≤ ε)
    {𝔠 : ι → G.lieCSubmodule hG} (hc : ‖𝔠‖ ≤ r / 4) :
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
    refine le_trans ?_ ((norm_le_pi_norm 𝔠 b).trans hc)
    rw [← Submodule.norm_coe, ← Submodule.norm_coe (𝔠 b)]
    simp only [e, RealForm.pi_incl_apply, LieSpace.coe_realForm_incl_apply]
  · exact realPart.norm_le (𝔠 b).val
  · exact imaginaryPart.norm_le (𝔠 b).val

end CoreLean.WilsonLoop
