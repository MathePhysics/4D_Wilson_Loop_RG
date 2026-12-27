module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Square
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealForm

/-!
# Holomorphic estimates from a real subspace

## Main statements

* `Submodule.norm_le_of_real_slice` propagates a bound on a real subspace `V` to points
  `x + I • y` with `x, y ∈ V`.
* `RealForm.norm_le_of_real_slice` specialises this to the inclusion of a real form.

## Implementation notes

Apply the square estimate to `z ↦ g (x + (I + z) • y)`. On the closed square of half side
one about zero, both components have norm at most `r / 2`. Since `‖I + z‖ < 3`, the point
also belongs to the open ball of radius `r`.

## References

* Core, `lem:holomorphic-estimates`(v).
-/

public section

open Complex Set

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- **Interpolation from a real subspace** (Core, `lem:holomorphic-estimates`(v)).
The subspace need not span `X` over `ℂ`. The domain need only contain the intersection
of the source domain with the open ball of radius `r`. The estimate holds in arbitrary
dimension, with normed space values and without assuming `ε ≤ M`. -/
theorem Submodule.norm_le_of_real_slice {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (V : Submodule ℝ X) {D : Set X} {g : X → Z} {r M ε : ℝ} (hr : 0 < r)
    (hD : ∀ u ∈ V, ∀ v ∈ V, ‖u‖ < r → ‖v‖ < r → ‖u + I • v‖ < r → u + I • v ∈ D)
    (hg : DifferentiableOn ℂ g D) (hM : ∀ z ∈ D, ‖g z‖ ≤ M)
    (hε : ∀ u ∈ V, ‖u‖ < r → ‖g u‖ ≤ ε)
    {x y : X} (hxV : x ∈ V) (hyV : y ∈ V) (hx : ‖x‖ ≤ r / 4) (hy : ‖y‖ ≤ r / 4) :
    ‖g (x + I • y)‖ ≤ M ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  have decomp (ζ : ℂ) : x + ζ • y = x + ζ.re • y + I • ζ.im • y := by
    rw [add_assoc, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, mul_comm I,
      ← add_smul, re_add_im]
  have real_mem (t : ℝ) : x + t • y ∈ V := V.add_mem hxV (V.smul_mem t hyV)
  have real_bound (t : ℝ) (ht : |t| ≤ 1) : ‖x + t • y‖ < r := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_of_le_one_left (norm_nonneg y) ht]
  have mem (z : ℂ) (hu : |z.re| ≤ 1) (hv : |z.im| ≤ 1) :
      x + (I + z) • y ∈ D := by
    have hz : ‖z‖ < 2 := by
      apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
      linarith [sq_norm_sub_sq_re z, (sq_le_one_iff_abs_le_one _).mpr hu,
        (sq_le_one_iff_abs_le_one _).mpr hv]
    have hζ : ‖I + z‖ < 3 := (norm_add_le _ _).trans_lt (by rw [norm_I]; linarith)
    have hball : ‖x + (I + z) • y‖ < r := by
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul]
      linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg (I + z)),
        mul_lt_mul_of_pos_right hζ hr]
    rw [decomp] at hball ⊢
    refine hD _ (real_mem _) _ (V.smul_mem _ hyV) (real_bound _ (by simpa)) ?_ hball
    rw [norm_smul, Real.norm_eq_abs, add_im, I_im]
    have ht : |1 + z.im| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg y)]
  rw [← add_zero I]
  refine norm_le_at_center_of_square (φ := fun z ↦ g (x + (I + z) • y))
    (a := 1) zero_lt_one ?_ ?_ ?_
  · have hd : Differentiable ℂ (fun z : ℂ ↦ x + (I + z) • y) := by fun_prop
    refine (hg.comp hd.differentiableOn ?_).diffContOnCl
    intro z hz
    rw [closure_reProdIm, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hz
    exact mem z (abs_le.mpr hz.1) (abs_le.mpr hz.2)
  · intro z hu hv
    rw [decomp]
    simpa [hv] using hε _ (real_mem _) (real_bound z.re hu)
  · intro z hz
    apply hM
    rcases hz with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact mem z hu (by simp [hv])
    · exact mem z hu.le hv

/-- **The real slice estimate** (Core, `lem:holomorphic-estimates`(v)) for a real form.
Both components are measured in `X`. The domain can be the source domain
`{x + i y | ‖x‖ < r, ‖y‖ < r}` in these coordinates or the open ball of radius `r`. -/
theorem RealForm.norm_le_of_real_slice {E X : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℂ X] (e : RealForm E X)
    {D : Set X} {g : X → Z} {r M ε : ℝ} (hr : 0 < r)
    (hD : ∀ u v : E, ‖e.incl u‖ < r → ‖e.incl v‖ < r →
      ‖e.incl u + I • e.incl v‖ < r → e.incl u + I • e.incl v ∈ D)
    (hg : DifferentiableOn ℂ g D) (hM : ∀ z ∈ D, ‖g z‖ ≤ M)
    (hε : ∀ u : E, ‖e.incl u‖ < r → ‖g (e.incl u)‖ ≤ ε)
    {x y : E} (hx : ‖e.incl x‖ ≤ r / 4) (hy : ‖e.incl y‖ ≤ r / 4) :
    ‖g (e.incl x + I • e.incl y)‖ ≤ M ^ (3 / 4 : ℝ) * ε ^ (1 / 4 : ℝ) := by
  refine e.incl.range.norm_le_of_real_slice hr ?_ hg hM ?_ ⟨x, rfl⟩ ⟨y, rfl⟩ hx hy
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact hD u v
  · rintro _ ⟨u, rfl⟩
    exact hε u
