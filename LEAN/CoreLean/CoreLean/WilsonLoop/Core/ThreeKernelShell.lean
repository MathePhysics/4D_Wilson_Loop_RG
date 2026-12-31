module

public import CoreLean.WilsonLoop.Core.ShellReduction

/-!
# Three kernels in the gauge-fixing defect

## Main statements

* `IsShellDist.sum_three_kernel_le` counts paths of three links with different powers
  on the outer and middle links. The final point can be fixed or summed over.
* `threeKernel_scale_le` bounds the powers of the spacings, including the ratio from
  the weighted norm, by the power with exponent `a + 3b + c`.
* `HasBlockKernelBound.norm_comp_three_le_weightedShellNorm` estimates one product
  in the expansion of the projection defect.

## Implementation notes

The decay at rate `δ₀ / 27` pays for the weighted norm, the crossing of shells and
the three sums in equal parts. All four block families use a common index set,
with empty blocks allowed. Each coefficient includes its constant and any small
factor, so the small factor can occur in any one kernel or in the source.

## References

* Supplement `prop:form-defect`, `eq:projection-defect-core-bound`,
  `lem:shell-composition`, `eq:data-operator-conditions`, `eq:data-defect-core`.
* [WL] `eq:weighted-shell-norm`.
-/

public section

namespace CoreLean.WilsonLoop

open Real

variable {ι : Type*} {d : ι → ι → ℝ} {m : ι → ℤ} {ℓ u : ι → ℝ} {y : ι}
  {W L p q β r ν δ₀ c η C : ℝ}

/-- Cross three shells in Supplement `lem:shell-composition`. A third of the rate
absorbs the endpoint weight, and another third pays for the three powers. -/
theorem IsShellDist.three_link_le (hd : IsShellDist d m W) (hL : 1 ≤ L)
    (hν : 0 ≤ ν) (hr : 3 * ν ≤ r) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hW : q * log L ≤ ν * W) (y z v w : ι) :
    L ^ (p * |(m y : ℝ) - m z| + q * |(m z : ℝ) - m v| + p * |(m v : ℝ) - m w|) *
        exp (ν * d y w - r * (d y z + d z v + d v w)) ≤
      L ^ (2 * p + q) * exp (-(ν * d y z)) * exp (-(ν * d z v)) * exp (-(ν * d v w)) := by
  have hL' : 0 < L := by linarith
  have ht := (hd.triangle y v w).trans (add_le_add_left (hd.triangle y z v) _)
  have hn := add_nonneg (add_nonneg (hd.nonneg y z) (hd.nonneg z v)) (hd.nonneg v w)
  have hw := (mul_le_mul_of_nonneg_right hpq (log_nonneg hL)).trans hW
  have link (i j : ι) {a : ℝ} (ha : 0 ≤ a) (hw' : a * log L ≤ ν * W) :=
    rpow_mul_exp_neg_le_of_crossing (κ := ν) hL ha hν (hd.nonneg i j) hw' (hd.crossing i j)
  have h := mul_le_mul
    (mul_le_mul (link y z hp hw) (link z v (hp.trans hpq) hW) (by positivity) (by positivity))
    (link v w hp hw) (by positivity) (by positivity)
  conv_rhs => rw [show 2 * p + q = p + q + p by ring, rpow_add hL', rpow_add hL']
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [mul_mul_mul_comm _ (exp _) _ (exp _), mul_mul_mul_comm _ (_ * exp _) _ (exp _)]
  simp only [← rpow_add hL', ← exp_add]
  gcongr _ * exp ?_
  linarith only [mul_le_mul_of_nonneg_left ht hν, mul_le_mul_of_nonneg_right hr hn]

/-- Three-link count for Supplement `eq:projection-defect-core-bound`. For the
fixed endpoint in `eq:data-defect-core`, take `b` to be a singleton and use the
column sum into that endpoint for `ht`, dropping the middle exponential. -/
theorem IsShellDist.sum_three_kernel_le (hd : IsShellDist d m W)
    {s t b : Finset ι} {a : ι → ι → ι → ℝ} {c' : ℝ} (hL : 1 ≤ L)
    (hν : 0 ≤ ν) (hr : 3 * ν ≤ r) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hW : q * log L ≤ ν * W) (hC : 0 ≤ C)
    (hs : ∑ z ∈ s, exp (-(ν * d y z)) ≤ c)
    (ht : ∀ z, ∑ v ∈ t, exp (-(ν * d z v)) * ∑ w ∈ b, exp (-(ν * d v w)) ≤ c')
    (ha : ∀ z ∈ s, ∀ v ∈ t, ∀ w ∈ b, a z v w ≤
      C * L ^ (p * |(m y : ℝ) - m z| + q * |(m z : ℝ) - m v| + p * |(m v : ℝ) - m w|) *
        exp (ν * d y w - r * (d y z + d z v + d v w))) :
    ∑ z ∈ s, ∑ v ∈ t, ∑ w ∈ b, a z v w ≤ C * L ^ (2 * p + q) * c * c' := by
  have hL' : 0 < L := by linarith
  have hc' : 0 ≤ c' := (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (exp_pos _).le
    (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le)).trans (ht y)
  let A := C * L ^ (2 * p + q)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∑ z ∈ s, A * exp (-(ν * d y z)) *
        (∑ v ∈ t, exp (-(ν * d z v)) * ∑ w ∈ b, exp (-(ν * d v w))) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz ↦ Finset.sum_le_sum fun v hv ↦
        Finset.sum_le_sum fun w hw ↦ (ha z hz v hv w hw).trans ?_
      rw [mul_assoc C]
      refine (mul_le_mul_of_nonneg_left
        (IsShellDist.three_link_le hd hL hν hr hp hpq hW y z v w) hC).trans_eq ?_
      unfold A
      ring
    _ ≤ ∑ z ∈ s, A * exp (-(ν * d y z)) * c' :=
      Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (ht z) (by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hA) hc'

/-- In Supplement `eq:projection-defect-core-bound`, the kernel powers `2, -4, 2`
and the spacing ratio in [WL] `eq:weighted-shell-norm` give three spacing ratios
with powers `1, 3, 1`. -/
theorem threeKernel_scale_le (hL : 1 ≤ L) (hη : 0 < η)
    (hℓ : ∀ x, ℓ x = L ^ (m x : ℝ) * η) (y z v w : ι) :
    ℓ y ^ 2 / ℓ z ^ 4 * ℓ v ^ 2 * (ℓ w / ℓ y) ≤
      L ^ (|(m y : ℝ) - m z| + 3 * |(m z : ℝ) - m v| + |(m v : ℝ) - m w|) := by
  have hL' : 0 < L := by linarith
  have pos (i : ι) : 0 < ℓ i := by rw [hℓ]; positivity
  have ratio (i j : ι) : ℓ i / ℓ j = L ^ ((m i : ℝ) - m j) := by
    rw [hℓ, hℓ, rpow_sub hL', mul_div_mul_right _ _ hη.ne']
  have hy := pos y
  have hz := pos z
  have hv := pos v
  calc
    _ = ℓ y / ℓ z * (ℓ v / ℓ z) ^ 3 * (ℓ w / ℓ v) := by field_simp
    _ ≤ _ := by
      rw [ratio, ratio, ratio, ← rpow_mul_natCast hL'.le, ← rpow_add hL', ← rpow_add hL']
      apply rpow_le_rpow_of_exponent_le hL
      push_cast
      linarith [le_abs_self ((m y : ℝ) - m z), neg_le_abs ((m z : ℝ) - m v),
        neg_le_abs ((m v : ℝ) - m w)]

/-- Undo the weight at the input block in [WL] `eq:weighted-shell-norm`. -/
theorem le_mul_weightedShellNorm [Finite ι] (hℓ : ∀ x, 0 < ℓ x) (d : ι → ι → ℝ) (ν : ℝ)
    (u : ι → ℝ) (y w : ι) :
    u w ≤ ℓ w / ℓ y * exp (ν * d y w) * weightedShellNorm d ℓ ν u y := by
  have hy := hℓ y
  have hw := hℓ w
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_weightedShellNorm d ℓ ν u y w) (by positivity : 0 ≤ ℓ w / ℓ y * exp (ν * d y w)))
  rw [exp_neg]
  field_simp

/-- On one path in Supplement `eq:projection-defect-core-bound`, transfer the
small factor to the output shell and combine the input weight with the decay. -/
private theorem threeKernel_term_le {z v w : ι} {A B D F U M : ℝ}
    (hL : 1 ≤ L) (hη : 0 < η) (hℓ : ∀ i, ℓ i = L ^ (m i : ℝ) * η)
    (hM : 0 ≤ M) (hU : U ≤ ℓ w / ℓ y * exp (ν * d y w) * M)
    (hprod : 0 ≤ A * B * D * F) (hsmall : A * B * D * F ≤ C * L ^ (-β * m y) *
      L ^ (β * (|(m y : ℝ) - m z| + |(m z : ℝ) - m v| + |(m v : ℝ) - m w|))) :
    A * ℓ y ^ 2 * exp (-(r * d y z)) *
        (B / ℓ z ^ 4 * exp (-(r * d z v)) * (D * ℓ v ^ 2 * exp (-(r * d v w)) * (F * U))) ≤
      C * L ^ (-β * m y) * M * L ^ ((3 + β) * |(m y : ℝ) - m z| +
        (3 + β) * |(m z : ℝ) - m v| + (3 + β) * |(m v : ℝ) - m w|) *
        exp (ν * d y w - r * (d y z + d z v + d v w)) := by
  have hL' : 0 < L := by linarith
  have hy : 0 < ℓ y := by rw [hℓ]; positivity
  have hw : 0 < ℓ w := by rw [hℓ]; positivity
  have hscale := threeKernel_scale_le hL hη hℓ y z v w
  have hs := mul_le_mul hsmall hscale (by positivity) (hprod.trans hsmall)
  have hC := nonneg_of_mul_nonneg_left (hprod.trans hsmall) (by positivity)
  rw [mul_assoc (C * _), ← rpow_add hL'] at hs
  let S := d y z + d z v + d v w
  calc
    _ = A * B * D * F * (ℓ y ^ 2 / ℓ z ^ 4 * ℓ v ^ 2) * exp (-(r * S)) * U := by
      unfold S
      rw [mul_add r, mul_add r, neg_add, neg_add, exp_add, exp_add]
      ring
    _ ≤ A * B * D * F * (ℓ y ^ 2 / ℓ z ^ 4 * ℓ v ^ 2) * exp (-(r * S)) *
        (ℓ w / ℓ y * exp (ν * d y w) * M) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = A * B * D * F * (ℓ y ^ 2 / ℓ z ^ 4 * ℓ v ^ 2 * (ℓ w / ℓ y)) *
        (M * exp (ν * d y w - r * S)) := by rw [sub_eq_add_neg, exp_add]; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hs (by positivity :
        0 ≤ M * exp (ν * d y w - r * S))).trans ?_
      rw [mul_mul_mul_comm _ _ M _, ← mul_assoc]
      gcongr _ * L ^ ?_ * _
      linarith [abs_nonneg ((m y : ℝ) - m z), abs_nonneg ((m v : ℝ) - m w)]

namespace HasBlockKernelBound

variable [Fintype ι] {X₀ X₁ X₂ X₃ E₀ E₁ E₂ E₃ R : Type*} [Semiring R]
  [NormedAddCommGroup E₀] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
  [NormedAddCommGroup E₃] [Module R E₀] [Module R E₁] [Module R E₂] [Module R E₃]
  {b₀ : ι → Set X₀} {b₁ : ι → Set X₁} {b₂ : ι → Set X₂} {b₃ : ι → Set X₃}
  {T₁ : (X₀ → E₀) →ₗ[R] (X₁ → E₁)} {T₂ : (X₁ → E₁) →ₗ[R] (X₂ → E₂)}
  {T₃ : (X₂ → E₂) →ₗ[R] (X₃ → E₃)} {f : X₀ → E₀} {x : X₃}
  {k₀ : ι → ℝ} {k₁ k₂ k₃ : ι → ι → ℝ}

/-- Expand the three block tests of Supplement `eq:projection-defect-core-bound`
in path order, using finite covers at the two intermediate spaces and at the input. -/
theorem norm_comp_three_le_sum (h₃ : HasBlockKernelBound b₃ b₂ T₃ k₃)
    (h₂ : HasBlockKernelBound b₂ b₁ T₂ k₂) (h₁ : HasBlockKernelBound b₁ b₀ T₁ k₁)
    (hb₂ : ∀ t, ∃ z, t ∈ b₂ z) (hb₁ : ∀ t, ∃ v, t ∈ b₁ v) (hb₀ : ∀ t, ∃ w, t ∈ b₀ w)
    (hk₂ : ∀ z v, 0 ≤ k₂ z v) (hk₁ : ∀ v w, 0 ≤ k₁ v w) (hk₀ : ∀ w, 0 ≤ k₀ w)
    (hf : ∀ w t, t ∈ b₀ w → ‖f t‖ ≤ k₀ w) (hx : x ∈ b₃ y) :
    ‖T₃ (T₂ (T₁ f)) x‖ ≤ ∑ z, ∑ v, ∑ w, k₃ y z * (k₂ z v * (k₁ v w * k₀ w)) := by
  have h₁' (v : ι) : 0 ≤ ∑ w, k₁ v w * k₀ w :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (hk₁ v w) (hk₀ w)
  have h₂' (z : ι) : 0 ≤ ∑ v, k₂ z v * ∑ w, k₁ v w * k₀ w :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hk₂ z v) (h₁' v)
  refine (h₃.norm_le_sum_of_cover hb₂ h₂' (fun _ _ hz ↦
    h₂.norm_le_sum_of_cover hb₁ h₁' (fun _ _ hv ↦
      h₁.norm_le_sum_of_cover hb₀ hk₀ hf hv) hz) hx).trans_eq ?_
  simp only [Finset.mul_sum]

/-- Supplement `eq:projection-defect-core-bound` for one term of the projection defect.
Use the blocks of run B, the extended distance of run A, `η = a₀` and `W = 2 R₀ M₀`.
In `hsum`, `lem:shell-composition` gives `c = 2 L⁴ c₁(1/3, δ₀/27)`. The input `f` is
`f_A`, `f_B` or `e(𝒜)`, and `u w` is the local shell norm of `𝒜` at `w`.

Up to block averages and their transposes, `T₃` is `G′ᴬ`, `𝔈` or `Q′₁ G′ᴮ`, `T₂` is
`Cᴬ − [Cᴮ]₁₁` or a block of `Cᴮ`, and `T₁` is `G′ᴬ`, `G′ᴮ` or `𝔈` in `eq:projection-defect-core`.
The application verifies `hsmall` for each product of the four coefficients. Its small
factor comes from the data defect, `𝔈` in `T₁`, `𝔈` in `T₃`, `e(𝒜)` at the input, or the
extra shell in the terms with `[Cᴮ]₁₂` or `μ⁰_B`. -/
theorem norm_comp_three_le_weightedShellNorm (hd : IsShellDist d m W)
    (hL : 1 ≤ L) (hη : 0 < η) (hℓ : ∀ i, ℓ i = L ^ (m i : ℝ) * η)
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ₀) (hr : δ₀ / 27 ≤ r)
    (hW : (3 + β) * log L ≤ δ₀ / 81 * W)
    (hsum : ∀ i, ∑ j, exp (-(δ₀ / 81 * d i j)) ≤ c)
    (h₃ : HasBlockKernelBound b₃ b₂ T₃
      (fun i z ↦ k₃ i z * ℓ i ^ 2 * exp (-(r * d i z))))
    (h₂ : HasBlockKernelBound b₂ b₁ T₂
      (fun z v ↦ k₂ z v / ℓ z ^ 4 * exp (-(r * d z v))))
    (h₁ : HasBlockKernelBound b₁ b₀ T₁
      (fun v w ↦ k₁ v w * ℓ v ^ 2 * exp (-(r * d v w))))
    (hb₂ : ∀ t, ∃ z, t ∈ b₂ z) (hb₁ : ∀ t, ∃ v, t ∈ b₁ v) (hb₀ : ∀ t, ∃ w, t ∈ b₀ w)
    (hk₃ : ∀ z, 0 ≤ k₃ y z) (hk₂ : ∀ z v, 0 ≤ k₂ z v) (hk₁ : ∀ v w, 0 ≤ k₁ v w)
    (hk₀ : ∀ w, 0 ≤ k₀ w) (hu : ∀ w, 0 ≤ u w)
    (hf : ∀ w t, t ∈ b₀ w → ‖f t‖ ≤ k₀ w * u w)
    (hC : 0 ≤ C) (hy : 0 ≤ m y)
    (hsmall : ∀ z v w, k₃ y z * k₂ z v * k₁ v w * k₀ w ≤
      C * L ^ (-β * m y) *
        L ^ (β * (|(m y : ℝ) - m z| + |(m z : ℝ) - m v| + |(m v : ℝ) - m w|)))
    (hx : x ∈ b₃ y) :
    ‖T₃ (T₂ (T₁ f)) x‖ ≤
      C * L ^ (3 * (3 + β)) * c ^ 3 * shellWeight L β (m y) *
        weightedShellNorm d ℓ (δ₀ / 81) u y := by
  have hL' : 0 < L := by linarith
  have pos (i : ι) : 0 < ℓ i := by rw [hℓ]; positivity
  have hM : 0 ≤ weightedShellNorm d ℓ (δ₀ / 81) u y :=
    le_trans (mul_nonneg (mul_nonneg (exp_pos _).le (div_nonneg (pos y).le (pos y).le))
      (hu y)) (le_weightedShellNorm d ℓ _ u y y)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans (hsum y)
  have ht (z : ι) : ∑ v, exp (-(δ₀ / 81 * d z v)) *
      ∑ w, exp (-(δ₀ / 81 * d v w)) ≤ c * c := by
    refine le_trans (Finset.sum_le_sum fun v _ ↦
      mul_le_mul_of_nonneg_left (hsum v) (exp_pos _).le) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hsum z) hc
  refine (h₃.norm_comp_three_le_sum h₂ h₁ hb₂ hb₁ hb₀
    (fun z v ↦ mul_nonneg (div_nonneg (hk₂ z v) (by positivity)) (exp_pos _).le)
    (fun v w ↦ mul_nonneg (mul_nonneg (hk₁ v w) (sq_nonneg _)) (exp_pos _).le)
    (fun w ↦ mul_nonneg (hk₀ w) (hu w)) hf hx).trans ?_
  refine (IsShellDist.sum_three_kernel_le hd (p := 3 + β)
    (C := C * L ^ (-β * m y) * weightedShellNorm d ℓ (δ₀ / 81) u y) hL
    (by positivity) (by linarith : 3 * (δ₀ / 81) ≤ r) (by positivity) le_rfl hW
    (by positivity) (hsum y) ht ?_).trans_eq ?_
  · intro z _ v _ w _
    exact threeKernel_term_le hL hη hℓ hM (le_mul_weightedShellNorm pos d _ u y w)
      (mul_nonneg (mul_nonneg (mul_nonneg (hk₃ z) (hk₂ z v)) (hk₁ v w)) (hk₀ w))
      (hsmall z v w)
  · rw [shellWeight_of_nonneg hy, show 2 * (3 + β) + (3 + β) = 3 * (3 + β) by ring]
    ring

end HasBlockKernelBound

end CoreLean.WilsonLoop
