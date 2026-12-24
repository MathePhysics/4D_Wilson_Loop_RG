module

public import CoreLean.CauchyBanach

@[expose] public section

/-! # `lem:near-data-differences`: the second differences and the derivative

Proof of `lem:near-data-differences`, "Translations" and "The derivative" (BALABAN_CORE.tex `7b1bc7ee4571`): for the
third bound "let `A_s ≔ A + s(τ_{e'}A − A)`, `s ∈ [0, 1]`, and `Φ(s) ≔ F_c(τ_eA_s) − F_c(A_s)`, so that the second
difference is `Φ(1) − Φ(0)` and `Φ'(s) = (DF_c(τ_eA_s) − DF_c(A_s))(τ_eτ_{e'}A − τ_eA) + DF_c(A_s)(τ_eτ_{e'}A − τ_eA −
τ_{e'}A + A)`"; for the derivative, "`Φ₁(s) ≔ DF_c(τ_eA_s)[τ_eδA_s] − DF_c(A_s)[δA_s]`", whose derivative is a sum of
terms with `D³F_c`, `D²F_c` and `DF_c`.

The estimates are abstract: four points `x₁ = A`, `x₂ = τ_eA`, `x₃ = τ_{e'}A`, `x₄ = τ_eτ_{e'}A` of a convex set on which
`‖DF‖ ⩽ K₁`, `‖D²F‖ ⩽ K₂`, `‖D³F‖ ⩽ K₃`:
* `second_diff_le`: `‖F(x₄) − F(x₂) − F(x₃) + F(x₁)‖ ⩽ K₂ max(‖x₂ − x₁‖, ‖x₄ − x₃‖)‖x₄ − x₂‖ + K₁‖x₄ − x₂ − x₃ + x₁‖`;
* `ball_second_diff_le`: the same on a ball, with Cauchy's estimates for `K₁, K₂`;
* `norm_comb_fderiv_le`: the derivative: a combination `Σᵢ cᵢDF(xᵢ)[yᵢ]` is the derivative at `ε = 0` of
  `Σᵢ cᵢF(xᵢ + εyᵢ)`, so that Cauchy's estimate on a disc `|ε| < ρ` bounds it by the bound of the combination there
  divided by `ρ`. With `ρ ≈ α_*/α'₂` the bounds of the data at the points `A + εδA` give those of the derivative with
  `α'₂` in the place of `α_*`; this replaces the core's expansion of `Φ₁'` by `D³F_c, D²F_c, DF_c`.
The bounds `K₁, K₂` are Cauchy's estimates for a function analytic on the ball `‖X‖ < R` and bounded there by `M`
(`norm_fderiv_le`, and iterated, `norm_fderiv2_le`: `‖D²F‖ ⩽ 8M/R²` on `‖X‖ ⩽ R/4`).
(The core's `‖D²F_c(X)(Y, Y')‖ ⩽ 8a_j²‖Y‖‖Y'‖/r_F²` on `a_j‖X‖ ⩽ r_F/2` holds on the diagonal `Y = Y'`; off the
diagonal Cauchy's estimate on a bidisc gives `16a_j²/r_F²` there. The iterated estimate used here changes only the
numbers `C_nd` and `c_nd`, which the lemma leaves unspecified.) -/

open Set Metric

noncomputable section

namespace CoreLean
namespace CauchyBanach

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V]

/-- **Cauchy's estimate for `D²F`**: `‖D²F(X)‖ ⩽ 8M/R²` for `‖X‖ ⩽ R/4`, if `F` is analytic on the ball `‖X‖ < R` and
bounded there by `M` (`norm_fderiv_le` for `F` on the ball of the radius `R`, then for `DF` on that of `R/2`). -/
theorem norm_fderiv2_le {F : E → V} {R M : ℝ} (hR : 0 < R) (ha : AnalyticOnNhd ℂ F (ball 0 R))
    (hb : ∀ x ∈ ball (0 : E) R, ‖F x‖ ≤ M) {X : E} (hX : ‖X‖ ≤ R / 4) :
    ‖fderiv ℂ (fderiv ℂ F) X‖ ≤ 8 * M / R ^ 2 := by
  have hd1 : DifferentiableOn ℂ (fderiv ℂ F) (ball 0 (R / 2)) :=
    (ha.fderiv.differentiableOn).mono (ball_subset_ball (by linarith))
  have hb1 : ∀ x ∈ ball (0 : E) (R / 2), ‖fderiv ℂ F x‖ ≤ 2 * M / R := fun x hx => by
    rw [mem_ball, dist_zero_right] at hx
    exact norm_fderiv_le hR ha.differentiableOn hb hx.le
  have := norm_fderiv_le (by positivity : 0 < R / 2) hd1 hb1 (by linarith : ‖X‖ ≤ R / 2 / 2)
  calc ‖fderiv ℂ (fderiv ℂ F) X‖ ≤ 2 * (2 * M / R) / (R / 2) := this
    _ = 8 * M / R ^ 2 := by field_simp; ring

omit [CompleteSpace V] in
/-- The segment `s ↦ x + s(y − x)` has the derivative `y − x`. -/
theorem hasDerivAt_segment (x y : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) s := by
  simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x

omit [CompleteSpace V] in
/-- The chain rule along a segment: `d/ds F(x + s(y − x)) = DF(x + s(y − x))(y − x)`. -/
theorem hasDerivAt_comp_segment {F : E → V} {x y : E} {s : ℝ} (hF : DifferentiableAt ℂ F (x + s • (y - x))) :
    HasDerivAt (fun s : ℝ => F (x + s • (y - x))) (fderiv ℂ F (x + s • (y - x)) (y - x)) s := by
  exact (hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (hasDerivAt_segment x y s)

omit [CompleteSpace V] in
/-- A point of a segment between points of a convex set lies in it. -/
theorem segment_mem {D : Set E} (hD : Convex ℝ D) {x y : E} (hx : x ∈ D) (hy : y ∈ D) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x + s • (y - x) ∈ D := by
  have := hD hx hy (sub_nonneg.2 hs.2) hs.1 (by ring : (1 - s) + s = 1)
  convert this using 1
  rw [smul_sub, sub_smul, one_smul]; abel

omit [CompleteSpace V] in
/-- `‖(x₂ + s(x₄ − x₂)) − (x₁ + s(x₃ − x₁))‖ ⩽ max(‖x₂ − x₁‖, ‖x₄ − x₃‖)` for `s ∈ [0, 1]`. -/
theorem norm_segment_sub_le (x₁ x₂ x₃ x₄ : E) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖(x₂ + s • (x₄ - x₂)) - (x₁ + s • (x₃ - x₁))‖ ≤ max ‖x₂ - x₁‖ ‖x₄ - x₃‖ := by
  have e : (x₂ + s • (x₄ - x₂)) - (x₁ + s • (x₃ - x₁)) = (1 - s) • (x₂ - x₁) + s • (x₄ - x₃) := by
    rw [sub_smul, one_smul, smul_sub, smul_sub, smul_sub, smul_sub]; abel
  rw [e]
  have h1 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  calc ‖(1 - s) • (x₂ - x₁) + s • (x₄ - x₃)‖ ≤ (1 - s) * ‖x₂ - x₁‖ + s * ‖x₄ - x₃‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg hs.1]
    _ ≤ (1 - s) * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ + s * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
    _ = max ‖x₂ - x₁‖ ‖x₄ - x₃‖ := by ring

omit [CompleteSpace V] in
/-- **The second difference** (`eq:near-data-differences`, the third bound, abstractly; see the module documentation):
on a convex set `D` on which `F` and `DF` are differentiable with `‖DF‖ ⩽ K₁` and `‖D²F‖ ⩽ K₂`,
`‖F(x₄) − F(x₂) − F(x₃) + F(x₁)‖ ⩽ K₂ max(‖x₂ − x₁‖, ‖x₄ − x₃‖)‖x₄ − x₂‖ + K₁‖x₄ − x₂ − x₃ + x₁‖`. -/
theorem second_diff_le {F : E → V} {D : Set E} (hD : Convex ℝ D) {K₁ K₂ : ℝ}
    (hF : ∀ x ∈ D, DifferentiableAt ℂ F x) (hF' : ∀ x ∈ D, DifferentiableAt ℂ (fderiv ℂ F) x)
    (hK₁ : ∀ x ∈ D, ‖fderiv ℂ F x‖ ≤ K₁) (hK₂ : ∀ x ∈ D, ‖fderiv ℂ (fderiv ℂ F) x‖ ≤ K₂)
    {x₁ x₂ x₃ x₄ : E} (h₁ : x₁ ∈ D) (h₂ : x₂ ∈ D) (h₃ : x₃ ∈ D) (h₄ : x₄ ∈ D) :
    ‖F x₄ - F x₂ - F x₃ + F x₁‖ ≤
      K₂ * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖ + K₁ * ‖x₄ - x₂ - x₃ + x₁‖ := by
  set a : ℝ → E := fun s => x₁ + s • (x₃ - x₁)
  set b : ℝ → E := fun s => x₂ + s • (x₄ - x₂)
  set Φ : ℝ → V := fun s => F (b s) - F (a s)
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ D := fun s hs => segment_mem hD h₁ h₃ hs
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, b s ∈ D := fun s hs => segment_mem hD h₂ h₄ hs
  have hΦ : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Φ
      (fderiv ℂ F (b s) (x₄ - x₂) - fderiv ℂ F (a s) (x₃ - x₁)) (Icc 0 1) s := fun s hs =>
    ((hasDerivAt_comp_segment (hF _ (hb s hs))).sub (hasDerivAt_comp_segment (hF _ (ha s hs)))).hasDerivWithinAt
  have hbound : ∀ s ∈ Ico (0 : ℝ) 1, ‖fderiv ℂ F (b s) (x₄ - x₂) - fderiv ℂ F (a s) (x₃ - x₁)‖ ≤
      K₂ * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖ + K₁ * ‖x₄ - x₂ - x₃ + x₁‖ := fun s hs => by
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
    have e : fderiv ℂ F (b s) (x₄ - x₂) - fderiv ℂ F (a s) (x₃ - x₁) =
        (fderiv ℂ F (b s) - fderiv ℂ F (a s)) (x₄ - x₂) + fderiv ℂ F (a s) (x₄ - x₂ - x₃ + x₁) := by
      simp only [sub_apply, map_add, map_sub]
      abel
    -- `‖DF(b) − DF(a)‖ ⩽ K₂‖b − a‖` by the mean value inequality for `DF` on `D`
    have hlip : ‖fderiv ℂ F (b s) - fderiv ℂ F (a s)‖ ≤ K₂ * ‖b s - a s‖ :=
      hD.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℂ) hF' hK₂ (ha s hs') (hb s hs')
    have hK₂0 : 0 ≤ K₂ := (ContinuousLinearMap.opNorm_nonneg _).trans (hK₂ x₁ h₁)
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul_of_nonneg_right (hlip.trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left (norm_segment_sub_le x₁ x₂ x₃ x₄ hs') hK₂0
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hK₁ _ (ha s hs')) (norm_nonneg _))
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' hΦ hbound
  have e : Φ 1 - Φ 0 = F x₄ - F x₂ - F x₃ + F x₁ := by
    simp only [Φ, a, b, one_smul, zero_smul, add_zero, add_sub_cancel]
    abel
  rwa [e] at this

omit [CompleteSpace V] in
/-- **The derivative of a combination along lines** ("The derivative", abstractly): if the points `xᵢ + εyᵢ` lie in a
set on which `F` is complex differentiable for `|ε| < ρ` and `‖Σᵢ cᵢF(xᵢ + εyᵢ)‖ ⩽ K` there, then
`‖Σᵢ cᵢDF(xᵢ)[yᵢ]‖ ⩽ K/ρ` (the left side is the derivative at `ε = 0`; Cauchy's estimate on the disc,
`norm_deriv_le_of_ball`). -/
theorem norm_comb_fderiv_le {ι : Type*} [Fintype ι] {F : E → V} {U : Set E} (hF : ∀ x ∈ U, DifferentiableAt ℂ F x)
    (c : ι → ℂ) (x y : ι → E) {ρ K : ℝ} (hρ : 0 < ρ) (hU : ∀ ε ∈ ball (0 : ℂ) ρ, ∀ i, x i + ε • y i ∈ U)
    (hb : ∀ ε ∈ ball (0 : ℂ) ρ, ‖∑ i, c i • F (x i + ε • y i)‖ ≤ K) :
    ‖∑ i, c i • fderiv ℂ F (x i) (y i)‖ ≤ K / ρ := by
  set g : ℂ → V := fun ε => ∑ i, c i • F (x i + ε • y i)
  have hline : ∀ i, ∀ ε ∈ ball (0 : ℂ) ρ, HasDerivAt (fun ε : ℂ => F (x i + ε • y i))
      (fderiv ℂ F (x i + ε • y i) (y i)) ε := fun i ε hε => by
    have h1 : HasDerivAt (fun ε : ℂ => x i + ε • y i) (y i) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (y i)).const_add (x i)
    exact (hF _ (hU ε hε i)).hasFDerivAt.comp_hasDerivAt ε h1
  have hg : ∀ ε ∈ ball (0 : ℂ) ρ, HasDerivAt g (∑ i, c i • fderiv ℂ F (x i + ε • y i) (y i)) ε := fun ε hε =>
    HasDerivAt.fun_sum fun i _ => (hline i ε hε).const_smul (c i)
  have hd : DifferentiableOn ℂ g (ball 0 ρ) := fun ε hε => (hg ε hε).differentiableAt.differentiableWithinAt
  have h0 := (hg 0 (mem_ball_self hρ)).deriv
  simp only [zero_smul, add_zero] at h0
  rw [← h0]
  exact norm_deriv_le_of_ball hρ hd hb

/-- **The second difference on a ball** (`second_diff_le` with Cauchy's estimates `‖DF‖ ⩽ 2M/R`, `‖D²F‖ ⩽ 8M/R²`): for
`F` analytic on the ball `‖X‖ < R` and bounded there by `M`, and four points of the ball `‖X‖ ⩽ R/4`,
`‖F(x₄) − F(x₂) − F(x₃) + F(x₁)‖ ⩽ (8M/R²)max(‖x₂ − x₁‖, ‖x₄ − x₃‖)‖x₄ − x₂‖ + (2M/R)‖x₄ − x₂ − x₃ + x₁‖`. -/
theorem ball_second_diff_le {F : E → V} {R M : ℝ} (hR : 0 < R) (ha : AnalyticOnNhd ℂ F (ball 0 R))
    (hb : ∀ x ∈ ball (0 : E) R, ‖F x‖ ≤ M) {x₁ x₂ x₃ x₄ : E} (h₁ : ‖x₁‖ ≤ R / 4) (h₂ : ‖x₂‖ ≤ R / 4)
    (h₃ : ‖x₃‖ ≤ R / 4) (h₄ : ‖x₄‖ ≤ R / 4) :
    ‖F x₄ - F x₂ - F x₃ + F x₁‖ ≤
      8 * M / R ^ 2 * max ‖x₂ - x₁‖ ‖x₄ - x₃‖ * ‖x₄ - x₂‖ + 2 * M / R * ‖x₄ - x₂ - x₃ + x₁‖ := by
  have hD : Convex ℝ (closedBall (0 : E) (R / 4)) := convex_closedBall _ _
  have hnorm : ∀ x ∈ closedBall (0 : E) (R / 4), ‖x‖ ≤ R / 4 := fun x hx => by
    rwa [mem_closedBall, dist_zero_right] at hx
  have hin : ∀ x ∈ closedBall (0 : E) (R / 4), x ∈ ball (0 : E) R := fun x hx => by
    rw [mem_ball, dist_zero_right]; linarith only [hnorm x hx, hR]
  have hm : ∀ x : E, ‖x‖ ≤ R / 4 → x ∈ closedBall (0 : E) (R / 4) := fun x hx => by
    rwa [mem_closedBall, dist_zero_right]
  exact second_diff_le hD (fun x hx => (ha x (hin x hx)).differentiableAt)
    (fun x hx => (ha.fderiv x (hin x hx)).differentiableAt)
    (fun x hx => norm_fderiv_le hR ha.differentiableOn hb (by linarith only [hnorm x hx, hR]))
    (fun x hx => norm_fderiv2_le hR ha hb (hnorm x hx)) (hm _ h₁) (hm _ h₂) (hm _ h₃) (hm _ h₄)

end CauchyBanach
end CoreLean

end
