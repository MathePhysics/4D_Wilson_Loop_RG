module

public import CoreLean.RetainedUnitAverage
public import CoreLean.CauchyBanach

@[expose] public section

/-!
# The part of the second order of a holomorphic function

For `secondPart f B = ½D²f(0)(B, B)` (`RetainedUnit.secondPart`):

* `secondPart_comp`: `secondPart (g ∘ T) B = secondPart g (TB)` for a continuous linear map `T`;
* `secondPart_bound`: for `f` holomorphic on the ball of radius `r` and bounded there by `M`,
  `‖secondPart f X‖ ≤ 4M‖X‖²/r²` (Cauchy's estimate twice, on the balls of radii `r` and `r/2`);
* `secondPart_eq_zero_of_cubic`: if moreover `‖f(x)‖ ≤ K‖x‖³`, then `secondPart f = 0`;
* `secondPart_sub`: `secondPart (f - g) = secondPart f - secondPart g` for `f`, `g` holomorphic near `0`.
-/

open Metric Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma secondPart_comp [CompleteSpace V] {g : F → V} (T : E →L[ℂ] F) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : AnalyticOnNhd ℂ g (ball 0 ρ)) (B : E) : secondPart (g ∘ T) B = secondPart g (T B) := by
  have hT0 : T 0 = 0 := map_zero T
  have hpre : T ⁻¹' ball (0 : F) ρ ∈ 𝓝 (0 : E) :=
    T.continuous.continuousAt.preimage_mem_nhds (by rw [hT0]; exact ball_mem_nhds 0 hρ)
  have hev : fderiv ℂ (g ∘ T) =ᶠ[𝓝 (0 : E)] fun x => (ContinuousLinearMap.compL ℂ E F V).flip T
      (fderiv ℂ g (T x)) := by
    filter_upwards [hpre] with x hx
    have hd : DifferentiableAt ℂ g (T x) := (hg _ hx).differentiableAt
    rw [(hd.hasFDerivAt.comp x T.hasFDerivAt).fderiv]
    rfl
  have h2 : HasFDerivAt (fun x => fderiv ℂ g (T x)) ((fderiv ℂ (fderiv ℂ g) 0).comp T) (0 : E) := by
    have hd2 : DifferentiableAt ℂ (fderiv ℂ g) (T 0) := by
      rw [hT0]; exact (hg 0 (mem_ball_self hρ)).fderiv.differentiableAt
    have := hd2.hasFDerivAt.comp (0 : E) T.hasFDerivAt
    rwa [hT0] at this
  have h3 : HasFDerivAt (fun x => ((ContinuousLinearMap.compL ℂ E F V).flip T) (fderiv ℂ g (T x)))
      (((ContinuousLinearMap.compL ℂ E F V).flip T).comp ((fderiv ℂ (fderiv ℂ g) 0).comp T)) (0 : E) :=
    ((ContinuousLinearMap.compL ℂ E F V).flip T).hasFDerivAt.comp (0 : E) h2
  unfold secondPart
  rw [hev.fderiv_eq, h3.fderiv]
  rfl

/-- **Cauchy's estimate for the part of the second order**: `‖½D²f(0)(X, X)‖ ≤ 4M‖X‖²/r²`. -/
lemma secondPart_bound [CompleteSpace V] {f : E → V} {r M : ℝ} (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (hb : ∀ x ∈ ball (0 : E) r, ‖f x‖ ≤ M) (X : E) : ‖secondPart f X‖ ≤ 4 * M * ‖X‖ ^ 2 / r ^ 2 := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb 0 (mem_ball_self hr))
  set Fx : E → V := fun Y => fderiv ℂ f Y X
  have hFa : AnalyticOnNhd ℂ Fx (ball 0 r) := fun Y hY =>
    (ContinuousLinearMap.apply ℂ V X).analyticAt _ |>.comp (hf.fderiv Y hY)
  have hR : 0 < r / 2 := by positivity
  have hsub : ball (0 : E) (r / 2) ⊆ ball 0 r := ball_subset_ball (by linarith)
  have hFb : ∀ Y ∈ ball (0 : E) (r / 2), ‖Fx Y‖ ≤ 2 * M / r * ‖X‖ := fun Y hY => by
    have hY' : ‖Y‖ ≤ r / 2 := by rw [mem_ball, dist_zero_right] at hY; exact hY.le
    exact ((fderiv ℂ f Y).le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (CauchyBanach.norm_fderiv_le hr hf.differentiableOn hb hY') (norm_nonneg _))
  have h1 := CauchyBanach.norm_fderiv_le hR (hFa.mono hsub).differentiableOn hFb (X := 0) (by simp; positivity)
  have e : fderiv ℂ Fx 0 X = fderiv ℂ (fderiv ℂ f) 0 X X := by
    have hd : HasFDerivAt (fderiv ℂ f) (fderiv ℂ (fderiv ℂ f) 0) 0 :=
      (hf.fderiv 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt
    have this : HasFDerivAt Fx ((ContinuousLinearMap.apply ℂ V X).comp (fderiv ℂ (fderiv ℂ f) 0)) (0 : E) :=
      ((ContinuousLinearMap.apply ℂ V X).hasFDerivAt).comp (0 : E) hd
    rw [this.fderiv]; rfl
  unfold secondPart
  rw [norm_smul, ← e]
  have h2 := (fderiv ℂ Fx 0).le_opNorm X
  have h3 : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by simp
  rw [h3]
  calc 1 / 2 * ‖fderiv ℂ Fx 0 X‖ ≤ 1 / 2 * (2 * (2 * M / r * ‖X‖) / (r / 2) * ‖X‖) := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    _ = 4 * M * ‖X‖ ^ 2 / r ^ 2 := by field_simp; ring

/-- A holomorphic function vanishing to the third order has no part of the second order. -/
lemma secondPart_eq_zero_of_cubic [CompleteSpace V] {f : E → V} {ρ K : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball 0 ρ)) (hK : ∀ x ∈ ball (0 : E) ρ, ‖f x‖ ≤ K * ‖x‖ ^ 3) (X : E) :
    secondPart f X = 0 := by
  apply norm_le_zero_iff.1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C := 4 * |K| * ‖X‖ ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  set r := min (ρ / 2) (ε / (C + 1)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hb : ∀ x ∈ ball (0 : E) r, ‖f x‖ ≤ |K| * r ^ 3 := fun x hx => by
    have hx' : ‖x‖ < r := by rw [mem_ball, dist_zero_right] at hx; exact hx
    calc ‖f x‖ ≤ K * ‖x‖ ^ 3 := hK x (ball_subset_ball hrρ.le hx)
      _ ≤ |K| * ‖x‖ ^ 3 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| * r ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx'.le 3) (abs_nonneg K)
  have h1 := secondPart_bound hr (hf.mono (ball_subset_ball hrρ.le)) hb X
  have h2 : 4 * (|K| * r ^ 3) * ‖X‖ ^ 2 / r ^ 2 = C * r := by rw [hC]; field_simp
  rw [h2] at h1
  have h3 : C * r ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
  have h4 : C * (ε / (C + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma secondPart_sub [CompleteSpace V] {f g : E → V} {ρ : ℝ} (hρ : 0 < ρ) (hf : AnalyticOnNhd ℂ f (ball 0 ρ))
    (hg : AnalyticOnNhd ℂ g (ball 0 ρ)) (B : E) :
    secondPart (fun x => f x - g x) B = secondPart f B - secondPart g B := by
  have hev : fderiv ℂ (fun x => f x - g x) =ᶠ[𝓝 (0 : E)] fun x => fderiv ℂ f x - fderiv ℂ g x := by
    filter_upwards [ball_mem_nhds (0 : E) hρ] with x hx
    exact fderiv_sub (hf x hx).differentiableAt (hg x hx).differentiableAt
  unfold secondPart
  rw [hev.fderiv_eq, show (fun x => fderiv ℂ f x - fderiv ℂ g x) = fderiv ℂ f - fderiv ℂ g from rfl,
    fderiv_sub (hf.fderiv 0 (mem_ball_self hρ)).differentiableAt
    (hg.fderiv 0 (mem_ball_self hρ)).differentiableAt]
  simp [smul_sub]

end RetainedUnit
end CoreLean

end
