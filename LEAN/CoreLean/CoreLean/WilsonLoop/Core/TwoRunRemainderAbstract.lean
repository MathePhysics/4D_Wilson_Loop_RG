module

public import CoreLean.WilsonLoop.Core.ParameterCoefficient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TwoConstants

/-!
# Comparison and parameter expansion of two cube functions

## Main statements

* `norm_sub_le_rpow_mul_rpow_of_prod_ball` continues the real comparison to the
  quarter radii in the parameters and fields.
* `parameter_expansion_sub` expands a difference with the bound on the difference.
* `norm_coeff_sub_le_of_prod_ball` combines these steps for a fixed complex field.

## Implementation notes

The two factors carry independent radii. Take supremum norms on the parameters and
on the bond fields, and the conjugation of the real form on each factor. For a term
indexed by a union of cubes, take the coefficient outside the centre.

## References

* Supplement `prop:two-run-remainder`(iii)–(iv), `lem:two-constants-real`.
* Core `lem:parameter-expansion`, `eq:parameter-localisation`.
-/

public section

open Metric Set Complex

namespace CoreLean.WilsonLoop

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [StarAddMonoid X] [StarModule ℂ X]
  [NormedStarGroup X]

/-- Supplement `prop:two-run-remainder`(iii). The two cube bounds cost a factor of two
on the full product, while on the real form we use the bound on the difference. -/
theorem norm_sub_le_rpow_mul_rpow_of_prod_ball {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [StarAddMonoid Y] [StarModule ℂ Y] [NormedStarGroup Y]
    {R r M m : ℝ} (hR : 0 < R) (hr : 0 < r) {f g : Y × X → F}
    (hf : DifferentiableOn ℂ f (ball 0 R ×ˢ ball 0 r))
    (hg : DifferentiableOn ℂ g (ball 0 R ×ˢ ball 0 r))
    (hM : ∀ z ∈ ball (0 : Y) R ×ˢ ball (0 : X) r, ‖f z‖ ≤ M ∧ ‖g z‖ ≤ M)
    (hm : ∀ z ∈ closedBall (0 : Y) (R / 2) ×ˢ closedBall (0 : X) (r / 2),
      IsSelfAdjoint z → ‖f z - g z‖ ≤ m)
    {z : Y × X} (hz : z ∈ closedBall (0 : Y) (R / 4) ×ˢ closedBall (0 : X) (r / 4)) :
    ‖f z - g z‖ ≤ m ^ twoConstantsExponent * (2 * M) ^ (1 - twoConstantsExponent) := by
  let p : Bool → Seminorm ℂ (Y × X) := fun i ↦
    if i then (normSeminorm ℂ Y).comp (LinearMap.fst ℂ Y X)
    else (normSeminorm ℂ X).comp (LinearMap.snd ℂ Y X)
  let ρ : Bool → ℝ := fun i ↦ if i then R / 2 else r / 2
  have hp (z : Y × X) : p true z = ‖z.1‖ := rfl
  have hq (z : Y × X) : p false z = ‖z.2‖ := rfl
  refine norm_le_rpow_mul_rpow_of_seminorm_star p (fun i z ↦ ?_) (r := ρ)
    (fun i ↦ ?_) (fun u hu ↦ ?_) (hf.sub hg) (fun u hu ↦ ?_) (fun u hstar hu ↦ ?_)
    (z := z) (fun i ↦ ?_)
  · cases i <;> simp [hp, hq]
  · cases i <;> simp [ρ, hR, hr]
  · exact ⟨mem_ball_zero_iff.2 (by simpa [ρ, hp, two_mul] using hu true),
      mem_ball_zero_iff.2 (by simpa [ρ, hq, two_mul] using hu false)⟩
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hM u hu).1 (hM u hu).2)
  · exact hm u ⟨mem_closedBall_zero_iff.2 (hu true), mem_closedBall_zero_iff.2 (hu false)⟩ hstar
  · cases i
    · rw [hq]
      change _ ≤ r / 2 / 2
      linarith [mem_closedBall_zero_iff.mp hz.2]
    · rw [hp]
      change _ ≤ R / 2 / 2
      linarith [mem_closedBall_zero_iff.mp hz.1]

open ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CompleteSpace F]

/-- Supplement `prop:two-run-remainder`(iv), the linearity step of Core
`lem:parameter-expansion`. The decay uses only the bound on the difference. -/
theorem parameter_expansion_sub {κ B : ℝ} (hκ : 1 ≤ κ) {f g : (ι → ℂ) → F}
    (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ)))
    (hg : AnalyticOnNhd ℂ g (ball 0 (Real.exp κ)))
    (hB : ∀ p ∈ ball (0 : ι → ℂ) (Real.exp κ), ‖f p - g p‖ ≤ B) :
    f 1 - g 1 = ∑ σ ∈ (Finset.univ : Finset ι).powerset, (coeff σ f 0 - coeff σ g 0) ∧
      ∀ σ : Finset ι, ‖coeff σ f 0 - coeff σ g 0‖ ≤ B * Real.exp (-(κ - 1) * σ.card) := by
  have hr : 1 < Real.exp κ := Real.one_lt_exp_iff.2 (by linarith)
  have h0 : (0 : ι → ℂ) ∈ ball 0 (Real.exp κ) := mem_ball_self (Real.exp_pos _)
  have hsub (σ : Finset ι) : coeff σ (f - g) 0 = coeff σ f 0 - coeff σ g 0 :=
    coeff_sub (hf.mono (unitBox_subset_ball hr h0)) (hg.mono (unitBox_subset_ball hr h0))
  simpa only [Pi.sub_apply, hsub] using
    parameter_expansion_coeff_of_ball hκ (f - g) (hf.sub hg) hB

/-- Coefficient estimate in the proof of Supplement `prop:two-run-remainder`(iv). At a fixed
field in the quarter ball, expand on the smaller parameter polydisc of radius
`exp (κ₁ - 2)`. For a term of `eq:parameter-localisation` use `σ = Y₀ \ Y_c`. -/
theorem norm_coeff_sub_le_of_prod_ball {κ₁ r M m : ℝ} (hκ : 3 ≤ κ₁) (hr : 0 < r)
    {f g : (ι → ℂ) × X → F}
    (hf : AnalyticOnNhd ℂ f (ball 0 (Real.exp κ₁) ×ˢ ball 0 r))
    (hg : AnalyticOnNhd ℂ g (ball 0 (Real.exp κ₁) ×ˢ ball 0 r))
    (hM : ∀ z ∈ ball (0 : ι → ℂ) (Real.exp κ₁) ×ˢ ball (0 : X) r,
      ‖f z‖ ≤ M ∧ ‖g z‖ ≤ M)
    (hm : ∀ z ∈ closedBall (0 : ι → ℂ) (Real.exp κ₁ / 2) ×ˢ closedBall (0 : X) (r / 2),
      IsSelfAdjoint z → ‖f z - g z‖ ≤ m)
    {A : X} (hA : A ∈ closedBall (0 : X) (r / 4)) (σ : Finset ι) :
    ‖coeff σ (fun p ↦ f (p, A)) 0 - coeff σ (fun p ↦ g (p, A)) 0‖ ≤
      m ^ twoConstantsExponent * (2 * M) ^ (1 - twoConstantsExponent) *
        Real.exp (-(κ₁ - 3) * σ.card) := by
  have hsmall : Real.exp (κ₁ - 2) ≤ Real.exp κ₁ / 4 := by
    have h4 : 4 ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [Real.exp_sub]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h4
  have hmem (p : ι → ℂ) (hp : p ∈ ball 0 (Real.exp (κ₁ - 2))) :
      (p, A) ∈ ball (0 : ι → ℂ) (Real.exp κ₁) ×ˢ ball (0 : X) r :=
    ⟨ball_subset_ball (Real.exp_le_exp.mpr (by linarith)) hp,
      closedBall_subset_ball (by linarith) hA⟩
  have hdiff (p : ι → ℂ) (hp : p ∈ ball 0 (Real.exp (κ₁ - 2))) :=
    norm_sub_le_rpow_mul_rpow_of_prod_ball (Real.exp_pos _) hr hf.differentiableOn
      hg.differentiableOn hM hm (z := (p, A))
      ⟨ball_subset_closedBall (ball_subset_ball hsmall hp), hA⟩
  have he := parameter_expansion_sub (show 1 ≤ κ₁ - 2 by linarith)
    (f := fun p ↦ f (p, A)) (g := fun p ↦ g (p, A))
    (fun p hp ↦ (hf _ (hmem p hp)).comp (f := fun q ↦ (q, A))
      (analyticAt_id.prod analyticAt_const))
    (fun p hp ↦ (hg _ (hmem p hp)).comp (f := fun q ↦ (q, A))
      (analyticAt_id.prod analyticAt_const)) hdiff
  simpa only [show κ₁ - 2 - 1 = κ₁ - 3 by ring] using he.2 σ

end CoreLean.WilsonLoop
