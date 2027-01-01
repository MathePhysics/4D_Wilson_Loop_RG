module

public import CoreLean.WilsonLoop.Core.StabilizerAction

/-!
# Directional derivative of the potential on stabilizing links

## Main statement

`hasDerivAt_Vpot_hess_of_mem_lieCStabilizer` gives the first line of Core
`eq:potential-gradients` before transposition for any lift with Lie-valued range.

## Implementation notes

Apply Core `eq:functional` with zero second entry to collect the quadratic terms involving
the lift. The remaining term with the actual second entry is linear in the lifted correction.
Analyticity of the action identifies its derivative on the resulting curve with its
derivative on the tangent ray.

## References

* Core `eq:functional`, `lem:cubic-gradient`, `eq:potential-gradients`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] [NeZero N] (a : ℂ) {G : GaugeGroup N} {Fb : Type*}

/-- Isolate the term involving `J` using Core `eq:functional` with zero second entry. -/
private theorem Vpot_hess_eq [AddCommGroup Fb] [Module ℂ Fb]
    (hG : G.LieInput) (ha : a ≠ 0) (U : Config N n) (J : Form1 N n)
    (H : Fb →ₗ[ℂ] Form1 N n) (hH : ∀ ν, H ν ∈ lieForms hG)
    (D D₃ : Form1 N n → Fb) {X : Form1 N n} (hX : X ∈ lieForms hG) :
    Vpot a hG U J H D D₃ (hessOp a hG U) X =
      action (expMul a (X - H (D X)) U) - action U - pair1 a (X - H (D X)) (current a hG U) -
        1 / 2 * pair1 a X (hessOp a hG U X) - pair1 a (H (D₃ X)) J := by
  have h := functional a hG ha U 0 H hH D (fun _ ↦ 0) D (fun _ ↦ (zero_add _).symm)
    (fun _ ↦ 0) (by simp [pair1_zero_right]) hX
  simp only [Vpot, pair1_sub_right, pair1_zero_right] at h
  unfold Vpot
  linear_combination -h

/-- Evaluate the action differential along a curve of forms via the tangent ray
of Core `lem:cubic-gradient`. -/
private theorem action_expMul_along (hG : G.LieInput) (ha : a ≠ 0) {U : Config N n}
    (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer) {T : ℂ → Form1 N n} {A B : Form1 N n}
    (hA : A ∈ lieForms hG) (hB : B ∈ lieForms hG)
    (hT : HasDerivAt T B 0) (h0 : T 0 = A) :
    HasDerivAt (fun t ↦ action (expMul a (T t) U)) (pair1 a B (gradAction a hG U A)) 0 := by
  have hf := (analyticAt_action_expMul a U A).differentiableAt.hasFDerivAt
  refine (hf.comp_hasDerivAt_of_eq 0 hT h0.symm).congr_deriv ?_
  have hr : HasDerivAt (fun t : ℂ ↦ A + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  exact (hf.comp_hasDerivAt_of_eq 0 hr (by simp)).unique
    (hasDerivAt_action_add_of_mem_lieCStabilizer a hG ha hU hA hB)

variable [NormedAddCommGroup Fb] [NormedSpace ℂ Fb] [FiniteDimensional ℂ Fb]

/-- First line of Core `eq:potential-gradients` before transposition on stabilizing links.
Only the derivatives of `D` and `D₃` on the given ray are required. -/
theorem hasDerivAt_Vpot_hess_of_mem_lieCStabilizer (hG : G.LieInput) (ha : a ≠ 0)
    {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.lieCStabilizer)
    (J : Form1 N n) (H : Fb →ₗ[ℂ] Form1 N n) (hH : ∀ ν, H ν ∈ lieForms hG)
    (D D₃ : Form1 N n → Fb) {A' δ : Form1 N n} (hA' : A' ∈ lieForms hG)
    (hδ : δ ∈ lieForms hG) {d d₃ : Fb}
    (hd : HasDerivAt (fun t : ℂ ↦ D (A' + t • δ)) d 0)
    (hd₃ : HasDerivAt (fun t : ℂ ↦ D₃ (A' + t • δ)) d₃ 0) :
    HasDerivAt (fun t : ℂ ↦ Vpot a hG U J H D D₃ (hessOp a hG U) (A' + t • δ))
      (pair1 a δ (N0 a hG U (A' - H (D A')) - hessOp a hG U (H (D A'))) -
        pair1 a (H d) (N0 a hG U (A' - H (D A')) + hessOp a hG U (A' - H (D A'))) -
          pair1 a (H d₃) J) 0 := by
  let X : ℂ → Form1 N n := fun t ↦ A' + t • δ
  have hx : HasDerivAt X δ 0 := by
    simpa [X] using ((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add A'
  have hx₀ : X 0 = A' := by simp [X]
  have ht : HasDerivAt (fun t ↦ X t - H (D (X t))) (δ - H d) 0 :=
    hx.sub ((LinearMap.toContinuousLinearMap H).hasFDerivAt.comp_hasDerivAt 0 hd)
  have hf := action_expMul_along a hG ha hU ((lieForms hG).sub_mem hA' (hH (D A')))
    ((lieForms hG).sub_mem hδ (hH d)) ht (by rw [hx₀])
  have hp {f : ℂ → Form1 N n} {v} (hv : HasDerivAt f v 0) (Y : Form1 N n) :
      HasDerivAt (fun t ↦ pair1 a (f t) Y) (pair1 a v Y) 0 := by
    refine ((pairL a).hasDerivAt_of_bilinear (fun _ ↦ hv)
      (fun _ ↦ hasDerivAt_const (0 : ℂ) Y)).congr_deriv ?_
    rw [pairL_apply, pair1_zero_right, zero_add]
    rfl
  have hΔ : HasDerivAt (fun t ↦ hessOp a hG U (X t)) (hessOp a hG U δ) 0 :=
    (LinearMap.toContinuousLinearMap (hessLin a hG ha U)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hq : HasDerivAt (fun t ↦ 1 / 2 * pair1 a (X t) (hessOp a hG U (X t)))
      (pair1 a δ (hessOp a hG U A')) 0 := by
    refine (((pairL a).hasDerivAt_of_bilinear (fun _ ↦ hx)
      (fun _ ↦ hΔ)).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    simp only [pairL_apply, hx₀, pair1_hessOp_symm a hG ha U hA' hδ]
    ring
  have hdJ : HasDerivAt (fun t ↦ H (D₃ (X t))) (H d₃) 0 :=
    (LinearMap.toContinuousLinearMap H).hasFDerivAt.comp_hasDerivAt 0 hd₃
  have h := (((hf.sub_const (action U)).sub (hp ht (current a hG U))).sub hq).sub (hp hdJ J)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  · have he : hessOp a hG U (A' - H (D A')) =
        hessOp a hG U A' - hessOp a hG U (H (D A')) := (hessLin a hG ha U).map_sub _ _
    simp only [N0, he, pair1_sub_left, pair1_sub_right, pair1_add_right]
    ring
  · exact Vpot_hess_eq a hG ha U J H hH D D₃
      ((lieForms hG).add_mem hA' ((lieForms hG).smul_mem t hδ))

end CoreLean.WilsonLoop
