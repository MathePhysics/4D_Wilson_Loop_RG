module

public import CoreLean.NC3
public import CoreLean.JetCancellation

@[expose] public section

/-! # `lem:jet-cancellation` (part 1): the coefficients of the function of the factor

Proof of `lem:jet-cancellation`: "Let `ε₁ ≔ r/(hα)` and `g(ε) ≔ D𝔚(εB)[δB]`, a holomorphic function on the disc
`|ε| < 2ε₁`, where `‖εB‖_∞ < 2r`. Its Taylor coefficients at `0` are `g_k = (1/k!)D^{k+1}𝔚(0)[δB, B, …, B]`, with `k`
arguments `B`".

For `W` analytic on the ball `‖x‖ < 2r` of a complete space and `ρ‖B‖ < 2r`, the coefficients of Cauchy's power series of
`g(ε) = DW(εB)[δB]` on the circle of the radius `ρ` are `(1/k!)D^{k+1}W(0)[δB, B, …, B]` (`cf_eq_jet`): `k!g_k` is the
`k`-th derivative of `g` at `0` on `(1, …, 1)` (`HasFPowerSeriesOnBall.factorial_smul`), which is that of
`x ↦ DW(x)[δB]` on `(B, …, B)` (`iteratedFDerivWithin_comp_right`, `iteratedFDeriv_comp_left`), which is
`D^{k+1}W(0)[B, …, B, δB]` (`iteratedFDeriv_succ_apply_right`), and the order of the arguments is immaterial
(`iteratedFDeriv_perm`, `Fin.snoc_eq_cons_rotate`).
* `cf_eq_jet`. -/

open Metric Set
open scoped NNReal Nat

noncomputable section

namespace CoreLean
namespace RetainedNear

/-- **The coefficients of `g(ε) = DW(εB)[δB]`.** -/
theorem cf_eq_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {W : E → ℂ} {r : ℝ}
    (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (B δB : E) {ρ : ℝ≥0} (hρ : 0 < ρ) (hρB : (ρ : ℝ) * ‖B‖ < 2 * r)
    (k : ℕ) :
    Jet.cf (fun ε : ℂ => fderiv ℂ W (ε • B) δB) ρ k =
      ((k ! : ℂ))⁻¹ * iteratedFDeriv ℂ (k + 1) W 0 (Fin.cons δB fun _ : Fin k => B) := by
  have hr : 0 < 2 * r := lt_of_le_of_lt (by positivity) hρB
  set U := ball (0 : E) (2 * r) with hUdef
  have hU : IsOpen U := isOpen_ball
  have h0U : (0 : E) ∈ U := mem_ball_self hr
  -- the linear map `t ↦ tB`
  set L : ℂ →L[ℂ] E := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) B with hLdef
  have hL : ∀ t : ℂ, L t = t • B := fun t => by simp [hLdef]
  -- `x ↦ DW(x)[δB]` is analytic on `U`
  have hF : AnalyticOnNhd ℂ (fun x => fderiv ℂ W x δB) U := fun x hx =>
    AnalyticAt.comp (f := fderiv ℂ W) (x := x)
      ((ContinuousLinearMap.apply ℂ ℂ δB).analyticAt (fderiv ℂ W x)) (hW.fderiv x hx)
  have hg : (fun ε : ℂ => fderiv ℂ W (ε • B) δB) = (fun x => fderiv ℂ W x δB) ∘ L := by
    funext ε; simp [hL]
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h0pre : (0 : ℂ) ∈ L ⁻¹' U := by simp [h0U]
  -- `g` is differentiable on the closed disc of the radius `ρ`
  have hd : DifferentiableOn ℂ (fun ε : ℂ => fderiv ℂ W (ε • B) δB) (closedBall 0 ρ) := by
    rw [hg]
    intro ε hε
    have hLε : L ε ∈ U := by
      rw [hL, hUdef, mem_ball_zero_iff, norm_smul]
      rw [mem_closedBall_zero_iff] at hε
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hε (norm_nonneg _)) hρB
    exact ((hF _ hLε).differentiableAt.comp ε L.differentiableAt).differentiableWithinAt
  have hps := hd.hasFPowerSeriesOnBall hρ
  have hfac := hps.factorial_smul (1 : ℂ) k
  -- the derivative of `g` on `(1, …, 1)`
  have hcomp : iteratedFDeriv ℂ k (fun ε : ℂ => fderiv ℂ W (ε • B) δB) 0 (fun _ => 1) =
      iteratedFDeriv ℂ k (fun x => fderiv ℂ W x δB) 0 (fun _ => B) := by
    rw [hg, ← iteratedFDerivWithin_of_isOpen k hpre h0pre,
      L.iteratedFDerivWithin_comp_right (hF.contDiffOn hU.uniqueDiffOn) hU.uniqueDiffOn hpre.uniqueDiffOn
        (by simpa using h0U) (le_refl (k : WithTop ℕ∞))]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL, one_smul, zero_smul]
    rw [iteratedFDerivWithin_of_isOpen k hU h0U]
  -- the application to `δB` commutes with the derivatives
  have hleft : iteratedFDeriv ℂ k (fun x => fderiv ℂ W x δB) 0 (fun _ => B) =
      iteratedFDeriv ℂ k (fun y => fderiv ℂ W y) 0 (fun _ => B) δB := by
    have e : (fun x => fderiv ℂ W x δB) = (ContinuousLinearMap.apply ℂ ℂ δB) ∘ fderiv ℂ W := rfl
    rw [e, (ContinuousLinearMap.apply ℂ ℂ δB).iteratedFDeriv_comp_left
      ((hW.fderiv 0 h0U).contDiffAt) (le_refl (k : WithTop ℕ∞))]
    rfl
  have hright := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := W) (x := 0)
    (Fin.snoc (fun _ : Fin k => B) δB : Fin (k + 1) → E)
  simp only [Fin.init_snoc, Fin.snoc_last] at hright
  have hperm : iteratedFDeriv ℂ (k + 1) W 0 (Fin.snoc (fun _ : Fin k => B) δB : Fin (k + 1) → E) =
      iteratedFDeriv ℂ (k + 1) W 0 (Fin.cons δB fun _ : Fin k => B) := by
    rw [Fin.snoc_eq_cons_rotate]
    exact iteratedFDeriv_perm hU hW h0U _ (finRotate (k + 1))
  -- assembly
  have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  unfold Jet.cf
  rw [FormalMultilinearSeries.coeff]
  rw [hcomp, hleft, ← hright, hperm, nsmul_eq_mul] at hfac
  rw [← hfac]
  field_simp
  rfl

end RetainedNear
end CoreLean

end
