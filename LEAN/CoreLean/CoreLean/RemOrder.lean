module

public import CoreLean.RemT2Cubic
public import CoreLean.RetainedSecondPart

@[expose] public section

/-! # The orders of vanishing at `0`

For the proof of `lem:remainder-local`(i) ("the terms with the factor `g⁻²` vanish to the third order"):
* `order_two_of_sq`: a holomorphic function with `‖f(x)‖ ≤ K‖x‖²` near `0` has `f(0) = 0` and `Df(0) = 0`;
* `secondPart_comp_left`: `secondPart (L ∘ f) = L ∘ secondPart f` for a continuous linear map `L`;
* `T2_eq_secondPart`: `T₂f(A) = f(0) + Df(0)A + secondPart f A`. -/

open Metric Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **A function of the second order vanishes with its first derivative at `0`.** -/
theorem order_two_of_sq {f : E → V} {r K : ℝ} (hr : 0 < r) (hf : DifferentiableAt ℂ f 0)
    (hK : ∀ x : E, ‖x‖ ≤ r → ‖f x‖ ≤ K * ‖x‖ ^ 2) : f 0 = 0 ∧ fderiv ℂ f 0 = 0 := by
  have h0 : f 0 = 0 := by
    have h := hK 0 (by rw [norm_zero]; exact hr.le)
    rw [norm_zero, zero_pow (by norm_num), mul_zero] at h
    exact norm_le_zero_iff.1 h
  refine ⟨h0, ?_⟩
  -- `f = o(x)` at `0`, hence the derivative is `0`
  have hlit : (fun x => f x) =o[𝓝 0] fun x => x := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [ball_mem_nhds (0 : E) (lt_min hr (show 0 < ε / (|K| + 1) by positivity))] with x hx
    rw [mem_ball_zero_iff] at hx
    have hxr : ‖x‖ ≤ r := hx.le.trans (min_le_left _ _)
    have hxe : ‖x‖ ≤ ε / (|K| + 1) := hx.le.trans (min_le_right _ _)
    calc ‖f x‖ ≤ K * ‖x‖ ^ 2 := hK x hxr
      _ ≤ |K| * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ = (|K| * ‖x‖) * ‖x‖ := by ring
      _ ≤ ε * ‖x‖ := by
          gcongr
          calc |K| * ‖x‖ ≤ (|K| + 1) * (ε / (|K| + 1)) := by
                gcongr
                · linarith
            _ = ε := by field_simp
  have hd : HasFDerivAt f (0 : E →L[ℂ] V) 0 := by
    refine HasFDerivAt.of_isLittleO ?_
    simpa [h0] using hlit
  exact hd.fderiv

/-- **`secondPart (L ∘ f) = L (secondPart f)`** for a continuous linear map `L` and `f` holomorphic near `0`. -/
theorem secondPart_comp_left [CompleteSpace V] (L : V →L[ℂ] W) {f : E → V} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : AnalyticOnNhd ℂ f (ball 0 ρ)) (B : E) :
    RetainedUnit.secondPart (fun x => L (f x)) B = L (RetainedUnit.secondPart f B) := by
  have hev : fderiv ℂ (fun x => L (f x)) =ᶠ[𝓝 (0 : E)] fun x => (L.compL ℂ E V W) (fderiv ℂ f x) := by
    filter_upwards [ball_mem_nhds (0 : E) hρ] with x hx
    have hfx := (hf x hx).differentiableAt
    rw [show (fun x => L (f x)) = L ∘ f from rfl, fderiv_comp x L.differentiableAt hfx, L.fderiv]
    rfl
  unfold RetainedUnit.secondPart
  rw [hev.fderiv_eq]
  have hf1 : DifferentiableAt ℂ (fderiv ℂ f) 0 := (hf.fderiv 0 (mem_ball_self hρ)).differentiableAt
  rw [fderiv_comp' (0 : E) ((L.compL ℂ E V W).differentiableAt) hf1, (L.compL ℂ E V W).fderiv]
  simp [map_smul]

/-- **`T₂f(A) = f(0) + Df(0)A + secondPart f A`.** -/
theorem T2_eq_secondPart {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (ι → F) → ℂ) (A : ι → F) :
    T2 f A = f 0 + fderiv ℂ f 0 A + RetainedUnit.secondPart f A := by
  unfold T2 RetainedUnit.secondPart
  simp only [smul_eq_mul]
  ring


section T2alg

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- **`T₂` is additive** for functions holomorphic at `0`. -/
theorem T2_add {f g : (ι → F) → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (A : ι → F) :
    T2 (fun x => f x + g x) A = T2 f A + T2 g A := by
  have hd1 : fderiv ℂ (fun x => f x + g x) =ᶠ[𝓝 (0 : ι → F)] fun x => fderiv ℂ f x + fderiv ℂ g x := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
    exact fderiv_add hfx.differentiableAt hgx.differentiableAt
  unfold T2
  rw [hd1.fderiv_eq, fderiv_fun_add hf.fderiv.differentiableAt hg.fderiv.differentiableAt,
    fderiv_fun_add hf.differentiableAt hg.differentiableAt]
  simp only [ContinuousLinearMap.add_apply]
  ring

/-- **`T₂` commutes with the multiplication by a number.** -/
theorem T2_const_mul {f : (ι → F) → ℂ} (hf : AnalyticAt ℂ f 0) (a : ℂ) (A : ι → F) :
    T2 (fun x => a * f x) A = a * T2 f A := by
  have hd1 : fderiv ℂ (fun x => a * f x) =ᶠ[𝓝 (0 : ι → F)] fun x => a • fderiv ℂ f x := by
    filter_upwards [hf.eventually_analyticAt] with x hfx
    exact fderiv_const_mul hfx.differentiableAt a
  unfold T2
  rw [hd1.fderiv_eq, fderiv_fun_const_smul hf.fderiv.differentiableAt, fderiv_const_mul hf.differentiableAt]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- **`T₂(f − T₂f) = 0`** for `f` holomorphic and bounded on a ball. -/
theorem T2_sub_T2 {f : (ι → F) → ℂ} {R Fb : ℝ} (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball 0 R))
    (hb : ∀ A ∈ ball (0 : ι → F) R, ‖f A‖ ≤ Fb) (A : ι → F) : T2 (fun x => f x - T2 f x) A = 0 := by
  have hFb : 0 ≤ Fb := (norm_nonneg _).trans (hb 0 (mem_ball_self hR))
  -- `T₂f` is a polynomial, holomorphic and bounded on the ball
  set D1 := fderiv ℂ f 0
  set D2 := fderiv ℂ (fderiv ℂ f) 0
  have hT : (fun x => T2 f x) = fun x => f 0 + D1 x + 1 / 2 * D2 x x := rfl
  have hTa : AnalyticOnNhd ℂ (fun x => T2 f x) (ball 0 R) := by
    rw [hT]
    intro x _
    have h2 : AnalyticAt ℂ (fun x => D2 x x) x := by
      have hp : AnalyticAt ℂ (fun y : ι → F => (y, y)) x := analyticAt_id.prod analyticAt_id
      have hc : AnalyticAt ℂ ((fun p : (ι → F) × (ι → F) => D2 p.1 p.2) ∘ fun y => (y, y)) x :=
        AnalyticAt.comp (g := fun p : (ι → F) × (ι → F) => D2 p.1 p.2) (D2.analyticAt_bilinear (x, x)) hp
      exact hc
    exact (analyticAt_const.add (D1.analyticAt x)).add (analyticAt_const.mul h2)
  set K := ‖f 0‖ + ‖D1‖ * R + 1 / 2 * ‖D2‖ * R ^ 2
  have hTb : ∀ x ∈ ball (0 : ι → F) R, ‖T2 f x‖ ≤ K := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    show ‖f 0 + D1 x + 1 / 2 * D2 x x‖ ≤ K
    calc ‖f 0 + D1 x + 1 / 2 * D2 x x‖ ≤ ‖f 0‖ + ‖D1 x‖ + ‖(1 / 2 : ℂ)‖ * ‖D2 x x‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖f 0‖ + ‖D1‖ * R + 1 / 2 * (‖D2‖ * R * R) := by
          have h1 : ‖D1 x‖ ≤ ‖D1‖ * R := (D1.le_opNorm x).trans (by gcongr)
          have h2 : ‖D2 x x‖ ≤ ‖D2‖ * R * R :=
            (D2.le_opNorm₂ x x).trans (by gcongr)
          have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [this]
          gcongr
      _ = K := by ring
  -- the cubic bound of `f − T₂f` on the ball of the radius `R/2`
  refine T2_eq_zero_of_cubic (F := Fb + K) (C := 1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * Fb / R ^ 3))
    (r := R / 2) hR (by positivity) (hf.sub hTa) (fun x hx => (norm_sub_le _ _).trans (add_le_add (hb x hx) (hTb x hx)))
    (fun x hx => ?_) A
  have hxb : x ∈ ball (0 : ι → F) R := by rw [mem_ball_zero_iff]; linarith
  show ‖f x - T2 f x‖ ≤ _
  rw [taylor_three hf hxb]
  calc ‖1 / 2 * ∑ b, ∑ b', Qf f x b b' (x b) (x b')‖
      ≤ 1 / 2 * ∑ b : ι, ∑ b' : ι, 243 * Fb * ‖x‖ / R ^ 3 * ‖x‖ * ‖x‖ := by
        rw [norm_mul]
        have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [this]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun b' _ => ?_))
        calc ‖Qf f x b b' (x b) (x b')‖ ≤ ‖Qf f x b b'‖ * ‖x b‖ * ‖x b'‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ 243 * Fb * ‖x‖ / R ^ 3 * ‖x‖ * ‖x‖ := by
              gcongr
              · exact norm_Qf_le hR hf hb hx b b'
              · exact norm_le_pi_norm x b
              · exact norm_le_pi_norm x b'
    _ = 1 / 2 * (Fintype.card ι : ℝ) ^ 2 * (243 * Fb / R ^ 3) * ‖x‖ ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end T2alg

end RemainderLocal
end CoreLean
