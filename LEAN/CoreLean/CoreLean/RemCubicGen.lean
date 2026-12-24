module

public import CoreLean.RemOrder
public import CoreLean.RAF20

@[expose] public section

/-! # Vanishing to the third order: the calculus

For the proof of `lem:remainder-local`(i), "the terms with the factor `g⁻²` vanish to the third order in `A`", in the
library's form `RetainedPotentialCubic` (`f(0) = 0`, `f'(0) = 0`, `f''(0) = 0`):
* `fderiv2_comp_crit`: `(f ∘ h)''(0)(v, u) = f''(h(0))(h'(0)v, h'(0)u)` where `f'(h(0)) = 0`;
* `fderiv2_quad`: the second derivative of `x ↦ β(x, x)` is `β + βᵀ`;
* `bilin_derivs`: for `P(0) = Q(0) = 0`, `x ↦ β(Px, Qx)` vanishes with its first derivative at `0`, and its second
  derivative is `(v, u) ↦ β(P'v, Q'u) + β(P'u, Q'v)`;
* `cubic_const_mul`, `cubic_sub`, `cubic_sum`;
* `cubic_sub_secondPart`: `f − secondPart f` vanishes to the third order where `f(0) = 0` and `f'(0) = 0`;
* `T2_eq_zero_of_potCubic`: `T₂f = 0` for `f` vanishing to the third order. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

open WalkLocal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The second derivative of a composition at a critical point.** -/
theorem fderiv2_comp_crit {f : V → ℂ} {h : E → V} (hf : ContDiffAt ℂ 2 f (h 0)) (hh : ContDiffAt ℂ 2 h 0)
    (hf1 : fderiv ℂ f (h 0) = 0) (v u : E) :
    fderiv ℂ (fderiv ℂ (f ∘ h)) 0 v u = fderiv ℂ (fderiv ℂ f) (h 0) (fderiv ℂ h 0 v) (fderiv ℂ h 0 u) := by
  have hdf : ∀ᶠ y in 𝓝 (h 0), DifferentiableAt ℂ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hdh : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ h x :=
    (hh.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hdf' : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f (h x) := hh.continuousAt.eventually hdf
  have hEq : fderiv ℂ (f ∘ h) =ᶠ[𝓝 0] fun x => (fderiv ℂ f (h x)).comp (fderiv ℂ h x) := by
    filter_upwards [hdh, hdf'] with x hx hfx
    exact fderiv_comp x hfx hx
  rw [hEq.fderiv_eq]
  have hD1 : DifferentiableAt ℂ (fderiv ℂ f) (h 0) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD2 : DifferentiableAt ℂ (fderiv ℂ h) 0 :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun x => fderiv ℂ f (h x)) ((fderiv ℂ (fderiv ℂ f) (h 0)).comp (fderiv ℂ h 0)) 0 :=
    hD1.hasFDerivAt.comp 0 (hh.differentiableAt (by norm_num)).hasFDerivAt
  have hC := hA.clm_comp hD2.hasFDerivAt
  rw [hC.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hf1]
  simp

section Quad

variable (β : V →L[ℂ] V →L[ℂ] ℂ)

/-- The derivative of `x ↦ β(x, x)` at `y` is `β(y, ·) + β(·, y)`. -/
theorem hasFDerivAt_quad (y : V) : HasFDerivAt (fun x => β x x) ((β + β.flip) y) y := by
  have h := β.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
  refine h.congr_fderiv ?_
  ext w
  simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]

/-- **The second derivative of `x ↦ β(x, x)` is `β + βᵀ`.** -/
theorem fderiv2_quad (y : V) : fderiv ℂ (fderiv ℂ (fun x => β x x)) y = β + β.flip := by
  have e : fderiv ℂ (fun x => β x x) = fun y => (β + β.flip) y := funext fun y => (hasFDerivAt_quad β y).fderiv
  rw [e]
  exact (β + β.flip).fderiv

/-- `x ↦ β(x, x)` is holomorphic. -/
theorem analyticAt_quad (y : V) : AnalyticAt ℂ (fun x => β x x) y := by
  have hp : AnalyticAt ℂ (fun x : V => (x, x)) y := analyticAt_id.prod analyticAt_id
  have hc : AnalyticAt ℂ ((fun p : V × V => β p.1 p.2) ∘ fun x => (x, x)) y :=
    AnalyticAt.comp (g := fun p : V × V => β p.1 p.2) (β.analyticAt_bilinear (y, y)) hp
  exact hc

end Quad

/-- **The derivatives at `0` of `x ↦ β(Px, Qx)` for `P(0) = Q(0) = 0`.** -/
theorem bilin_derivs (β : V →L[ℂ] V →L[ℂ] ℂ) {P Q : E → V} (hP : ContDiffAt ℂ 2 P 0) (hQ : ContDiffAt ℂ 2 Q 0)
    (hP0 : P 0 = 0) (hQ0 : Q 0 = 0) :
    β (P 0) (Q 0) = 0 ∧ fderiv ℂ (fun x => β (P x) (Q x)) 0 = 0 ∧
      ∀ v u, fderiv ℂ (fderiv ℂ (fun x => β (P x) (Q x))) 0 v u =
        β (fderiv ℂ P 0 v) (fderiv ℂ Q 0 u) + β (fderiv ℂ P 0 u) (fderiv ℂ Q 0 v) := by
  set βh : V × V →L[ℂ] V × V →L[ℂ] ℂ :=
    β.bilinearComp (ContinuousLinearMap.fst ℂ V V) (ContinuousLinearMap.snd ℂ V V)
  set F : V × V → ℂ := fun p => βh p p
  set H : E → V × V := fun x => (P x, Q x)
  have hfun : (fun x => β (P x) (Q x)) = F ∘ H := rfl
  have hH0 : H 0 = 0 := by simp [H, hP0, hQ0]
  have hF : ContDiffAt ℂ 2 F (H 0) := (analyticAt_quad βh (H 0)).contDiffAt
  have hH : ContDiffAt ℂ 2 H 0 := hP.prodMk hQ
  have hF1 : fderiv ℂ F (H 0) = 0 := by
    rw [(hasFDerivAt_quad βh (H 0)).fderiv, hH0, map_zero]
  have hH' : fderiv ℂ H 0 = (fderiv ℂ P 0).prod (fderiv ℂ Q 0) :=
    DifferentiableAt.fderiv_prodMk (hP.differentiableAt (by norm_num)) (hQ.differentiableAt (by norm_num))
  refine ⟨by rw [hP0, map_zero, zero_apply], ?_, fun v u => ?_⟩
  · have hHd : DifferentiableAt ℂ H 0 := hH.differentiableAt (by norm_num)
    have hFd : DifferentiableAt ℂ F (H 0) := hF.differentiableAt (by norm_num)
    rw [hfun, fderiv_comp 0 hFd hHd, hF1, ContinuousLinearMap.zero_comp]
  · rw [hfun, fderiv2_comp_crit hF hH hF1, fderiv2_quad, hH']
    simp [βh]

/-- A constant multiple of a function vanishing to the third order. -/
theorem cubic_const_mul {f : E → ℂ} (hf : ContDiffAt ℂ 2 f 0) (c : RetainedPotentialCubic f) (a : ℂ) :
    RetainedPotentialCubic (fun x => a * f x) := by
  have hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f x :=
    (hf.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hEq : fderiv ℂ (fun x => a * f x) =ᶠ[𝓝 0] fun x => a • fderiv ℂ f x := by
    filter_upwards [hd] with x hx
    exact fderiv_const_mul hx a
  have hD : DifferentiableAt ℂ (fderiv ℂ f) 0 :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine ⟨by simp [c.1], ?_, ?_⟩
  · rw [hEq.eq_of_nhds, c.2.1, smul_zero]
  · rw [hEq.fderiv_eq, fderiv_fun_const_smul hD, c.2.2, smul_zero]

/-- The difference of two functions vanishing to the third order. -/
theorem cubic_sub {f₁ f₂ : E → ℂ} (h₁ : ContDiffAt ℂ 2 f₁ 0) (h₂ : ContDiffAt ℂ 2 f₂ 0)
    (c₁ : RetainedPotentialCubic f₁) (c₂ : RetainedPotentialCubic f₂) :
    RetainedPotentialCubic (fun x => f₁ x - f₂ x) := by
  have e : (fun x => f₁ x - f₂ x) = fun x => f₁ x + (-1) * f₂ x := funext fun x => by ring
  rw [e]
  exact cubic_add h₁ (contDiffAt_const.mul h₂) c₁ (cubic_const_mul h₂ c₂ (-1))

/-- A finite sum of functions vanishing to the third order. -/
theorem cubic_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℂ} (hf : ∀ i ∈ s, ContDiffAt ℂ 2 (f i) 0)
    (c : ∀ i ∈ s, RetainedPotentialCubic (f i)) : RetainedPotentialCubic (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨rfl, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ContDiffAt ℂ 2 (fun x => ∑ j ∈ s, f j x) 0 :=
      ContDiffAt.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact cubic_add (hf i (Finset.mem_insert_self i s)) hs (c i (Finset.mem_insert_self i s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) (fun j hj => c j (Finset.mem_insert_of_mem hj)))

/-- **`f − secondPart f` vanishes to the third order** for `f` holomorphic at `0` with `f(0) = 0`, `f'(0) = 0`. -/
theorem cubic_sub_secondPart {f : E → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (h1 : fderiv ℂ f 0 = 0) :
    RetainedPotentialCubic (fun x => f x - RetainedUnit.secondPart f x) := by
  set D2 := fderiv ℂ (fderiv ℂ f) 0
  set β : E →L[ℂ] E →L[ℂ] ℂ := (2 : ℂ)⁻¹ • D2
  have hq : (fun x => f x - RetainedUnit.secondPart f x) = fun x => f x - β x x := by
    funext x; simp [RetainedUnit.secondPart, β, D2]
  rw [hq]
  have hsym : ∀ v w, D2 v w = D2 w v :=
    (hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have hd : ∀ᶠ x in 𝓝 (0 : E), DifferentiableAt ℂ f x :=
    hf.eventually_analyticAt.mono fun x hx => hx.differentiableAt
  have hEq : fderiv ℂ (fun x => f x - β x x) =ᶠ[𝓝 0] fun x => fderiv ℂ f x - (β + β.flip) x := by
    filter_upwards [hd] with x hx
    rw [fderiv_fun_sub hx (hasFDerivAt_quad β x).differentiableAt, (hasFDerivAt_quad β x).fderiv]
  have hD : DifferentiableAt ℂ (fderiv ℂ f) 0 := hf.fderiv.differentiableAt
  refine ⟨by simp [h0], ?_, ?_⟩
  · rw [hEq.eq_of_nhds, h1, map_zero, sub_zero]
  · rw [hEq.fderiv_eq, fderiv_fun_sub hD (β + β.flip).differentiableAt, (β + β.flip).fderiv]
    ext v w
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.zero_apply, β, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [hsym w v]
    ring

/-- **`T₂f = 0`** for `f` vanishing to the third order. -/
theorem T2_eq_zero_of_potCubic {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (ι → F) → ℂ} (c : RetainedPotentialCubic f) (A : ι → F) : T2 f A = 0 := by
  unfold T2
  rw [c.1, c.2.1, c.2.2]
  simp

end RemainderLocal
end CoreLean
