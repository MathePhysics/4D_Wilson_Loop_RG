module

public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! # Holomorphic maps of several variables are analytic, I: the Cauchy formula on the torus

BALABAN_CORE.tex calls *holomorphic* a map which is complex differentiable on an open subset of a finite-dimensional
complex space, and uses that such a map is analytic (its power series in the parameters, the estimates of Cauchy on
polydiscs). Mathlib proves this for maps of one complex variable only (`DifferentiableOn.analyticAt`). We prove it
in several variables by the classical route: the Cauchy formula on the torus (this file), the expansion of its kernel
in a multiple geometric series, and the regrouping of the multiple power series by degrees.

`cauchy_torus`: for `f : ℂⁿ → E` complex differentiable on the closed polydisc `|ζ_i − c_i| ≤ R_i`, `R_i > 0`, and `z` in
the open polydisc,
`∯ ζ in T(c, R), (Π_i (ζ_i − z_i)⁻¹) • f(ζ) = (2πi)ⁿ • f(z)`.
The proof is by induction on `n`: `torusIntegral_succ` separates the first variable, the formula in the other variables
applies to `y ↦ f(x, y)` for `x` on the circle, and the formula of one variable (`DifferentiableOn.circleIntegral_sub_inv_smul`)
to `x ↦ f(x, z')`.
* `closedPoly`, `openPoly`, `cauchy_torus`. -/

open Complex Set MeasureTheory Metric
open scoped Real

noncomputable section

namespace CoreLean
namespace HoloOsgood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The closed polydisc `|ζ_i − c_i| ≤ R_i`. -/
def closedPoly {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) : Set (Fin n → ℂ) := {ζ | ∀ i, ‖ζ i - c i‖ ≤ R i}

/-- The open polydisc `|ζ_i − c_i| < R_i`. -/
def openPoly {n : ℕ} (c : Fin n → ℂ) (R : Fin n → ℝ) : Set (Fin n → ℂ) := {ζ | ∀ i, ‖ζ i - c i‖ < R i}

/-- The torus lies in the closed polydisc. -/
lemma torusMap_mem_closedPoly {n : ℕ} (c : Fin n → ℂ) {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i) (θ : Fin n → ℝ) :
    torusMap c R θ ∈ closedPoly c R := fun i => by
  simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hR i),
    Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]

/-- On the torus, `ζ_i ≠ z_i` for `z` in the open polydisc. -/
lemma torusMap_ne {n : ℕ} {c z : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 ≤ R i) (hz : z ∈ openPoly c R)
    (θ : Fin n → ℝ) (i : Fin n) : torusMap c R θ i - z i ≠ 0 := by
  intro h
  have h1 : ‖torusMap c R θ i - c i‖ = R i := by
    simp only [torusMap, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hR i),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [sub_eq_zero.1 h] at h1
  exact absurd (hz i) (by rw [h1]; exact lt_irrefl _)

/-- **The Cauchy formula on the torus** (see the module documentation). -/
theorem cauchy_torus : ∀ (n : ℕ) (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) (R : Fin n → ℝ), (∀ i, 0 < R i) →
    DifferentiableOn ℂ f (closedPoly c R) → ∀ z ∈ openPoly c R,
      (∯ ζ in T(c, R), (∏ i, (ζ i - z i)⁻¹) • f ζ) = (2 * π * I) ^ n • f z
  | 0, f, c, R, _, _, z, _ => by
    rw [torusIntegral_dim0]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, pow_zero]
    exact congrArg f (Subsingleton.elim c z)
  | n + 1, f, c, R, hR, hd, z, hz => by
    have hR0 : ∀ i, 0 ≤ R i := fun i => (hR i).le
    -- the integrand is continuous on the torus, hence integrable
    have hint : TorusIntegrable (fun ζ => (∏ i, (ζ i - z i)⁻¹) • f ζ) c R := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set subset_rfl
      refine Continuous.continuousOn ?_
      have hfc : Continuous fun θ => f (torusMap c R θ) :=
        hd.continuousOn.comp_continuous (by unfold torusMap; fun_prop) (torusMap_mem_closedPoly c hR0)
      refine Continuous.smul ?_ hfc
      exact continuous_finsetProd _ fun i _ =>
        Continuous.inv₀ (by unfold torusMap; fun_prop) fun θ => torusMap_ne hR0 hz θ i
    rw [torusIntegral_succ hint]
    -- the inner integral by the formula in the other variables
    have hinner : ∀ x ∈ sphere (c 0) (R 0),
        (∯ y in T(c ∘ Fin.succ, R ∘ Fin.succ),
          (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - z i)⁻¹) • f (Fin.cons x y)) =
        (x - z 0)⁻¹ • ((2 * π * I) ^ n • f (Fin.cons x (z ∘ Fin.succ))) := fun x hx => by
      have hdy : DifferentiableOn ℂ (fun y : Fin n → ℂ => f (Fin.cons x y)) (closedPoly (c ∘ Fin.succ) (R ∘ Fin.succ)) := by
        refine hd.comp (by fun_prop) fun y hy => ?_
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; rw [mem_sphere_iff_norm] at hx; exact hx.le
        · simpa using hy j
      have hzy : z ∘ Fin.succ ∈ openPoly (c ∘ Fin.succ) (R ∘ Fin.succ) := fun j => hz j.succ
      have h := cauchy_torus n (fun y => f (Fin.cons x y)) (c ∘ Fin.succ) (R ∘ Fin.succ) (fun j => hR j.succ) hdy
        (z ∘ Fin.succ) hzy
      have e : ∀ y : Fin n → ℂ, (∏ i, ((Fin.cons x y : Fin (n + 1) → ℂ) i - z i)⁻¹) • f (Fin.cons x y) =
          (x - z 0)⁻¹ • ((∏ j, (y j - (z ∘ Fin.succ) j)⁻¹) • f (Fin.cons x y)) := fun y => by
        rw [Fin.prod_univ_succ, smul_smul]
        simp
      simp only [e]
      rw [torusIntegral_smul, h]
    rw [circleIntegral.integral_congr (hR0 0) hinner]
    -- the outer integral by the formula of one variable
    have hdx : DifferentiableOn ℂ (fun x : ℂ => f (Fin.cons x (z ∘ Fin.succ))) (closedBall (c 0) (R 0)) := by
      refine hd.comp (by fun_prop) fun x hx => ?_
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]; rw [mem_closedBall, dist_eq_norm] at hx; exact hx
      · simp only [Fin.cons_succ, Function.comp_apply]; exact (hz j.succ).le
    have hz0 : z 0 ∈ ball (c 0) (R 0) := by rw [mem_ball, dist_eq_norm]; exact hz 0
    have h1 := hdx.circleIntegral_sub_inv_smul hz0
    have e2 : (fun x : ℂ => (x - z 0)⁻¹ • ((2 * π * I) ^ n • f (Fin.cons x (z ∘ Fin.succ)))) =
        fun x => (2 * π * I) ^ n • ((x - z 0)⁻¹ • f (Fin.cons x (z ∘ Fin.succ))) := funext fun x => by
      rw [smul_comm]
    rw [e2, circleIntegral.integral_smul, h1, smul_smul, ← pow_succ]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

end HoloOsgood
end CoreLean
