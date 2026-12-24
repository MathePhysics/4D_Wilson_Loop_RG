/-
`thm:fluctuation-propagator` of BALABAN_CORE.tex, (ii) and (iii), in abstract form:

* `gauge_fixing_RDGDR` (`eq:gauge-fixing-identities`, the third): `RD^*G₁DR = R` from `G₁DR = DG'R`, `D^*D = Δ_𝐔` on the
  `0`-forms, `Δ_𝐔G' = I - Q'^*𝖺Q'G'`, `R² = R`, and `Q'G'R = 0`;
* `fluct_projection` ((ii)): with `𝔓 = I - G₁Q^*(QG₁Q^*)^{-1}Q - G₁DRD^*` and
  `𝔊 = G₁ - G₁DRD^*G₁ - G₁Q^*(QG₁Q^*)^{-1}QG₁`: `Q𝔓 = 0`, `RD^*𝔓 = 0`, `𝔓A = A` for `QA = 0`, `RD^*A = 0`, `𝔓² = 𝔓`,
  `𝔊 = 𝔓G₁ = G₁𝔓^T` (with `𝔓^T = I - Q^*(QG₁Q^*)^{-1}QG₁ - DRD^*G₁`);
* `fluct_bound` ((i), the constant `C₅ + 2E_QC₆C₅ + C₇`);
* `proj_form` ((iii), `⟨J, 𝔊J⟩ = (w, w)₁ ≥ 0`);
* `gaussian_shift` ((iii), "since `w ∈ 𝒮` and the Lebesgue measure of `𝒮` is invariant under translations,
  `(A, w)₁ - ½(A, A)₁ = ½(w, w)₁ - ½(A - w, A - w)₁` gives `eq:fluctuation-covariance`"): on a finite-dimensional real inner
  product space, `∫e^{⟨A, w⟩ - ½⟨A, A⟩}dA = e^{½⟨w, w⟩}∫e^{-½⟨A, A⟩}dA`.
-/
module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory

noncomputable section

namespace CoreLean
namespace FluctuationPropagator

section Algebra

variable {V₀ V₁ W W' : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W]
  [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- **`RD^*G₁DR = R`.** -/
theorem gauge_fixing_RDGDR (D : V₀ →ₗ[ℂ] V₁) (Ds : V₁ →ₗ[ℂ] V₀) (G₁ : V₁ →ₗ[ℂ] V₁) (Gp R ΔU : V₀ →ₗ[ℂ] V₀)
    (Qp : V₀ →ₗ[ℂ] W') (Qps : W' →ₗ[ℂ] V₀) (aQ : W' →ₗ[ℂ] W')
    (h1 : G₁ ∘ₗ D ∘ₗ R = D ∘ₗ Gp ∘ₗ R) (hΔ : Ds ∘ₗ D = ΔU)
    (hΔG : ΔU ∘ₗ Gp = LinearMap.id - Qps ∘ₗ aQ ∘ₗ Qp ∘ₗ Gp) (hRR : R ∘ₗ R = R) (hQGR : Qp ∘ₗ Gp ∘ₗ R = 0) :
    R ∘ₗ Ds ∘ₗ G₁ ∘ₗ D ∘ₗ R = R := by
  calc R ∘ₗ Ds ∘ₗ G₁ ∘ₗ D ∘ₗ R = R ∘ₗ (Ds ∘ₗ D) ∘ₗ Gp ∘ₗ R := by
        rw [h1]; simp only [LinearMap.comp_assoc]
    _ = R ∘ₗ (ΔU ∘ₗ Gp) ∘ₗ R := by rw [hΔ]; simp only [LinearMap.comp_assoc]
    _ = R ∘ₗ R - R ∘ₗ Qps ∘ₗ aQ ∘ₗ (Qp ∘ₗ Gp ∘ₗ R) := by
        rw [hΔG, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp]; simp only [LinearMap.comp_assoc]
    _ = R := by rw [hQGR, hRR]; simp

/-- **The projection `𝔓` and the covariance `𝔊`.** -/
theorem fluct_projection (D : V₀ →ₗ[ℂ] V₁) (Ds : V₁ →ₗ[ℂ] V₀) (G₁ : V₁ →ₗ[ℂ] V₁) (R : V₀ →ₗ[ℂ] V₀)
    (Q : V₁ →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V₁) (C : W →ₗ[ℂ] W)
    (hC : Q ∘ₗ G₁ ∘ₗ Qs ∘ₗ C = LinearMap.id) (hRDGDR : R ∘ₗ Ds ∘ₗ G₁ ∘ₗ D ∘ₗ R = R)
    (hQGDR : Q ∘ₗ G₁ ∘ₗ D ∘ₗ R = 0) (hRDGQ : R ∘ₗ Ds ∘ₗ G₁ ∘ₗ Qs = 0) :
    let P := LinearMap.id - G₁ ∘ₗ Qs ∘ₗ C ∘ₗ Q - G₁ ∘ₗ D ∘ₗ R ∘ₗ Ds
    Q ∘ₗ P = 0 ∧ R ∘ₗ Ds ∘ₗ P = 0 ∧ (∀ A, Q A = 0 → R (Ds A) = 0 → P A = A) ∧ P ∘ₗ P = P ∧
      P ∘ₗ G₁ = G₁ - G₁ ∘ₗ D ∘ₗ R ∘ₗ Ds ∘ₗ G₁ - G₁ ∘ₗ Qs ∘ₗ C ∘ₗ Q ∘ₗ G₁ ∧
      G₁ ∘ₗ (LinearMap.id - Qs ∘ₗ C ∘ₗ Q ∘ₗ G₁ - D ∘ₗ R ∘ₗ Ds ∘ₗ G₁) =
        G₁ - G₁ ∘ₗ D ∘ₗ R ∘ₗ Ds ∘ₗ G₁ - G₁ ∘ₗ Qs ∘ₗ C ∘ₗ Q ∘ₗ G₁ := by
  intro P
  have hC' : ∀ w, Q (G₁ (Qs (C w))) = w := fun w => LinearMap.congr_fun hC w
  have h2' : ∀ f, R (Ds (G₁ (D (R f)))) = R f := fun f => LinearMap.congr_fun hRDGDR f
  have h3' : ∀ f, Q (G₁ (D (R f))) = 0 := fun f => LinearMap.congr_fun hQGDR f
  have h4' : ∀ w, R (Ds (G₁ (Qs w))) = 0 := fun w => LinearMap.congr_fun hRDGQ w
  have hQP : Q ∘ₗ P = 0 := LinearMap.ext fun A => by
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hC', h3',
      LinearMap.zero_apply, sub_self, sub_zero]
  have hRP : R ∘ₗ Ds ∘ₗ P = 0 := LinearMap.ext fun A => by
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h4', h2',
      LinearMap.zero_apply, sub_zero, sub_self]
  have hfix : ∀ A, Q A = 0 → R (Ds A) = 0 → P A = A := fun A hQ hR => by
    simp only [P, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, hQ, hR, map_zero, sub_zero]
  refine ⟨hQP, hRP, hfix, ?_, ?_, ?_⟩
  · refine LinearMap.ext fun A => ?_
    rw [LinearMap.comp_apply]
    exact hfix _ (LinearMap.congr_fun hQP A) (LinearMap.congr_fun hRP A)
  · simp only [P, LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]
    abel
  · simp only [LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_assoc]
    abel

/-- **The form of a symmetric projection** ((iii): `⟨J, 𝔊J⟩ = (G₁J, 𝔓G₁J)₁ = (w, w)₁`, `w = 𝔓G₁J`):
`B(x, Px) = B(Px, Px)` for `P` symmetric with respect to `B` and `P² = P`. -/
theorem proj_form {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (P : V →ₗ[ℝ] V)
    (hP : ∀ x y, B (P x) y = B x (P y)) (hPP : ∀ x, P (P x) = P x) (x : V) : B x (P x) = B (P x) (P x) := by
  rw [hP, hPP]

end Algebra

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- **The Gaussian integral after the completion of the square.** -/
theorem gaussian_shift (w : E) :
    ∫ A : E, Real.exp (⟪A, w⟫_ℝ - 1 / 2 * ⟪A, A⟫_ℝ) =
      Real.exp (1 / 2 * ⟪w, w⟫_ℝ) * ∫ A : E, Real.exp (-(1 / 2 * ⟪A, A⟫_ℝ)) := by
  have e : ∀ A : E, Real.exp (⟪A, w⟫_ℝ - 1 / 2 * ⟪A, A⟫_ℝ) =
      Real.exp (1 / 2 * ⟪w, w⟫_ℝ) * Real.exp (-(1 / 2 * ⟪A - w, A - w⟫_ℝ)) := fun A => by
    rw [← Real.exp_add]
    congr 1
    simp only [inner_sub_left, inner_sub_right, real_inner_comm w A]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  congr 1
  exact integral_sub_right_eq_self (fun A : E => Real.exp (-(1 / 2 * ⟪A, A⟫_ℝ))) w

/-- **The bound of `𝔊f`** ((i)): `𝔊f = v - H₁Qv - G₁DRD^*v`, `v = G₁f`, with `‖v‖ ≤ C₅X`, `‖H₁Qv‖ ≤ C₆‖ϖQv‖`,
`‖ϖQv‖ ≤ 2E_Q‖ϖv‖ ≤ 2E_QC₅X`, `‖G₁DRD^*v‖ ≤ C₇X`: `‖𝔊f‖ ≤ (C₅ + 2E_QC₆C₅ + C₇)X`. -/
theorem fluct_bound {nG nv nH nQv nD C5 C6 C7 EQ X : ℝ} (hC6 : 0 ≤ C6) (hG : nG ≤ nv + nH + nD) (hv : nv ≤ C5 * X)
    (hH : nH ≤ C6 * nQv) (hQv : nQv ≤ 2 * EQ * nv) (hD : nD ≤ C7 * X) (hEQ : 0 ≤ EQ) :
    nG ≤ (C5 + 2 * EQ * C6 * C5 + C7) * X := by
  have h1 : nH ≤ C6 * (2 * EQ * (C5 * X)) :=
    hH.trans (mul_le_mul_of_nonneg_left (hQv.trans (mul_le_mul_of_nonneg_left hv (by positivity))) hC6)
  nlinarith

end Gaussian

end FluctuationPropagator
end CoreLean

end
