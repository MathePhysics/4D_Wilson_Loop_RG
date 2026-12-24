module

public import CoreLean.RemainderTaylor
public import CoreLean.RemSumLocal

@[expose] public section

/-! # `𝐕_g(Y)` as a quadratic form

`lem:remainder-local`(iii): "`𝐕_g(Y; A) = ½⟨A, 𝒬(Y; A)A⟩` with a symmetric operator `𝒬(Y; A)` which vanishes at
`A = 0` … The operator `𝒬(Y; A)` is the sum of the operators `−g^{-2}𝒬_f` of the terms, symmetric and zero at
`A = 0`." For terms `t_k`, `G_y` of `𝐕_g(Y)` holomorphic on the ball of the radius `R` and bounded there by `F_k`,
`F'_y`, `VgForm` is this sum (`Vg_quadratic`, from `remainder_sum` on the two sums): `𝐕_g(Y; A)` is
`½Σ_{b,b'}𝒬(b, b')(A(b), A(b'))` on the ball, `𝒬` is symmetric and `0` at `A = 0`, and for `‖A‖ ≤ R/2`,
`‖𝒬(A)(b, b')‖ ≤ Σ_k|g|^{-2}·243F_k‖A‖/R³ + Σ_y|g|^{-2}·243F'_y‖A‖/R³`.
* `VgForm`, `VgBound`, `Vg_quadratic`. -/

open Metric Filter Topology

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {α κ π : Type*} [DecidableEq α]

/-- **The operator `𝒬(Y; A)` of `𝐕_g(Y)`**: `Σ_k −g^{-2}𝒬_{t_k} + Σ_y −g^{-2}𝒬_{G_y}`. -/
def VgForm (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → E) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → E) → ℂ) (Y : Finset α) (A : ι → E) (b b' : ι) : E →L[ℂ] E →L[ℂ] ℂ :=
  (∑ k ∈ K.filter (fun k => Yc k ⊆ Y), (-(g ^ 2)⁻¹) • Qf (t k (Y \ Yc k)) A b b') +
    ∑ y ∈ Py.filter (fun y => Yy y = Y), (-(g ^ 2)⁻¹) • Qf (Gy y) A b b'

/-- **The bound of `𝒬(Y; A)`**: `Σ_k|g|^{-2}·243F_k a/R³ + Σ_y|g|^{-2}·243F'_y a/R³`, `a = ‖A‖`. -/
def VgBound (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (Ft : κ → ℝ) (Py : Finset π) (Yy : π → Finset α)
    (FG : π → ℝ) (Y : Finset α) (a R : ℝ) : ℝ :=
  (∑ k ∈ K.filter (fun k => Yc k ⊆ Y), ‖(g ^ 2)⁻¹‖ * (243 * Ft k * a / R ^ 3)) +
    ∑ y ∈ Py.filter (fun y => Yy y = Y), ‖(g ^ 2)⁻¹‖ * (243 * FG y * a / R ^ 3)

/-- **`𝐕_g(Y)` as a quadratic form**, with the bound of its operator. -/
theorem Vg_quadratic (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : κ → Finset α → (ι → E) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : π → (ι → E) → ℂ) (Y : Finset α) {R : ℝ} (hR : 0 < R) (Ft : κ → ℝ) (FG : π → ℝ)
    (ht : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), AnalyticOnNhd ℂ (t k (Y \ Yc k)) (ball 0 R) ∧
      ∀ A ∈ ball (0 : ι → E) R, ‖t k (Y \ Yc k) A‖ ≤ Ft k)
    (hG : ∀ y ∈ Py.filter (fun y => Yy y = Y), AnalyticOnNhd ℂ (Gy y) (ball 0 R) ∧
      ∀ A ∈ ball (0 : ι → E) R, ‖Gy y A‖ ≤ FG y) :
    (∀ A ∈ ball (0 : ι → E) R, Vg g K Yc t Py Yy Gy Y A =
      1 / 2 * ∑ b, ∑ b', VgForm g K Yc t Py Yy Gy Y A b b' (A b) (A b')) ∧
    (∀ A ∈ ball (0 : ι → E) R, ∀ b b' X Z,
      VgForm g K Yc t Py Yy Gy Y A b b' X Z = VgForm g K Yc t Py Yy Gy Y A b' b Z X) ∧
    (∀ b b', VgForm g K Yc t Py Yy Gy Y 0 b b' = 0) ∧
    (∀ A : ι → E, ‖A‖ ≤ R / 2 → ∀ b b', ‖VgForm g K Yc t Py Yy Gy Y A b b'‖ ≤
      VgBound g K Yc Ft Py Yy FG Y ‖A‖ R) := by
  obtain ⟨h1, h2, h3, h4⟩ := remainder_sum (K.filter (fun k => Yc k ⊆ Y)) (fun k => t k (Y \ Yc k))
    (fun _ => -(g ^ 2)⁻¹) Ft hR (fun k hk => (ht k hk).1) (fun k hk => (ht k hk).2)
  obtain ⟨g1, g2, g3, g4⟩ := remainder_sum (Py.filter (fun y => Yy y = Y)) Gy
    (fun _ => -(g ^ 2)⁻¹) FG hR (fun y hy => (hG y hy).1) (fun y hy => (hG y hy).2)
  refine ⟨fun A hA => ?_, fun A hA b b' X Z => ?_, fun b b' => ?_, fun A hA b b' => ?_⟩
  · have e1 : ∑ k ∈ K.filter (fun k => Yc k ⊆ Y), -(g ^ 2)⁻¹ * (t k (Y \ Yc k) A - T2 (t k (Y \ Yc k)) A) =
        1 / 2 * ∑ b, ∑ b', (∑ k ∈ K.filter (fun k => Yc k ⊆ Y), (-(g ^ 2)⁻¹) • Qf (t k (Y \ Yc k)) A b b')
          (A b) (A b') := h1 A hA
    have e2 : ∑ y ∈ Py.filter (fun y => Yy y = Y), -(g ^ 2)⁻¹ * (Gy y A - T2 (Gy y) A) =
        1 / 2 * ∑ b, ∑ b', (∑ y ∈ Py.filter (fun y => Yy y = Y), (-(g ^ 2)⁻¹) • Qf (Gy y) A b b')
          (A b) (A b') := g1 A hA
    unfold Vg VgForm
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, e1, e2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp only [ContinuousLinearMap.add_apply]
  · unfold VgForm
    simp only [ContinuousLinearMap.add_apply]
    rw [h2 A hA b b' X Z, g2 A hA b b' X Z]
  · unfold VgForm
    rw [h3 b b', g3 b b', add_zero]
  · unfold VgForm VgBound
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (h4 A hA b b').trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
      rw [norm_neg]
    · refine (g4 A hA b b').trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
      rw [norm_neg]

end RemainderLocal
end CoreLean
