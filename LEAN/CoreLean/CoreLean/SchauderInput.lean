/-
`prop:schauder` of BALABAN_CORE.tex, the inputs of the interior step which `SchauderStep.lean` takes as hypotheses:

* `schauder_input` (`eq:schauder-input`): from `‖v(x)‖ ≤ B₀a_{j''}e^{-δ₀d(y'', y')}‖λ‖_∞` at the points of a block `Δ(y'')`
  meeting `Q^+_y`, with `a_{j''} ≤ La`, `d(y, y'') ≤ D_L`, and the triangle inequality `d(y, y') ≤ d(y, y'') + d(y'', y')`:
  `‖v‖ ≤ Waθ Λ` with `W ≥ e^{δ₀D_L}B₀L`; and likewise `‖∇_𝐔v‖ ≤ WθΛ` from `eq:propagator-second`;
* `rho_bound` (hypothesis (b)): `‖Q'^*𝖺Q'v‖ ≤ q_Qa_i^{-2}‖v‖_∞ ≤ q_QL²a^{-1}T` for `‖v‖ ≤ Ta` on the block and `a_i ≥ a/L`;
* `pow_sub_one_le`, `transport_path_le` (the transport part of the modulus of `λ`): a shortest path of `n` bonds, each of
  which changes a value by at most `η/(4a)` times its norm (`eq:adjoint-lipschitz` with `a‖𝐚‖_∞ ≤ 1/32`), with
  `nη ≤ a`, changes it by at most `(nη/a)` times its norm (`(1 + δ)ⁿ - 1 ≤ e^{nδ} - 1 ≤ 2nδ` for `nδ ≤ ½`);
* `lambda_step`: the difference of the values of `λ` at the two ends is at most the transported difference plus the
  change by the transport, `H(|z|₁/a')^β + (|z|₁/a)‖λ‖_∞`, which `modulus_near` turns into `L(H + S)(|z|₁/a)^β`.
-/
module

public import CoreLean.SchauderStep

@[expose] public section

open Real
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace InteriorSchauder

/-- **`eq:schauder-input`**, the bound of `v`. -/
theorem schauder_input {B₀ ajpp a L δ₀ dyy' dyypp dpp DL nl Λ W : ℝ} (hB : 0 ≤ B₀) (ha : 0 ≤ ajpp) (hL : ajpp ≤ L * a)
    (ha0 : 0 ≤ a) (hδ : 0 ≤ δ₀) (htri : dyy' ≤ dyypp + dpp) (hD : dyypp ≤ DL) (hnl : 0 ≤ nl) (hΛ : nl ≤ Λ)
    (hW : exp (δ₀ * DL) * (B₀ * L) ≤ W) {v : ℝ} (hv : v ≤ B₀ * ajpp * exp (-(δ₀ * dpp)) * nl) :
    v ≤ W * a * exp (-(δ₀ * dyy')) * Λ := by
  have h1 : exp (-(δ₀ * dpp)) ≤ exp (δ₀ * DL) * exp (-(δ₀ * dyy')) := by
    rw [← exp_add]; refine exp_le_exp.2 ?_; nlinarith [mul_le_mul_of_nonneg_left htri hδ, mul_le_mul_of_nonneg_left hD hδ]
  have hΛ0 : 0 ≤ Λ := hnl.trans hΛ
  calc v ≤ B₀ * ajpp * exp (-(δ₀ * dpp)) * nl := hv
    _ ≤ B₀ * (L * a) * (exp (δ₀ * DL) * exp (-(δ₀ * dyy'))) * Λ := by
        have hBLa : 0 ≤ B₀ * (L * a) := mul_nonneg hB (ha.trans hL)
        gcongr
    _ = (exp (δ₀ * DL) * (B₀ * L)) * a * exp (-(δ₀ * dyy')) * Λ := by ring
    _ ≤ W * a * exp (-(δ₀ * dyy')) * Λ := by gcongr

/-- **The term `Q'^*𝖺Q'v` of the remainder** under the hypothesis (b). -/
theorem rho_bound {qQ ai a L T vs r : ℝ} (hq : 0 ≤ qQ) (hai : a / L ≤ ai) (ha : 0 < a) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (hvs : vs ≤ T * a) (hr : r ≤ qQ * ai⁻¹ ^ 2 * vs) (hvs0 : 0 ≤ vs) : r ≤ qQ * L ^ 2 * a⁻¹ * T := by
  have hL0 : 0 < L := by linarith
  have hai0 : 0 < ai := lt_of_lt_of_le (div_pos ha hL0) hai
  have h1 : ai⁻¹ ≤ L * a⁻¹ := by
    rw [inv_le_comm₀ hai0 (by positivity), mul_inv, inv_inv]
    calc L⁻¹ * a = a / L := by ring
      _ ≤ ai := hai
  have h2 : ai⁻¹ ^ 2 ≤ (L * a⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  calc r ≤ qQ * ai⁻¹ ^ 2 * vs := hr
    _ ≤ qQ * (L * a⁻¹) ^ 2 * (T * a) := by gcongr
    _ = qQ * L ^ 2 * a⁻¹ * T * (a * a⁻¹) := by ring
    _ = qQ * L ^ 2 * a⁻¹ * T := by rw [mul_inv_cancel₀ ha.ne', mul_one]

/-- `(1 + δ)ⁿ - 1 ≤ 2nδ` for `0 ≤ δ` and `nδ ≤ ½`. -/
lemma pow_sub_one_le {δ : ℝ} (n : ℕ) (hδ : 0 ≤ δ) (hnδ : n * δ ≤ 1 / 2) : (1 + δ) ^ n - 1 ≤ 2 * n * δ := by
  set s := (n : ℝ) * δ
  have hs0 : 0 ≤ s := by positivity
  have h1 : (1 + δ) ^ n ≤ exp s := by
    calc (1 + δ) ^ n ≤ exp δ ^ n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp δ]) n
      _ = exp s := by rw [← exp_nat_mul]
  -- `e^s - 1 ≤ se^s ≤ 2s`
  have h2 : exp s - 1 ≤ s * exp s := by
    have := add_one_le_exp (-s)
    have hes : exp (-s) * exp s = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    nlinarith [exp_pos s]
  have h3 : exp s ≤ 2 := by
    have e1 : exp s ≤ exp (1 / 2) := exp_le_exp.2 hnδ
    have e2 : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
    have e3 : exp 1 < 4 := lt_trans exp_one_lt_d9 (by norm_num)
    have e4 : exp (1 / 2) < 2 := by nlinarith [exp_pos (1 / 2)]
    linarith
  nlinarith

/-- **The change of a value by the transport along a shortest path** of `n` bonds with `nη ≤ a`. -/
theorem transport_path_le {N : ℕ} (η : ℝ) (A : Fin 4 → (Fin 4 → ℤ) → Matrix (Fin N) (Fin N) ℂ) (s : Fin 4 → ℤ)
    {a : ℝ} (ha : 0 < a) (hη : 0 ≤ η) (l : List (Fin 4)) (x : Fin 4 → ℤ)
    (hl : (l.length : ℝ) * η ≤ a)
    (hb : WalkIn s (fun p μ => ∀ Z, ‖Ad (bondT η A s μ p) Z - Z‖ ≤ η / (4 * a) * ‖Z‖) x l)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖Ad (pathT η A s x l) Z - Z‖ ≤ (l.length * η / a) * ‖Z‖ := by
  have hδ : 0 ≤ η / (4 * a) := by positivity
  have h1 := norm_Ad_pathT_sub_le η A s hδ l x hb Z
  have hnδ : (l.length : ℝ) * (η / (4 * a)) ≤ 1 / 2 := by
    rw [show (l.length : ℝ) * (η / (4 * a)) = (l.length * η) / a / 4 by field_simp]
    have : (l.length : ℝ) * η / a ≤ 1 := (div_le_one ha).2 hl
    linarith
  have h2 := pow_sub_one_le l.length hδ hnδ
  have h3 : 2 * (l.length : ℝ) * (η / (4 * a)) ≤ l.length * η / a := by
    rw [show 2 * (l.length : ℝ) * (η / (4 * a)) = (l.length * η / a) / 2 by field_simp; ring]
    have : 0 ≤ (l.length : ℝ) * η / a := by positivity
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg _))

/-- **The difference of the values of `λ` at the ends of a path**: the transported difference plus the change by the
transport. -/
theorem lambda_step {E : Type*} [NormedAddCommGroup E] (T : E → E) (u u' : E) {H S τ : ℝ}
    (hH : ‖T u' - u‖ ≤ H) (hT : ‖T u' - u'‖ ≤ τ * ‖u'‖) (hS : ‖u'‖ ≤ S) (hτ : 0 ≤ τ) :
    ‖u' - u‖ ≤ H + τ * S := by
  calc ‖u' - u‖ = ‖(T u' - u) - (T u' - u')‖ := by congr 1; abel
    _ ≤ ‖T u' - u‖ + ‖T u' - u'‖ := norm_sub_le _ _
    _ ≤ H + τ * S := add_le_add hH (hT.trans (mul_le_mul_of_nonneg_left hS hτ))

end InteriorSchauder
end CoreLean

end
