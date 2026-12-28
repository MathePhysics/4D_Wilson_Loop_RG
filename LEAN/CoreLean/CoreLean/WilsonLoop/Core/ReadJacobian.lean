module

public import CoreLean.WilsonLoop.Core.ReadPart
public import CoreLean.WilsonLoop.Core.ChangeTermsComplex

@[expose] public section

/-!
# The terms of the Jacobian as a part of a boundary term

Core, the proof of `thm:step-density` ("The rotations and the boundary fields"): the terms `𝗃_b` of `𝖩(X)` are taken at the outer variable `A'(b)` and at
`Ad_{g(b_-)}^{-1} h(b)` in the place of the boundary field.

* `jacobianVal`: the sum of the `𝗃_b` over a finite set of bonds; `jacobianDat`: the arguments at which its terms are holomorphic and small.
* `exists_isReadPart_jacobian`: it is a part, with the bound `eq:change-jacobian`.
-/

open Finset Module

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe v

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)} {P : Type*} {ι : Type*} {β : Type v}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (hG : G.LieInput)

open Classical in
/-- The element of `𝔤` of a matrix, and `0` for a matrix which does not lie in `𝔤`. -/
def lieOf (A : Mat) : LieSpace hG := if h : A ∈ G.lie then LieSpace.mk A h else 0

theorem val_lieOf {A : Mat} (h : A ∈ G.lie) : val (lieOf hG A) = A := by
  rw [lieOf, dite_eq_left h]
  rfl

theorem lieOf_val (X : LieSpace hG) : lieOf hG (val X) = X := val_injective (val_lieOf hG (LieSpace.val_mem X))

variable (s : Finset ι) (c : ι → Fin 4 × Site n) (b : ι → β) (g ϑ η : ℝ) (Tb : Set β) (i : Fin j)

/-- The boundary field `Ad_{r(b_-)}^{-1} h(b)`. -/
def unrotated (t : BdArgs N n j Y) (e : Fin 4 × Site n) : Mat := Ad (t.2.1 e.2)⁻¹ (t.2.2 i e.1 e.2)

/-- **The terms `𝗃_b(A'(b), Ad_{r(b_-)}^{-1} h(b))`** of the Jacobian at the bonds of a finite set. -/
def jacobianVal (F : ScaleForms N n) (_ : P) (t : BdArgs N n j Y) : ℂ :=
  ∑ k ∈ s, complexJacobianTerm g ϑ Tb (b k) (lieOf hG (F (i + 1) (c k).1 (c k).2)) (unrotated i t (c k))

variable (G) in
/-- The arguments at which the terms are formed. -/
def jacobianDat (F : ScaleForms N n) (_ : P) : Set (BdArgs N n j Y) :=
  {t | ∀ k ∈ s, F (i + 1) (c k).1 (c k).2 ∈ G.lie ∧ g * ‖F (i + 1) (c k).1 (c k).2‖ < 1 / 64 ∧ unrotated i t (c k) ∈ G.lieC ∧ ‖unrotated i t (c k)‖ < η}

variable {hG s c g ϑ η i}

theorem unrotated_gauge (u : Site n → GLN) (t : BdArgs N n j Y) (e : Fin 4 × Site n) : unrotated i (t.gauge u) e = unrotated i t e := by
  show Ad (u e.2 * t.2.1 e.2)⁻¹ (Ad (u e.2) (t.2.2 i e.1 e.2)) = _
  rw [← Ad_mul, mul_inv_rev, inv_mul_cancel_right]
  rfl

theorem unrotated_congr {Rb : Fin j → Set (Fin 4 × Site n)} {t t' : BdArgs N n j Y} (h : BdArgs.Agree W Rb t t') {e : Fin 4 × Site n} (hY : e.2 ∈ Y)
    (hR : e ∈ Rb i) : unrotated i t e = unrotated i t' e := by
  unfold unrotated
  rw [h.r _ hY, h.h i e.1 e.2 hR]

theorem differentiableOn_unrotated {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {O : Set V} {φ : V → BdArgs N n j Y}
    (hφ : DifferentiableOn ℂ (BdArgs.embed ∘ φ) O) (e : Fin 4 × Site n) : DifferentiableOn ℂ (fun v => unrotated i (φ v) e) O := by
  intro v hv
  have h0 : DifferentiableWithinAt ℂ (fun v => (φ v).embed.2) O v := (hφ v hv).snd
  have h1 : DifferentiableWithinAt ℂ (fun v => ((φ v).2.1 e.2 : Mat)) O v := differentiableWithinAt_pi.1 h0.fst e.2
  have h2 : DifferentiableWithinAt ℂ (fun v => (φ v).2.2 i e.1 e.2) O v :=
    differentiableWithinAt_pi.1 (differentiableWithinAt_pi.1 (differentiableWithinAt_pi.1 h0.snd i) e.1) e.2
  have h3 : DifferentiableWithinAt ℂ (fun v => (((φ v).2.1 e.2)⁻¹ : GLN).val) O v := by
    have h4 : DifferentiableAt ℂ (Ring.inverse : Mat → Mat) ((φ v).2.1 e.2 : Mat) := differentiableAt_inverse ((φ v).2.1 e.2).isUnit
    refine (h4.comp_differentiableWithinAt v h1).congr (fun w _ => (Ring.inverse_unit _).symm) (Ring.inverse_unit _).symm
  have h5 : ∀ w, unrotated i (φ w) e = (((φ w).2.1 e.2)⁻¹ : GLN).val * (φ w).2.2 i e.1 e.2 * ((φ w).2.1 e.2 : Mat) := fun w => by
    unfold unrotated Ad
    rw [inv_inv]
  exact ((h3.mul h2).mul h1).congr (fun w _ => h5 w) (h5 v)

/-- **The terms of the Jacobian are a part of a boundary term** (Core, `lem:change-terms`(i) and the proof of `thm:step-density`). -/
theorem exists_isReadPart_jacobian : ∃ C : ℝ, 0 < C ∧ ∀ {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {hG : G.LieInput} {Y W : Finset (Site n)} {P : Type*}
    {ι : Type*} {β : Type v} {s : Finset ι} {c : ι → Fin 4 × Site n} {b : ι → β} {g ϑ η : ℝ} {Tb : Set β} {i : Fin j} {Rb : Fin j → Set (Fin 4 × Site n)}
    {A : Finset (Site n)}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 → C * η ≤ ϑ → (∀ k ∈ s, (c k).2 ∈ Y ∧ c k ∈ Rb i) →
      IsReadPart (Y := Y) (P := P) G W Rb A (jacobianDat G s c g η i) (jacobianVal hG s c b g ϑ Tb i) (#s * (C * finrank ℝ (LieSpace hG) * η / ϑ)) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_norm_complexJacobianTerm_le.{v}
  refine ⟨C₀ + 64, by positivity, fun {N n j _ G hG Y W P ι β s c b g ϑ η Tb i Rb A} hg hϑ hϑ' hη hs => ?_⟩
  -- the hypotheses of the terms
  have hsm : ∀ {x : ℝ}, 0 ≤ x → x < η → C₀ * x ≤ ϑ ∧ x < 1 / 32 := fun {x} h0 hx => by
    have h1 : C₀ * x ≤ C₀ * η := mul_le_mul_of_nonneg_left hx.le hC₀.le
    have h2 := mul_pos hC₀ (h0.trans_lt hx)
    exact ⟨by linarith only [h1, hη, h0, hx], by linarith only [h2, hη, hϑ', hx]⟩
  have hX : ∀ {F : ScaleForms N n} {e : Fin 4 × Site n}, F (i + 1) e.1 e.2 ∈ G.lie → g * ‖F (i + 1) e.1 e.2‖ < 1 / 64 →
      g * ‖val (lieOf hG (F (i + 1) e.1 e.2))‖ < 1 / 64 := fun h1 h2 => by rwa [val_lieOf hG h1]
  refine ⟨fun F p φ _ hφ hm => ?_, fun F p _ t ht _ u _ t' _ ha => ?_, fun F p q r f h hf ht ht' h1 _ => ?_, fun F p t ht => ?_⟩
  · refine DifferentiableOn.fun_sum fun k hk v₀ hv₀ => ?_
    refine differentiableOn_complexJacobianTerm (differentiableOn_unrotated hφ (c k)) hg (hX ((hm hv₀).1 k hk).1 ((hm hv₀).1 k hk).2.1)
      (fun v hv => (hsm (norm_nonneg _) ((hm hv).1 k hk).2.2.2).2) (fun v hv => ((hm hv).1 k hk).2.2.1)
      (fun v hv => (H hg hϑ hϑ' (hsm (norm_nonneg _) ((hm hv).1 k hk).2.2.2).1 ((hm hv).1 k hk).2.2.1 (hX ((hm hv).1 k hk).1 ((hm hv).1 k hk).2.1)).1) v₀ hv₀
  · refine sum_congr rfl fun k hk => ?_
    rw [← unrotated_congr ha (hs k hk).1 (hs k hk).2, unrotated_gauge]
  · refine sum_congr rfl fun k hk => ?_
    obtain ⟨h2, h3, h4, h5⟩ := ht k hk
    have hf' : f (c k).2 ∈ G.carrier := hf _
    have e1 : unrotated i ((q, r * f, h) : BdArgs N n j Y) (c k) = Ad (f (c k).2)⁻¹ (unrotated i ((q, r, h) : BdArgs N n j Y) (c k)) := by
      show Ad (r (c k).2 * f (c k).2)⁻¹ _ = _
      rw [mul_inv_rev, Ad_mul]
      rfl
    have e2 : adIsometry hG (G.carrier.inv_mem hf') (lieOf hG (F (i + 1) (c k).1 (c k).2)) = lieOf hG (F (i + 1) (c k).1 (c k).2) := by
      refine val_injective ?_
      show Ad (f (c k).2)⁻¹ (val (lieOf hG (F (i + 1) (c k).1 (c k).2))) = _
      rw [val_lieOf hG h2]
      have h6 := h1 (i + 1) (Nat.succ_le_succ (Nat.zero_le _)) i.2 (c k).1 (c k).2 (hs k hk).1
      conv_lhs => rw [← h6]
      rw [← Ad_mul, inv_mul_cancel, Ad_one]
    rw [e1]
    conv_lhs => rw [← e2]
    exact complexJacobianTerm_Ad (G.carrier.inv_mem hf') hg (hX h2 h3) (hsm (norm_nonneg _) h5).2 h4
  · refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ fun k hk => ?_).trans (nsmul_eq_mul _ _).le)
    obtain ⟨h2, h3, h4, h5⟩ := ht k hk
    refine (H hg hϑ hϑ' (hsm (norm_nonneg _) h5).1 h4 (hX h2 h3)).2.1.trans (div_le_div_of_nonneg_right ?_ hϑ.le)
    have h6 : (0 : ℝ) ≤ finrank ℝ (LieSpace hG) := Nat.cast_nonneg _
    have h7 : (C₀ : ℝ) * finrank ℝ (LieSpace hG) ≤ (C₀ + 64) * finrank ℝ (LieSpace hG) := mul_le_mul_of_nonneg_right (by linarith only) h6
    exact mul_le_mul h7 h5.le (norm_nonneg _) (by positivity)

end CoreLean.WilsonLoop

end
