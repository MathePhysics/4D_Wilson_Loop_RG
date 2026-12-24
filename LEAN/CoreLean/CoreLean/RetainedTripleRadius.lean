module

public import CoreLean.RetainedTripleFixedPointStatement

@[expose] public section

/-! Uniform radius estimates for the supported triple. -/

namespace CoreLean.WalkLocal

noncomputable section

/-- The linearising radius with a physical lift budget at least one
loses at most two powers of that budget. -/
theorem retainedLinearisingRadius_lower (L : ℕ) (hL : 0 < L)
    {c κ κ' B : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hκ' : 0 < κ') (hB : 1 ≤ B) :
    min (c / (4*L)) (min (1/(4*κ)) (1/(8*κ'))) / B^2 ≤ retainedLinearisingRadius L c κ κ' B := by
  let m := min (c / (4*L)) (min (1/(4*κ)) (1/(8*κ')))
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hB' : 1 + B ≤ 2*B := by linarith only [hB]
  have hB₂ : (1+B)^2 ≤ 4*B^2 :=
    (pow_le_pow_left₀ (by positivity) hB' 2).trans_eq (by ring)
  have hm₁ : m ≤ c/(4*L) := min_le_left _ _
  have hm₂ : m ≤ 1/(4*κ) := (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : m ≤ 1/(8*κ') := (min_le_right _ _).trans (min_le_right _ _)
  have hSq : B ≤ B^2 := by rw [pow_two]; exact le_mul_of_one_le_right hB₀.le hB
  have h₁ : m/B^2 ≤ c/(2*L*(1+B)) := by
    calc
      _ ≤ (c/(4*L))/B^2 := div_le_div_of_nonneg_right hm₁ (sq_nonneg _)
      _ = c/(4*L*B^2) := div_div _ _ _
      _ ≤ _ := by
        refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
        have h := mul_le_mul_of_nonneg_left hB' (show (0 : ℝ) ≤ 2*L by positivity)
        have h' := mul_le_mul_of_nonneg_left hSq (show (0 : ℝ) ≤ 4*L by positivity)
        exact h.trans ((show 2*(L : ℝ)*(2*B) = 4*L*B by ring).trans_le h')
  have h₂ : m/B^2 ≤ 1/(κ*(1+B)^2) := by
    calc
      _ ≤ (1/(4*κ))/B^2 := div_le_div_of_nonneg_right hm₂ (sq_nonneg _)
      _ = 1/(κ*(4*B^2)) := by rw [div_div]; ring_nf
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hB₂ hκ.le)
  have h₃ : m/B^2 ≤ 1/(2*κ'*(1+B)^2) := by
    calc
      _ ≤ (1/(8*κ'))/B^2 := div_le_div_of_nonneg_right hm₃ (sq_nonneg _)
      _ = 1/(2*κ'*(4*B^2)) := by rw [div_div]; ring_nf
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (by positivity)
        (mul_le_mul_of_nonneg_left hB₂ (by positivity))
  exact le_min h₁ (le_min h₂ h₃)

/-- Transfer the ambient projection loss to the stated radius while
leaving an analytic neighbourhood of the smaller closed ball. -/
theorem retainedTriple_public_radius_lt (L : ℕ) (hL : 0 < L)
    {r κ κ' B C : ℝ} (hr : 0 < r) (hκ : 0 < κ) (hκ' : 0 < κ') (hB : 1 ≤ B) (hC : 1 ≤ C) :
    retainedLinearisingRadius L (r/(2*C)) (2*C^2*κ) (2*C^2*κ') B ≤
      retainedLinearisingRadius L r κ κ' (B*C) / 2 := by
  have hH : 1 + B*C ≤ C*(1+B) := by
    rw [mul_add,mul_one,mul_comm C B]
    exact add_le_add hC le_rfl
  have hH₂ : (1+B*C)^2 ≤ C^2*(1+B)^2 :=
    (pow_le_pow_left₀ (by positivity) hH 2).trans_eq (by ring)
  have hL₀ : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  unfold retainedLinearisingRadius
  rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2),← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
  refine min_le_min ?_ (min_le_min ?_ ?_)
  · rw [div_div,div_div]
    refine div_le_div_of_nonneg_left hr.le (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ 4*L by positivity)
    exact (show 2 * (L : ℝ) * (1+B*C) * 2 = 4*L*(1+B*C) by ring).trans_le
      (h.trans_eq (by ring))
  · rw [div_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left hH₂ (show 0 ≤ 2*κ by positivity)
    exact (show κ*(1+B*C)^2*2 = (2*κ)*(1+B*C)^2 by ring).trans_le (h.trans_eq (by ring))
  · rw [div_div]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have h := mul_le_mul_of_nonneg_left hH₂ (show 0 ≤ 4*κ' by positivity)
    exact (show 2*κ'*(1+B*C)^2*2 = (4*κ')*(1+B*C)^2 by ring).trans_le (h.trans_eq (by ring))

/-- A fixed cube loss in the radius and a seventh-power bound on the
coefficient absorb all smaller positive powers of the lift budget. -/
theorem retainedTriple_scale_budget {ρ M B : ℝ} (hρ : 0 < ρ) (hM : 1 ≤ M) (hB : 1 ≤ B) :
    let cTr := min ρ (1/(16*M))
    let CTr := 16*M
    let a := cTr / B^3
    let C := CTr * B^7
    0 < a ∧ 1 ≤ C ∧ a ≤ ρ/B^2 ∧
      (∀ k : ℕ, k ≤ 3 → 16*M*B^k*a ≤ 1) ∧
      (∀ k : ℕ, k ≤ 7 → M*B^k ≤ C) ∧
      (∀ γ, 0 ≤ γ → γ ≤ 1/C → ∀ k : ℕ, k ≤ 7 → M*B^k*γ ≤ 1/16) := by
  intro cTr CTr a C
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hc : 0 < cTr := lt_min hρ (by positivity)
  have ha : 0 < a := div_pos hc (pow_pos hB' 3)
  have hC' : 16 ≤ C := by
    dsimp only [C,CTr]
    have hPower : 1 ≤ B^7 := one_le_pow₀ hB
    exact (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 16)
      (one_le_mul_of_one_le_of_one_le hM hPower)).trans_eq (by ring)
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 16).trans hC'
  have hCaps : ∀ k : ℕ, k ≤ 7 → M*B^k ≤ M*B^7 :=
    fun k hk => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hk) hM'.le
  refine ⟨ha,hC,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_right (min_le_left ρ (1/(16*M))) (pow_nonneg hB'.le 3)).trans
      (div_le_div_of_nonneg_left hρ.le (pow_pos hB' 2) (pow_le_pow_right₀ hB (by norm_num)))
  · intro k hk
    have he : B^3*a = cTr := by dsimp only [a]; field_simp [hB'.ne']
    calc
      _ ≤ 16*M*B^3*a := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hk) (by positivity)) ha.le
      _ = (16*M)*cTr := by rw [mul_assoc,he]
      _ ≤ (16*M)*(1/(16*M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 := mul_div_cancel₀ _ (by positivity)
  · intro k hk
    exact (hCaps k hk).trans (by dsimp only [C,CTr]; nlinarith only [show 0 ≤ M * B^7 by positivity])
  · intro γ hγ hγ' k hk
    have h₀ := (mul_le_mul_of_nonneg_right (hCaps k hk) hγ).trans
      (mul_le_mul_of_nonneg_left hγ' (by positivity))
    calc
      _ ≤ M*B^7*(1/C) := h₀
      _ = 1/16 := by dsimp only [C,CTr]; field_simp [hB'.ne',hM'.ne']

end

end CoreLean.WalkLocal
