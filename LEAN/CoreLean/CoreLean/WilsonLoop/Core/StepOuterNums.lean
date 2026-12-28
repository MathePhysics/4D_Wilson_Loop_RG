module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The numbers of the outer variable and of the mean of a step

Core, the proof of `thm:step-density`, "The rotations and the boundary fields": the radii of rotation and of the boundary fields of the new scale are `θ_{n+1} = c_θ g_n/ε_n` and
`𝔡_{n+1} = c_h g_n²/ε_n`. With `E = ε_n/g_n`, which is large for small couplings, the outer variable is at most `K₂E`, and at most `K₁E` near the inner bonds; the threshold of the
inner variable is `K_tE`. The boundary field, divided by the coupling, is at most `2c_h/E`. The conditions of `prop:inner-pairs` on the mean hold if `c_θ` and `c_h` are small against
the radius `η` of the imaginary part of the mean, and `E` is large: the part of the mean which the distant bonds contribute carries a factor `λ ≤ E⁻²`, and the number `R` of the
sources is at least `E²`.

* `exists_outer_nums`: the three conditions `hT₂`, `hmean`, and `him` of `StepRep.systemAt_inner`.
-/

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The conditions of a step on the outer variable and on the mean of the inner field.** The number `C_W` is the bound of the mean, with `4C_WK₁ ≤ K_t`. -/
theorem exists_outer_nums {CW K₁ K₂ Kt η : ℝ} (hCW : 0 < CW) (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) (hKt : 0 < Kt) (hη : 0 < η) (hW : 4 * (CW * K₁) ≤ Kt) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∃ E₀ : ℝ, 1 ≤ E₀ ∧ ∀ {cθ ch E lam R : ℝ}, 0 ≤ cθ → cθ ≤ c₀ → 0 ≤ ch → ch ≤ c₀ → E₀ ≤ E → 0 ≤ lam → lam ≤ 1 / E ^ 2 → E ^ 2 ≤ R →
      cθ / E ≤ 1 ∧
      (1 + cθ / E) * (K₂ * E + 5 * (2 * ch / E)) < 2 * K₂ * E + 1 ∧
      CW * ((1 + cθ / E) * (K₁ * E + 5 * (2 * ch / E)) + lam * ((1 + cθ / E) * (K₂ * E + 5 * (2 * ch / E)))) < 1 / 3 * (Kt * E) ∧
      CW * ((1 + cθ / E) * (K₁ * E + 5 * (2 * ch / E)) + lam * ((1 + cθ / E) * (K₂ * E + 5 * (2 * ch / E)))) / R +
        CW * ((6 * (cθ / E) * (K₂ * E) + 10 * (2 * ch / E)) + lam * (6 * (cθ / E) * (K₂ * E) + 10 * (2 * ch / E))) < η := by
  have hWK : 0 < CW * K₂ := mul_pos hCW hK₂
  -- the numbers
  obtain ⟨c₀, hc₀, hc₀1, hc₀η⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 12 * (CW * K₂) * c₀ ≤ η / 4 := by
    refine ⟨min 1 (η / (48 * (CW * K₂))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (η / (48 * (CW * K₂)))) (by positivity : 0 ≤ 12 * (CW * K₂))
    refine h1.trans (le_of_eq ?_)
    field_simp
    norm_num
  let B : ℝ := CW * K₁ + 20 * CW + 2 * (CW * K₂) + 20 * CW
  have hB : 0 ≤ B := by positivity
  refine ⟨c₀, hc₀, hc₀1, 16 + 24 * B / Kt + 8 * Kt / η + 320 * CW / η, ?_, ?_⟩
  · have h1 : 0 ≤ 24 * B / Kt := by positivity
    have h2 : 0 ≤ 8 * Kt / η := by positivity
    have h3 : 0 ≤ 320 * CW / η := by positivity
    linarith only [h1, h2, h3]
  intro cθ ch E lam R hθ0 hθ hh0 hh hE hl0 hl hR
  have p1 : 0 ≤ 24 * B / Kt := by positivity
  have p2 : 0 ≤ 8 * Kt / η := by positivity
  have p3 : 0 ≤ 320 * CW / η := by positivity
  have hE16 : 16 ≤ E := by linarith only [hE, p1, p2, p3]
  have hE0 : 0 < E := by linarith only [hE16]
  have hEB : 24 * B ≤ Kt * E := by
    have h1 : 24 * B / Kt ≤ E := by linarith only [hE, p2, p3]
    exact (div_le_iff₀' hKt).1 h1
  have hEη : 8 * Kt ≤ η * E := by
    have h1 : 8 * Kt / η ≤ E := by linarith only [hE, p1, p3]
    exact (div_le_iff₀' hη).1 h1
  have hEW : 320 * CW ≤ η * E := by
    have h1 : 320 * CW / η ≤ E := by linarith only [hE, p1, p2]
    exact (div_le_iff₀' hη).1 h1
  -- the small quantities `x = c_θ/E`, `y = 2c_h/E`
  obtain ⟨x, hx⟩ : ∃ x, x = cθ / E := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * ch / E := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ div_nonneg hθ0 hE0.le
  have hy0 : 0 ≤ y := hy ▸ div_nonneg (by linarith only [hh0]) hE0.le
  have hxE : x * E = cθ := by rw [hx]; exact div_mul_cancel₀ _ hE0.ne'
  have hyE : y * E = 2 * ch := by rw [hy]; exact div_mul_cancel₀ _ hE0.ne'
  have hx1 : x ≤ 1 / 16 := by
    rw [hx, div_le_iff₀ hE0]
    linarith only [hθ, hc₀1, hE16]
  have hy1 : y ≤ 1 / 8 := by
    rw [hy, div_le_iff₀ hE0]
    linarith only [hh, hc₀1, hE16]
  have hlE : lam * E ≤ 1 / 16 := by
    have h1 := mul_le_mul_of_nonneg_right hl hE0.le
    have h2 : 1 / E ^ 2 * E = 1 / E := by field_simp
    have h3 : 1 / E ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hE16
    linarith only [h1, h2, h3]
  have hl1 : lam ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hE16 hl0
    linarith only [h1, hlE]
  rw [← hx, ← hy]
  have hxy : x * y ≤ y := mul_le_of_le_one_left hy0 (hx1.trans (by norm_num))
  have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
  -- the outer variable
  have e1 : ∀ K : ℝ, (1 + x) * (K * E + 5 * y) = K * E + K * cθ + 5 * y + 5 * (x * y) := fun K => by rw [← hxE]; ring
  have hcθ1 : cθ ≤ 1 := hθ.trans hc₀1
  have b2 : (1 + x) * (K₂ * E + 5 * y) ≤ K₂ * E + K₂ * cθ + 5 / 4 := by
    rw [e1]
    linarith only [hxy, hy1]
  -- the mean
  obtain ⟨m, hm⟩ : ∃ m, m = CW * ((1 + x) * (K₁ * E + 5 * y) + lam * ((1 + x) * (K₂ * E + 5 * y))) := ⟨_, rfl⟩
  have hm1 : m ≤ CW * K₁ * E + B := by
    have h1 : (1 + x) * (K₁ * E + 5 * y) ≤ K₁ * E + K₁ + 5 / 4 := by
      rw [e1]
      have h := mul_le_mul_of_nonneg_left hcθ1 hK₁
      linarith only [h, hxy, hy1]
    have h2 : lam * ((1 + x) * (K₂ * E + 5 * y)) ≤ 2 * K₂ + 5 / 4 := by
      have h3 := mul_le_mul_of_nonneg_left b2 hl0
      have h4 : lam * (K₂ * E + K₂ * cθ + 5 / 4) = K₂ * (lam * E) + lam * (K₂ * cθ) + lam * (5 / 4) := by ring
      have h5 := mul_le_mul_of_nonneg_left hlE hK₂.le
      have h6 : lam * (K₂ * cθ) ≤ 1 * (K₂ * 1) := mul_le_mul hl1 (mul_le_mul_of_nonneg_left hcθ1 hK₂.le) (mul_nonneg hK₂.le hθ0) zero_le_one
      linarith only [h3, h4, h5, h6, hl1, hK₂]
    have h7 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCW.le
    rw [hm]
    refine h7.trans ?_
    have h8 : CW * (K₁ * E + K₁ + 5 / 4 + (2 * K₂ + 5 / 4)) = CW * K₁ * E + (CW * K₁ + 2 * (CW * K₂) + 5 / 2 * CW) := by ring
    rw [h8]
    change _ ≤ CW * K₁ * E + (CW * K₁ + 20 * CW + 2 * (CW * K₂) + 20 * CW)
    linarith only [hCW]
  have hm2 : m ≤ 7 / 24 * (Kt * E) := by
    have h1 := mul_le_mul_of_nonneg_right hW hE0.le
    linarith only [hm1, h1, hEB]
  have hKE : 0 < Kt * E := mul_pos hKt hE0
  refine ⟨hx1.trans (by norm_num), ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hcθ1 hK₂.le
    have h2 := mul_le_mul_of_nonneg_left hE16 hK₂.le
    have h3 := mul_le_mul_of_nonneg_right hx1 hy0
    rw [e1]
    linarith only [h1, h2, h3, hy1, hK₂]
  · rw [← hm]
    linarith only [hm2, hKE]
  · rw [← hm]
    have hR0 : 0 < R := (by positivity : 0 < E ^ 2).trans_le hR
    have h1 : m / R ≤ η / 16 := by
      rw [div_le_iff₀ hR0]
      have h2 := mul_le_mul_of_nonneg_right hEη hE0.le
      have h3 := mul_le_mul_of_nonneg_left hR hη.le
      have h4 : η * E * E = η * E ^ 2 := by ring
      linarith only [hm2, h2, h3, h4, hKE]
    have e2 : 6 * x * (K₂ * E) = 6 * K₂ * cθ := by rw [← hxE]; ring
    rw [e2]
    have h5 : 0 ≤ 6 * K₂ * cθ + 10 * y := by positivity
    have h6 : CW * (6 * K₂ * cθ + 10 * y + lam * (6 * K₂ * cθ + 10 * y)) ≤ CW * (2 * (6 * K₂ * cθ + 10 * y)) :=
      mul_le_mul_of_nonneg_left (by linarith only [mul_le_of_le_one_left h5 hl1]) hCW.le
    have h7 : CW * (2 * (6 * K₂ * cθ + 10 * y)) = 12 * (CW * K₂) * cθ + 20 * (CW * y) := by ring
    have h8 := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 12 * (CW * K₂))
    have h9 : 20 * (CW * y) ≤ η / 8 := by
      have h10 : CW * y * E = CW * (2 * ch) := by rw [← hyE]; ring
      have h11 : CW * (2 * ch) ≤ CW * 2 := mul_le_mul_of_nonneg_left (by linarith only [hh, hc₀1]) hCW.le
      refine le_of_mul_le_mul_right ?_ hE0
      linarith only [h10, h11, hEW]
    linarith only [h1, h6, h7, h8, h9, hc₀η, hη]

end CoreLean.WilsonLoop

end
