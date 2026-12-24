module

public import CoreLean.RetainedMinimalOrbitInduction

@[expose] public section

/-! Uniform numerical cutoffs in the minimal-orbit proof. -/
namespace CoreLean.RetainedVariational

noncomputable section

private theorem common_positive_cutoff (bounds : List (ℝ × ℝ))
    (h : ∀ p ∈ bounds, 0 < p.2) :
    ∃ e : ℝ, 0 < e ∧ ∀ r, 0 ≤ r → r ≤ e → ∀ p ∈ bounds, p.1 * r < p.2 := by
  induction bounds with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons p tail ih =>
    have hp := h p (List.mem_cons_self ..)
    obtain ⟨e, he, hTail⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    let k := max 1 p.1
    have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
    let a := p.2 / (2 * k)
    have ha : 0 < a := div_pos hp (by positivity)
    refine ⟨min a e, lt_min ha he, ?_⟩
    intro r hr hr' q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · have h₁ : q.1 * r ≤ k * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr
      have h₂ := (le_div_iff₀ (by positivity : 0 < 2 * k)).1 (hr'.trans (min_le_left a e))
      nlinarith only [hp, h₁, h₂]
    · exact hTail r hr (hr'.trans (min_le_right a e)) q hq

/-- The common a priori regularity cutoff leaves room for the comparison
in the very same real Landau and fixed-point charts. -/
structure MinimalOrbitReferenceBudget (L M R₁ : ℕ)
    (c₄ cBox Cpf c₅ a₅ cGauge cData cLC B₂ a₄ aV0 : ℝ) : Prop where
  critical : (L : ℝ)^2 * aV0 ≤ c₄
  gauge : (L : ℝ)^2 * aV0 ≤ cGauge
  data : (L : ℝ)^2 * aV0 ≤ cData
  improve : aV0 ≤ cLC
  box : (20 * (L : ℝ) + 3 * R₁) * M * (L : ℝ)^3 * aV0 ≤ cBox
  pair : 2 * ((M : ℝ) + 1) * Cpf * aV0 ≤ min c₅ a₅
  comparison : 2 * B₂ * Cpf * aV0 ≤ min a₅ (a₄ / 4)

theorem retained_minimal_orbit_reference_budget (L M R₁ : ℕ)
    {c₄ cBox Cpf c₅ a₅ cGauge cData cLC B₂ a₄ : ℝ}
    (hc₄ : 0 < c₄) (hcBox : 0 < cBox) (hc₅ : 0 < c₅) (ha₅ : 0 < a₅)
    (hcGauge : 0 < cGauge) (hcData : 0 < cData) (hcLC : 0 < cLC) (ha₄ : 0 < a₄) :
    ∃ aV0 : ℝ, 0 < aV0 ∧ MinimalOrbitReferenceBudget L M R₁
      c₄ cBox Cpf c₅ a₅ cGauge cData cLC B₂ a₄ aV0 := by
  let p : List (ℝ × ℝ) :=
    [((L : ℝ)^2, c₄), ((L : ℝ)^2, cGauge), ((L : ℝ)^2, cData), (1,cLC),
      ((20 * (L : ℝ) + 3 * R₁) * M * (L : ℝ)^3, cBox),
      (2 * ((M : ℝ) + 1) * Cpf, min c₅ a₅), (2 * B₂ * Cpf, min a₅ (a₄ / 4))]
  have hp : ∀ q ∈ p, 0 < q.2 := by
    simp only [p, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity
  obtain ⟨aV0, haV0, h⟩ := common_positive_cutoff p hp
  have hAt (q : ℝ × ℝ) (hq : q ∈ p) := (h aV0 haV0.le le_rfl q hq).le
  refine ⟨aV0, haV0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hAt ((L : ℝ)^2, c₄) (by simp [p])
  · exact hAt ((L : ℝ)^2, cGauge) (by simp [p])
  · exact hAt ((L : ℝ)^2, cData) (by simp [p])
  · simpa only [one_mul] using hAt (1, cLC) (by simp [p])
  · exact hAt ((20 * (L : ℝ) + 3 * R₁) * M * (L : ℝ)^3, cBox) (by simp [p])
  · exact hAt (2 * ((M : ℝ) + 1) * Cpf, min c₅ a₅) (by simp [p])
  · exact hAt (2 * B₂ * Cpf, min a₅ (a₄ / 4)) (by simp [p])

/-- The data cutoff accounts for the entire ascent and the final local
covering estimates, uniformly in the length of the sequence. -/
structure MinimalOrbitDataBudget (L N M R₂ : ℕ)
    (Cpf B₅ CJ cb c₄ C₃ a₄ B_H a₅ cData cEx cCover aV0 B₃ c₁ cB BLC aV1 : ℝ) : Prop where
  allowance : 2 * B₃ * aV1 ≤ aV0
  block : B₃ * aV1 ≤ cb
  support : 2 * (L : ℝ)^3 * (1 + CJ) * (1 + 10 * B₅) * Cpf * aV1 ≤ aV0
  support_current : 2 * (1 + 10 * B₅) * Cpf * aV1 ≤ cb
  support_plaquette : 1024 * (B₅ + Real.sqrt N * Cpf) * Cpf * aV1 ≤ 1
  support_move : 4 * (L : ℝ) * B₅ * Cpf * aV1 ≤ min (c₄ / 2) (2 * C₃)⁻¹
  descent : aV1 ≤ cEx
  cover : (2 * R₂ * M : ℝ) * aV1 * ((L : ℝ)^3 * BLC) ≤ cCover
  ascent : ∀ ε, 0 ≤ ε → ε ≤ aV1 →
    let α := (L : ℝ)^3 * (BLC * (cB * ε))
    let δ := c₁ * ε
    α ≤ aV0 ∧ δ ≤ Cpf * aV0 ∧ B_H * (480 * (L : ℝ) * δ) ≤ a₄ / 4 ∧
    MinimalOrbitAscentBudget L N α Cpf a₅ B₅ c₄ cb CJ cData δ (cB * ε) aV0

theorem retained_minimal_orbit_data_budget (L N M R₂ : ℕ)
    {Cpf B₅ CJ cb c₄ C₃ a₄ B_H a₅ cData cEx cCover aV0 B₃ c₁ cB BLC : ℝ}
    (hCpf : 0 < Cpf) (hcb : 0 < cb) (hc₄ : 0 < c₄) (hC₃ : 0 < C₃)
    (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) (hcData : 0 < cData) (hcEx : 0 < cEx)
    (hcCover : 0 < cCover) (haV0 : 0 < aV0) :
    ∃ aV1 : ℝ, 0 < aV1 ∧ MinimalOrbitDataBudget L N M R₂ Cpf B₅ CJ cb c₄ C₃
      a₄ B_H a₅ cData cEx cCover aV0 B₃ c₁ cB BLC aV1 := by
  let α₀ := (L : ℝ)^3 * BLC * cB
  let b₀ := 480 * (L : ℝ) * c₁
  let s₀ := Cpf * α₀ + b₀
  let move := (L : ℝ) * B₅
  let cur := 1 + 10 * B₅
  let plaq := 512 * (B₅ + Real.sqrt N * Cpf)
  let r := min (c₄ / 2) (2 * C₃)⁻¹
  let p : List (ℝ × ℝ) :=
    [(2 * B₃, aV0), (B₃, cb), (2 * (L : ℝ)^3 * (1 + CJ) * cur * Cpf, aV0),
      (2 * cur * Cpf, cb), (2 * plaq * Cpf, 1), (4 * move * Cpf, r),
      (1, cEx), ((2 * R₂ * M : ℝ) * ((L : ℝ)^3 * BLC), cCover),
      (α₀, aV0), (c₁, Cpf * aV0), (B_H * b₀, a₄ / 4),
      (6 * Real.sqrt N * cB, aV0), ((L : ℝ)^2 * α₀, cData), (c₁, cData), (b₀, a₅),
      (move * s₀, c₄), (cur * s₀, cb), (plaq * s₀, 1), ((1 + CJ) * cur * s₀, aV0)]
  have hr : 0 < r := lt_min (half_pos hc₄) (by positivity)
  have hp : ∀ q ∈ p, 0 < q.2 := by
    simp only [p, List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> positivity
  obtain ⟨aV1, haV1, h⟩ := common_positive_cutoff p hp
  have hAt (q : ℝ × ℝ) (hq : q ∈ p) := (h aV1 haV1.le le_rfl q hq).le
  refine ⟨aV1, haV1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact hAt (2 * B₃, aV0) (by simp [p])
  · exact hAt (B₃, cb) (by simp [p])
  · exact hAt (2 * (L : ℝ)^3 * (1 + CJ) * cur * Cpf, aV0) (by simp [p])
  · exact hAt (2 * cur * Cpf, cb) (by simp [p])
  · have he := hAt (2 * plaq * Cpf, 1) (by simp [p])
    convert he using 1
    unfold plaq
    ring
  · have he := hAt (4 * move * Cpf, r) (by simp [p])
    convert he using 1
    unfold move
    ring
  · simpa only [one_mul] using hAt (1, cEx) (by simp [p])
  · have he := hAt ((2 * R₂ * M : ℝ) * ((L : ℝ)^3 * BLC), cCover) (by simp [p])
    convert he using 1
    ring
  · intro ε hε hε' α δ
    have hα : α = α₀ * ε := by dsimp [α, α₀]; ring
    have hb : 480 * (L : ℝ) * δ = b₀ * ε := by dsimp [δ, b₀]; ring
    have hs : Cpf * α + 480 * (L : ℝ) * δ = s₀ * ε := by rw [hα, hb]; unfold s₀; ring
    have hAt' (q : ℝ × ℝ) (hq : q ∈ p) := h ε hε hε' q hq
    refine ⟨?_, (hAt' (c₁, Cpf * aV0) (by simp [p])).le, ?_,
      ⟨?_, ?_, (hAt' (c₁, cData) (by simp [p])).le, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hα]
      exact (hAt' (α₀, aV0) (by simp [p])).le
    · rw [hb, ← mul_assoc]
      exact (hAt' (B_H * b₀, a₄ / 4) (by simp [p])).le
    · change 6 * Real.sqrt N * (cB * ε) ≤ aV0
      rw [← mul_assoc]
      exact (hAt' (6 * Real.sqrt N * cB, aV0) (by simp [p])).le
    · rw [hα, ← mul_assoc]
      exact (hAt' ((L : ℝ)^2 * α₀, cData) (by simp [p])).le
    · rw [hb]
      exact (hAt' (b₀, a₅) (by simp [p])).le
    · rw [hs, ← mul_assoc]
      exact hAt' (move * s₀, c₄) (by simp [p])
    · rw [hs, ← mul_assoc]
      exact (hAt' (cur * s₀, cb) (by simp [p])).le
    · rw [hs, ← mul_assoc]
      exact (hAt' (plaq * s₀, 1) (by simp [p])).le
    · rw [hs, ← mul_assoc]
      exact (hAt' ((1 + CJ) * cur * s₀, aV0) (by simp [p])).le

end

end CoreLean.RetainedVariational
