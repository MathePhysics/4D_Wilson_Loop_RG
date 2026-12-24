/-
`eq:vertex-weights` for `k_μ` and `k₀` of `eq:vertex-weak` (BALABAN_CORE.tex, `lem:vertex`): the term counts.

* `kV_bound`: `‖k_μ(x)‖ ≤ 400(P(‖a‖Λ_A + Λ₀) + (K̄ + Ψ)(Λ_A + Λ₁))` (the count gives `138`);
* `k0V_bound`: `‖k₀(x)‖ ≤ 400(P(Λ_A + Λ₁) + (K̄ + Ψ)(Λ_{dA} + Λ_R + ΦΛ₀))` (the count gives `48`).
-/
module

public import CoreLean.VertexWeakBound

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] {a : ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {U : Config N n} {A : Form1 N n} {l₂ : Form0 N n} {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
  {x : Site n} {P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ}

/-- `‖brk X Y‖ ≤ 2βγ` from `‖X‖ ≤ β`, `‖Y‖ ≤ γ`. -/
lemma brk_le_of {X Y : Mat} {β γ : ℝ} (hX : ‖X‖ ≤ β) (hY : ‖Y‖ ≤ γ) : ‖brk X Y‖ ≤ 2 * β * γ := by
  have := CoreLean.norm_brk_le' X Y
  have h0 : 0 ≤ ‖X‖ := norm_nonneg _
  have h1 : 0 ≤ ‖Y‖ := norm_nonneg _
  have : ‖X‖ * ‖Y‖ ≤ β * γ := mul_le_mul hX hY h1 (h0.trans hX)
  linarith

/-- **The bound of the part of `ψ` in `k_μ`.** -/
lemma kpsi_bound (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kpsi a U A l₂ ψ μ x‖ ≤ (62 * ΛA + 24 * Λ₁) * Ψ := by
  obtain ⟨-, -, hΨ0, hA0, -, hl10, -, -, -⟩ := h.nonneg
  have hT := h.hT
  have xe : x + unit n μ - unit n μ = x := add_sub_cancel_right _ _
  have hψ1 := h.hψ _ (near1_add x μ)
  have hψ0 := h.hψ _ (near1_self x)
  have t1 : ‖-Ad (U μ x) (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ)))‖ ≤ 4 * (2 * ΛA + Λ₁) * Ψ := by
    rw [norm_neg]
    have := brk_le_of (h.norm_X μ (near1_add x μ)) hψ1
    linarith [(hT μ x (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ)))).1]
  have t2 : ‖-Ad (U μ x) (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))‖ ≤
      12 * (2 * ΛA + Λ₁) * Ψ := by
    rw [norm_neg]
    have hd := norm_aDbw h μ (Xv a U A l₂ μ) (x + unit n μ)
    rw [xe] at hd
    have hd' : ‖a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)‖ ≤ 3 * (2 * ΛA + Λ₁) := by
      linarith [h.norm_X μ (near1_self x), h.norm_X μ (near1_add x μ)]
    have := brk_le_of hd' hψ1
    linarith [(hT μ x (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))).1]
  have t3 : ‖Ad (U μ x) (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) - brk (I • A μ x) (ψ x)‖ ≤ 6 * ΛA * Ψ := by
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖I • A μ (x + unit n μ)‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_add x μ)
    have a2 : ‖I • A μ x‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_self x)
    have b1 := brk_le_of a1 hψ1
    have b2 := brk_le_of a2 hψ0
    linarith [(hT μ x (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ)))).1]
  have t4 : ‖brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)‖ ≤ 2 * (3 * ΛA + Λ₁) * Ψ :=
    brk_le_of (h.norm_DbwY μ (near1_self x) (near1_sub x μ)) hψ0
  have t5 : ‖Ad (U μ x) (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) -
      brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)‖ ≤ 6 * (3 * ΛA + Λ₁) * Ψ := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of (h.norm_DbwY μ (near1_add x μ) (by rw [xe]; exact near1_self x)) hψ1
    linarith [(hT μ x (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))).1]
  unfold kpsi
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_
  nlinarith

/-- **The bound of the part of `K` with the first index in `k_μ`.** -/
lemma kK1_bound (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kK1 a U A l₂ K μ x‖ ≤ (48 * ΛA + 24 * Λ₁) * Kb := by
  obtain ⟨-, hK0, -, hA0, -, hl10, -, -, -⟩ := h.nonneg
  unfold kK1
  refine (norm_sum_ite_le μ (T := 8 * (2 * ΛA + Λ₁) * Kb) fun ν _ => ?_).trans (by nlinarith)
  have hd := norm_aDfw h μ (Xv a U A l₂ ν) x
  have hd' : ‖a • Dfw a U μ (Xv a U A l₂ ν) x‖ ≤ 3 * (2 * ΛA + Λ₁) := by
    linarith [h.norm_X ν (near1_self x), h.norm_X ν (near1_add x μ)]
  have k1 := h.hK μ ν x (near1_self x)
  have b1 := brk_le_of (h.norm_X ν (near1_self x)) k1
  have b2 := brk_le_of hd' k1
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- **The bound of the part of `K` with the second index in `k_μ`.** -/
lemma kK2_bound (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kK2 a U A l₂ K μ x‖ ≤ (90 * ΛA + 24 * Λ₁) * Kb := by
  obtain ⟨-, hK0, -, hA0, -, hl10, -, -, -⟩ := h.nonneg
  have hT := h.hT
  unfold kK2
  refine (norm_sum_ite_le' μ (T := (30 * ΛA + 8 * Λ₁) * Kb) fun ν _ => ?_).trans (by nlinarith)
  have xe' : x - unit n ν + unit n ν = x := sub_add_cancel _ _
  have hY1 := h.norm_DfwY ν μ (near1_self x) (near1_add x ν)
  have hY2 := h.norm_DfwY ν μ (near1_sub x ν) (by rw [xe']; exact near1_self x)
  have k1 := h.hK ν μ x (near1_self x)
  have k2 := h.hK ν μ _ (near1_sub x ν)
  have a1 : ‖I • A μ x‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ x (near1_self x)
  have a2 : ‖I • A μ (x - unit n ν)‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_sub x ν)
  have s1 := brk_le_of hY1 k1
  have s2 : ‖Ad (U ν (x - unit n ν))⁻¹ (brk (I • A μ (x - unit n ν)) (K ν μ (x - unit n ν))) -
      brk (I • A μ x) (K ν μ x)‖ ≤ 6 * ΛA * Kb := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of a2 k2
    have b2 := brk_le_of a1 k1
    linarith [(hT ν (x - unit n ν) (brk (I • A μ (x - unit n ν)) (K ν μ (x - unit n ν)))).2]
  have s3 : ‖Ad (U ν (x - unit n ν))⁻¹ (brk (Dfw a U ν (Yv a A l₂ μ) (x - unit n ν)) (K ν μ (x - unit n ν))) -
      brk (Dfw a U ν (Yv a A l₂ μ) x) (K ν μ x)‖ ≤ 6 * (3 * ΛA + Λ₁) * Kb := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of hY2 k2
    linarith [(hT ν (x - unit n ν) (brk (Dfw a U ν (Yv a A l₂ μ) (x - unit n ν)) (K ν μ (x - unit n ν)))).2]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s3).trans ?_)
  nlinarith

/-- **The bound of `k_μ`** (`C_Vw₁`, `C_V = 400`). -/
theorem kV_bound (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kV a U A l₂ K ψ p μ x‖ ≤ 400 * (P * (‖a‖ * ΛA + Λ₀) + (Kb + Ψ) * (ΛA + Λ₁)) := by
  obtain ⟨hP0, hK0, hΨ0, hA0, hl00, hl10, -, -, -⟩ := h.nonneg
  have hp : ‖brk (Yv a A l₂ μ x) (p μ x)‖ ≤ 2 * (‖a‖ * ΛA + Λ₀) * P :=
    brk_le_of (h.norm_Y μ (near1_self x)) (h.hP μ)
  unfold kV
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (kK1_bound h μ) (kK2_bound h μ))) (kpsi_bound h μ))) hp).trans ?_)
  have ha0 := norm_nonneg a
  nlinarith [mul_nonneg hP0 (mul_nonneg ha0 hA0), mul_nonneg hP0 hl00, mul_nonneg hK0 hA0, mul_nonneg hK0 hl10,
    mul_nonneg hΨ0 hA0, mul_nonneg hΨ0 hl10]

/-- **The bound of `k₀`** (`C_Vw₀`, `C_V = 400`). -/
theorem k0V_bound (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (hΦ : 0 ≤ Φ) :
    ‖k0V a U A l₂ K ψ p x‖ ≤ 400 * (P * (ΛA + Λ₁) + (Kb + Ψ) * (ΛdA + ΛR + Φ * Λ₀)) := by
  obtain ⟨hP0, hK0, hΨ0, hA0, hl00, hl10, hdA0, hR0, hΦ0⟩ := h.nonneg
  -- the part of `p`
  have hp : ‖∑ μ, brk (Xv a U A l₂ μ x) (p μ x)‖ ≤ 4 * (2 * (2 * ΛA + Λ₁) * P) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ μ, ‖brk (Xv a U A l₂ μ x) (p μ x)‖ ≤ 2 * (2 * ΛA + Λ₁) * P := fun μ =>
      brk_le_of (h.norm_X μ (near1_self x)) (h.hP μ)
    refine (Finset.sum_le_sum fun μ _ => this μ).trans ?_
    simp
  -- the part of `ψ`
  have hpsi : ‖k0psi a U A l₂ ψ x‖ ≤ 2 * (8 * ΛdA + ΛR) * Ψ := by
    have e : k0psi a U A l₂ ψ x = brk ((2 * I) • ∑ μ, Dbw a U μ (A μ) x - I • Lap a U l₂ x) (ψ x) := by
      unfold k0psi
      rw [← brk_sum_left']
      congr 1
      have : ∀ μ, Dbw a U μ (Xv a U A l₂ μ) x = (2 * I) • Dbw a U μ (A μ) x - I • Dbw a U μ (Dfw a U μ l₂) x :=
        fun μ => by
          have hX : Xv a U A l₂ μ = fun y => (2 * I) • A μ y - I • Dfw a U μ l₂ y := rfl
          rw [hX]
          simp only [Dbw, Ad_sub, Ad_smul, smul_sub, smul_smul]
          module
      simp only [this, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rfl
    rw [e]
    refine brk_le_of ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (h.hψ x (near1_self x))
    · rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
      have : ‖∑ μ, Dbw a U μ (A μ) x‖ ≤ 4 * ΛdA := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun μ _ => (h.hdA μ μ).2).trans ?_
        simp
      linarith
    · rw [norm_smul, norm_I, one_mul]; exact h.hLap
  -- the part of `K`
  have hK : ‖k0K a U A l₂ K x‖ ≤ 12 * ((4 * ΛdA + 2 * (Φ * Λ₀)) * Kb) := by
    unfold k0K
    refine (norm_sum_le _ _).trans ?_
    have hμ : ∀ μ, ‖∑ ν, (if μ ≠ ν then brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x) +
        (1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x) +
        (1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x else 0)‖ ≤
        3 * ((4 * ΛdA + 2 * (Φ * Λ₀)) * Kb) := fun μ => by
      refine norm_sum_ite_le μ fun ν _ => ?_
      have k1 := h.hK μ ν x (near1_self x)
      have c1 : ‖(2 * I) • Dfw a U μ (A ν) x‖ ≤ 2 * ΛdA := by
        rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
        exact mul_le_mul_of_nonneg_left (h.hdA μ ν).1 (by norm_num)
      have c2 : ‖-I • D1 a U (D0 a U l₂) μ ν x‖ ≤ Φ * Λ₀ := by
        rw [norm_smul, norm_neg, norm_I, one_mul]; exact h.hD1 μ ν
      have c3 : ‖kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x‖ ≤ Φ * (2 * Λ₀ * Kb) := by
        refine (h.hκ μ ν _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hΦ
        have l1 : ‖I • l₂ (x - unit n μ - unit n ν)‖ ≤ Λ₀ := by
          rw [norm_smul, norm_I, one_mul]; exact (h.h2 μ ν).1
        exact brk_le_of l1 ((h.h2 μ ν).2 μ ν)
      have e1 := brk_le_of c1 k1
      have e2 := brk_le_of c2 k1
      have half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have e3 : ‖(1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x)‖ ≤ (1 / 2) * (2 * (Φ * Λ₀) * Kb) := by
        rw [norm_smul, half]; exact mul_le_mul_of_nonneg_left e2 (by norm_num)
      have e4 : ‖(1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x‖ ≤
          (1 / 2) * (Φ * (2 * Λ₀ * Kb)) := by
        rw [norm_smul, half]; exact mul_le_mul_of_nonneg_left c3 (by norm_num)
      have hs1 := norm_add_le (brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x) +
        (1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))
        ((1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x)
      have hs2 := norm_add_le (brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x))
        ((1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))
      nlinarith
    refine (Finset.sum_le_sum fun μ _ => hμ μ).trans ?_
    simp; ring_nf; rfl
  unfold k0V
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hK hpsi)) hp).trans ?_)
  nlinarith [mul_nonneg hP0 hA0, mul_nonneg hP0 hl10, mul_nonneg hK0 hdA0, mul_nonneg hK0 hR0, mul_nonneg hK0 hΦ0,
    mul_nonneg hΨ0 hdA0, mul_nonneg hΨ0 hR0, mul_nonneg hΨ0 hΦ0]

end CoreLean

end
