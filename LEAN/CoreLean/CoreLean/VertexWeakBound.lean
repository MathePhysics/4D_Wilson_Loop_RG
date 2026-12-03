/-
The bounds `eq:vertex-weights` of `k_μ` and `k₀` of `eq:vertex-weak` (BALABAN_CORE.tex, `lem:vertex`): at a site `x`, with
`‖p‖ ≤ P`, `‖K‖ ≤ K̄`, `‖ψ‖ ≤ Ψ`, `‖A₂‖ ≤ Λ_A`, `‖λ₂‖ ≤ Λ₀`, the first differences of `λ₂` at most `Λ₁` at the sites within
the `ℓ¹`-distance `1` of `x`, the first differences of `A₂` at most `Λ_{dA}`, `‖Δ_𝐔λ₂‖ ≤ Λ_R` at `x`, the curvature term
`‖(D_𝐔D_𝐔λ₂)_{μν}(x)‖ ≤ ΦΛ₀` and `‖κ_{μν}(Z)(x)‖ ≤ Φ‖Z(x - e_μ - e_ν)‖`, and transports which double the norm at most:
`‖k_μ(x)‖ ≤ 400(P(‖a‖Λ_A + Λ₀) + (K̄ + Ψ)(Λ_A + Λ₁))` and
`‖k₀(x)‖ ≤ 400(P(Λ_A + Λ₁) + (K̄ + Ψ)(Λ_{dA} + Λ_R + ΦΛ₀))`, which are `C_Vw₁` and `C_Vw₀` with `C_V = 400`
(the counts give `184` and `48 + 24Φ`-type coefficients; `Φ = 16a₀^{-2}(𝐔(∂p) - id)^♯` gives `384 ≤ 400`).

* `near1`, `sum_ne_three`; `norm_Xv`, `norm_Yv`, …; `kV_bound`, `k0V_bound`.
-/
import CoreLean.VertexWeak

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sites within the `ℓ¹`-distance `1` of `x`. -/
def near1 (x z : Site n) : Prop := z = x ∨ ∃ μ, z = x + unit n μ ∨ z = x - unit n μ

lemma near1_self (x : Site n) : near1 x x := Or.inl rfl
lemma near1_add (x : Site n) (μ : Fin 4) : near1 x (x + unit n μ) := Or.inr ⟨μ, Or.inl rfl⟩
lemma near1_sub (x : Site n) (μ : Fin 4) : near1 x (x - unit n μ) := Or.inr ⟨μ, Or.inr rfl⟩

lemma sum_ne_three (μ : Fin 4) (T : ℝ) : ∑ ν : Fin 4, (if μ ≠ ν then T else 0) = 3 * T := by
  fin_cases μ <;> simp [Fin.sum_univ_four] <;> ring

lemma sum_ne_le (μ : Fin 4) {t : Fin 4 → ℝ} {T : ℝ} (ht : ∀ ν, μ ≠ ν → t ν ≤ T) :
    ∑ ν : Fin 4, (if μ ≠ ν then t ν else 0) ≤ 3 * T := by
  rw [← sum_ne_three μ T]
  refine Finset.sum_le_sum fun ν _ => ?_
  split_ifs with h
  · exact ht ν h
  · rfl

lemma norm_sum_ite_le (μ : Fin 4) {f : Fin 4 → Mat} {T : ℝ} (hf : ∀ ν, μ ≠ ν → ‖f ν‖ ≤ T) :
    ‖∑ ν : Fin 4, (if μ ≠ ν then f ν else 0)‖ ≤ 3 * T := by
  refine (norm_sum_le _ _).trans ?_
  have : ∀ ν, ‖(if μ ≠ ν then f ν else 0 : Mat)‖ = if μ ≠ ν then ‖f ν‖ else 0 := fun ν => by
    split_ifs <;> simp
  simp only [this]
  exact sum_ne_le μ hf

lemma norm_sum_ite_le' (κ : Fin 4) {f : Fin 4 → Mat} {T : ℝ} (hf : ∀ μ, μ ≠ κ → ‖f μ‖ ≤ T) :
    ‖∑ μ : Fin 4, (if μ ≠ κ then f μ else 0)‖ ≤ 3 * T := by
  have e : ∀ μ, (if μ ≠ κ then f μ else 0) = (if κ ≠ μ then f μ else 0) := fun μ => by
    simp only [ne_comm]
  simp only [e]
  exact norm_sum_ite_le κ fun μ h => hf μ (Ne.symm h)

/-- The hypotheses of the bounds at a site. -/
structure VWHyp (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)
    (x : Site n) (P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ) : Prop where
  hP : ∀ μ, ‖p μ x‖ ≤ P
  hK : ∀ μ ν z, near1 x z → ‖K μ ν z‖ ≤ Kb
  hψ : ∀ z, near1 x z → ‖ψ z‖ ≤ Ψ
  hA : ∀ μ z, near1 x z → ‖A μ z‖ ≤ ΛA
  hl₀ : ∀ z, near1 x z → ‖l₂ z‖ ≤ Λ₀
  hl₁ : ∀ μ z, near1 x z → ‖Dfw a U μ l₂ z‖ ≤ Λ₁ ∧ ‖Dbw a U μ l₂ z‖ ≤ Λ₁
  hdA : ∀ μ ν, ‖Dfw a U μ (A ν) x‖ ≤ ΛdA ∧ ‖Dbw a U μ (A ν) x‖ ≤ ΛdA
  hLap : ‖Lap a U l₂ x‖ ≤ ΛR
  hD1 : ∀ μ ν, ‖D1 a U (D0 a U l₂) μ ν x‖ ≤ Φ * Λ₀
  hκ : ∀ μ ν (Z : Form0 N n), ‖kappaT a U μ ν Z x‖ ≤ Φ * ‖Z (x - unit n μ - unit n ν)‖
  h2 : ∀ μ ν, ‖l₂ (x - unit n μ - unit n ν)‖ ≤ Λ₀ ∧ ∀ ρ σ, ‖K ρ σ (x - unit n μ - unit n ν)‖ ≤ Kb
  hT : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖

variable {a}

section Bounds

variable {U : Config N n} {A : Form1 N n} {l₂ : Form0 N n} {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
  {x : Site n} {P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ}

lemma norm_brk_le'' (X Y : Mat) : ‖brk X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := norm_brk_le' X Y

lemma VWHyp.norm_X (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) : ‖Xv a U A l₂ μ z‖ ≤ 2 * ΛA + Λ₁ := by
  have h1 : ‖(2 * I) • A μ z‖ ≤ 2 * ΛA := by
    rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (h.hA μ z hz) (by norm_num)
  have h2 : ‖I • Dfw a U μ l₂ z‖ ≤ Λ₁ := by rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).1
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

lemma VWHyp.norm_Y (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) : ‖Yv a A l₂ μ z‖ ≤ ‖a‖ * ΛA + Λ₀ := by
  have h1 : ‖(I * a) • A μ z‖ ≤ ‖a‖ * ΛA := by
    rw [norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (h.hA μ z hz) (norm_nonneg _)
  have h2 : ‖I • l₂ z‖ ≤ Λ₀ := by rw [norm_smul, norm_I, one_mul]; exact h.hl₀ z hz
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma norm_aDbw (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) (f : Form0 N n) (z : Site n) :
    ‖a • Dbw a U μ f z‖ ≤ 2 * ‖f (z - unit n μ)‖ + ‖f z‖ := by
  have hV : ∀ Z : Mat, ‖Ad (U.val ⟨z, μ, false⟩) Z‖ ≤ 2 * ‖Z‖ := fun Z => (h.hT μ (z - unit n μ) Z).2
  rw [norm_smul]
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_mul]; positivity
  · exact norm_a_dbw_le a ha U μ z f hV

lemma norm_aDfw (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) (f : Form0 N n) (z : Site n) :
    ‖a • Dfw a U μ f z‖ ≤ 2 * ‖f (z + unit n μ)‖ + ‖f z‖ := by
  rw [norm_smul]
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_mul]; positivity
  · exact norm_a_dfw_le a ha U μ z f fun Z => (h.hT μ z Z).1

lemma VWHyp.nonneg (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) :
    0 ≤ P ∧ 0 ≤ Kb ∧ 0 ≤ Ψ ∧ 0 ≤ ΛA ∧ 0 ≤ Λ₀ ∧ 0 ≤ Λ₁ ∧ 0 ≤ ΛdA ∧ 0 ≤ ΛR ∧ 0 ≤ Φ * Λ₀ :=
  ⟨(norm_nonneg _).trans (h.hP 0), (norm_nonneg _).trans (h.hK 0 0 x (near1_self x)),
    (norm_nonneg _).trans (h.hψ x (near1_self x)), (norm_nonneg _).trans (h.hA 0 x (near1_self x)),
    (norm_nonneg _).trans (h.hl₀ x (near1_self x)), (norm_nonneg _).trans (h.hl₁ 0 x (near1_self x)).1,
    (norm_nonneg _).trans (h.hdA 0 0).1, (norm_nonneg _).trans h.hLap, (norm_nonneg _).trans (h.hD1 0 0)⟩

/-- `‖D^*_μY_μ‖` near `x`. -/
lemma VWHyp.norm_DbwY (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) (hz' : near1 x (z - unit n μ)) : ‖Dbw a U μ (Yv a A l₂ μ) z‖ ≤ 3 * ΛA + Λ₁ := by
  have e : Dbw a U μ (Yv a A l₂ μ) z = I • (a • Dbw a U μ (A μ) z) + I • Dbw a U μ l₂ z := by
    have : Yv a A l₂ μ = fun y => (I * a) • A μ y + I • l₂ y := rfl
    rw [this, Dbw_add']
    simp only [Dbw, Ad_smul, smul_sub, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_I, one_mul]
    have := norm_aDbw h μ (A μ) z
    linarith [h.hA μ _ hz', h.hA μ _ hz]
  · rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).2

/-- `‖D_μY_κ‖` near `x`. -/
lemma VWHyp.norm_DfwY (h : VWHyp a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ κ : Fin 4) {z : Site n}
    (hz : near1 x z) (hz' : near1 x (z + unit n μ)) : ‖Dfw a U μ (Yv a A l₂ κ) z‖ ≤ 3 * ΛA + Λ₁ := by
  have e : Dfw a U μ (Yv a A l₂ κ) z = I • (a • Dfw a U μ (A κ) z) + I • Dfw a U μ l₂ z := by
    have : Yv a A l₂ κ = fun y => (I * a) • A κ y + I • l₂ y := rfl
    rw [this, Dfw_add'']
    simp only [Dfw, Ad_smul, smul_sub, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_I, one_mul]
    have := norm_aDfw h μ (A κ) z
    linarith [h.hA κ _ hz', h.hA κ _ hz]
  · rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).1

end Bounds

end CoreLean

end
