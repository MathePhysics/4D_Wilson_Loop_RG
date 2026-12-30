module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.ChangeOfBackground
public import CoreLean.WilsonLoop.Core.ComplexGaugeTransformField
public import CoreLean.WilsonLoop.Core.MovedPairConfig
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The excess of a move at one site

Let `𝐔 = e^{ia₀A'}U` over a gauge field `U`, and let `𝔡` be a form which is small at the site `x` in the unit `a`.  At the bonds and plaquettes of a domain, the form `A''` of `e^{ia₀𝔡}𝐔` over `U` then differs from `A'` by at most
`2N(𝔡; x)`, with its first differences, and the plaquettes at `x` change by at most `10ρ(a₀/a)²` if `N(𝔡; x) ≤ ρ/2` (Core, the proofs of `prop:chain-excess`, "The plaquettes", and of
`prop:membership-chain`, "The quantities and their excesses").

## Main statements

* `norm_Ad_le_two_of_near`.
* `mul_norm_movedForm_sub_le`, `sq_mul_norm_gradU_movedForm_sub_le`.
* `hs_plaq_expMul_sub_plaq_le`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {U Ub : Config N S.size} {A' 𝔡 : Form1 N S.size} {a m ρ α : ℝ} {x : Site S.size}

omit [NeZero N] in
/-- The adjoint action of an element near `1` and that of its inverse are at most doubling. -/
theorem norm_Ad_le_two_of_near {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad w X‖ ≤ 2 * ‖X‖ ∧ ‖Ad w⁻¹ X‖ ≤ 2 * ‖X‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨by rw [Subsingleton.elim (Ad w X) 0, norm_zero]; positivity, by rw [Subsingleton.elim (Ad w⁻¹ X) 0, norm_zero]; positivity⟩
  have : NeZero N := ⟨hN.ne'⟩
  have hu := Units.norm_mul_norm_inv_le_two (by simp) w hw
  have key (a b : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hab : ‖(a : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2) : ‖(a : Matrix (Fin N) (Fin N) ℂ) * X * (b : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ‖X‖ := by
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ?_
    calc _ = ‖(a : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(b : Matrix (Fin N) (Fin N) ℂ)‖ * ‖X‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (norm_nonneg _)
  exact ⟨key w w⁻¹ hu, by simpa only [Ad, inv_inv] using key w⁻¹ w (by rwa [mul_comm])⟩

/-- **The form of a product against its second factor at a bond**: `a‖A'' - A'‖ ≤ 2N(𝔡; x)` for `e^{ia₀A''} = e^{ia₀𝔡}e^{ia₀A'}`. -/
theorem mul_norm_movedForm_sub_le (ha : S.spacing 0 ≤ a) (h𝔡 : unitNorm U 𝔡 a x ≤ m) (hm : m ≤ 1 / 1024) {μ : Fin 4} (hA' : S.spacing 0 * ‖A' μ x‖ ≤ m) :
    a * ‖movedForm (S.spacing 0) 𝔡 A' μ x - A' μ x‖ ≤ 2 * unitNorm U 𝔡 a x := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hp := mul_norm_le_unitNorm (U := U) (c := 𝔡) (x := x) ha'.le μ
  have h₁ := norm_movedForm_sub_sub_le h₀ 𝔡 A' (((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hp.trans h𝔡)).trans (hm.trans (by norm_num))) (hA'.trans (hm.trans (by norm_num)))
  have h₂ := norm_le_insert' (movedForm (S.spacing 0) 𝔡 A' μ x - A' μ x) (𝔡 μ x)
  have h₃ : 64 * S.spacing 0 * ‖A' μ x‖ * ‖𝔡 μ x‖ ≤ 1 * ‖𝔡 μ x‖ := mul_le_mul_of_nonneg_right (by linarith only [hA', hm]) (norm_nonneg _)
  calc _ ≤ a * (2 * ‖𝔡 μ x‖) := mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, h₃]) ha'.le
    _ = 2 * (a * ‖𝔡 μ x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by norm_num)

/-- **The first differences of the form of a product against those of its second factor**: `a²‖∇_U A'' - ∇_U A'‖ ≤ 2N(𝔡; x)`. -/
theorem sq_mul_norm_gradU_movedForm_sub_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) (h𝔡 : unitNorm U 𝔡 a x ≤ m) (hm : m ≤ 1 / 1024) {μ ν : Fin 4} (hA₁ : S.spacing 0 * ‖A' ν x‖ ≤ m) (hA₂ : S.spacing 0 * ‖A' ν (x + unit _ μ)‖ ≤ m)
    (hD : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A' (μ, ν) x‖ ≤ m) :
    a ^ 2 * ‖gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) 𝔡 A') (μ, ν) x - gradU (S.spacing 0 : ℂ) U A' (μ, ν) x‖ ≤ 2 * unitNorm U 𝔡 a x := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  obtain ⟨p, hp⟩ : ∃ p, p = a * ‖fun ν ↦ 𝔡 ν x‖ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = a ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) U 𝔡 i x‖ := ⟨_, rfl⟩
  have hp₀ : 0 ≤ p := hp ▸ by positivity
  have hq₀ : 0 ≤ q := hq ▸ by positivity
  have hm₀ : 0 ≤ m := (unitNorm_nonneg ha'.le).trans h𝔡
  have e : unitNorm U 𝔡 a x = p + q := by rw [hp, hq]; rfl
  have hp' : S.spacing 0 * ‖𝔡 ν x‖ ≤ p := hp ▸ mul_le_mul ha (norm_le_pi_norm (fun ν ↦ 𝔡 ν x) ν) (norm_nonneg _) ha'.le
  have g₁ : a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (𝔡 ν) x‖ ≤ q := hq ▸ mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) U 𝔡 i x) (μ, ν)) (sq_nonneg a)
  have hm₃ : m ≤ 1 / 32 := hm.trans (by norm_num)
  have k₁ : S.spacing 0 * ‖𝔡 ν (x + unit _ μ)‖ ≤ m := (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((mul_norm_add_unit_le hU ha μ ν).trans h𝔡)
  have k₂ : S.spacing 0 * ‖𝔡 ν x‖ ≤ m := hp'.trans (by linarith only [h𝔡, e, hq₀])
  have h₁ := norm_Dfw_movedForm_sub_sub_le h₀ (hU μ x) (ν := ν) (k₂.trans hm₃) (k₁.trans hm₃) (hA₁.trans hm₃) (hA₂.trans hm₃)
  have h₂ := norm_le_insert' (Dfw (S.spacing 0 : ℂ) U μ (movedForm (S.spacing 0) 𝔡 A' ν) x - Dfw (S.spacing 0 : ℂ) U μ (A' ν) x) (Dfw (S.spacing 0 : ℂ) U μ (𝔡 ν) x)
  simp only [gradU] at hD ⊢
  have h₃ : a ^ 2 * (256 * S.spacing 0 * (‖A' ν (x + unit _ μ)‖ * ‖Dfw (S.spacing 0 : ℂ) U μ (𝔡 ν) x‖)) ≤ 256 * m * q := by
    calc _ = 256 * (S.spacing 0 * ‖A' ν (x + unit _ μ)‖) * (a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (𝔡 ν) x‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hA₂ (by norm_num)) g₁ (by positivity) (by positivity)
  have h₄ : a ^ 2 * (256 * S.spacing 0 * (‖𝔡 ν x‖ * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖)) ≤ 256 * m * p := by
    calc _ = 256 * (S.spacing 0 * ‖𝔡 ν x‖) * (a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) U μ (A' ν) x‖) := by ring
      _ ≤ 256 * p * m := mul_le_mul (mul_le_mul_of_nonneg_left hp' (by norm_num)) hD (by positivity) (by positivity)
      _ = _ := by ring
  have h₅ := mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_right h₁ _)) (sq_nonneg a)
  rw [mul_add, mul_add, mul_add] at h₅
  have hmp : m * p ≤ 1 / 1024 * p := mul_le_mul_of_nonneg_right hm hp₀
  have hmq : m * q ≤ 1 / 1024 * q := mul_le_mul_of_nonneg_right hm hq₀
  rw [e]
  linarith only [h₅, h₃, h₄, g₁, hmp, hmq, hp₀, hq₀]

/-- **The plaquettes of a move of a configuration near a gauge field**: if `𝐔 = e^{ia₀A'}U` at the two bonds of a plaquette which start at `x`, the plaquette of `𝐔` at `x` is at most `α(a₀/a)²`, and `2N(𝔡; x) ≤ ρ`,
then the plaquette of `e^{ia₀𝔡}𝐔` differs from that of `𝐔` by at most `10ρ(a₀/a)²`. -/
theorem hs_plaq_expMul_sub_plaq_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a) {μ ν : Fin 4} (hUb : ∀ κ, κ = μ ∨ κ = ν → Ub κ x = expMul (S.spacing 0 : ℂ) A' U κ x) (hA' : ∀ κ, κ = μ ∨ κ = ν → a * ‖A' κ x‖ ≤ m) (hm : m ≤ 1 / 1024) (hα : 0 ≤ α)
    (hαN : √N * α ≤ 1 / 512) (hρ : ρ ≤ 1 / 512) (h𝔡 : 2 * unitNorm U 𝔡 a x ≤ ρ)
    (hp : hs (((plaq Ub μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ α * (S.spacing 0 / a) ^ 2) :
    hs (((plaq (expMul (S.spacing 0 : ℂ) 𝔡 Ub) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - ((plaq Ub μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ≤
      10 * ρ * (S.spacing 0 / a) ^ 2 := by
  have h₀ := S.spacing_pos 0
  have ha' := h₀.trans_le ha
  have hN𝔡 := unitNorm_nonneg (U := U) (c := 𝔡) (x := x) ha'.le
  have hm₀ : 0 ≤ m := (mul_nonneg ha'.le (norm_nonneg _)).trans (hA' μ (.inl rfl))
  -- the adjoint action of `𝐔` at the two bonds
  have hAd (σ : Fin 4) (hσ : σ = μ ∨ σ = ν) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (Ub σ x) Z‖ ≤ 2 * ‖Z‖ := by
    have hsm : ‖(Complex.I * (S.spacing 0 : ℂ)) • A' σ x‖ ≤ 1 / 1024 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans ((hA' σ hσ).trans hm)
    have h₁ := RetainedSmallField.norm_exp_sub_one_le_two (hsm.trans (by norm_num))
    rw [hUb σ hσ, expMul, Ad_mul]
    refine (norm_Ad_le_two_of_near ?_ _).1.trans (by rw [G.opNorm_Ad (hU σ x)])
    rw [expU_val]
    exact h₁.trans (by linarith only [hsm])
  -- the form `A'` in the directions of the plaquette, and zero in the others
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : Form1 N S.size, ∀ κ y, A₁ κ y = if κ = μ ∨ κ = ν then A' κ y else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have s₂ (κ : Fin 4) : a * ‖A₁ κ x‖ ≤ m := by
    rw [hA₁]
    split_ifs with hκ
    · exact hA' κ hκ
    · rwa [norm_zero, mul_zero]
  have hch := (unitNorm_expMul_le (c := 𝔡) (A := A₁) (τ := m) hU ha (hm.trans (by norm_num)) s₂).trans (mul_le_mul_of_nonneg_right (by linarith only [hm] : 1 + 8 * m ≤ 2) hN𝔡)
  have hD (κ κ' : Fin 4) (hκ : κ = μ ∨ κ = ν) : a ^ 2 * ‖gradU (S.spacing 0 : ℂ) Ub 𝔡 (κ, κ') x‖ ≤ 2 * ρ := by
    have e₁ : gradU (S.spacing 0 : ℂ) Ub 𝔡 (κ, κ') x = gradU (S.spacing 0 : ℂ) (expMul (S.spacing 0 : ℂ) A₁ U) 𝔡 (κ, κ') x := by
      simp only [gradU, Dfw, hUb κ hκ, expMul, hA₁, ite_eq_left hκ]
    rw [e₁]
    exact ((sq_mul_norm_gradU_le_unitNorm ha'.le (κ, κ')).trans hch).trans (by linarith only [h𝔡, hN𝔡])
  have h𝔡' : unitNorm U 𝔡 a x ≤ ρ := by linarith only [h𝔡, hN𝔡]
  have h := MovedPlaquette.moved_plaquette_cfg (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) Ub 𝔡 μ ν x h₀ ha hα (hN𝔡.trans h𝔡') (hAd μ (.inl rfl)) (hAd ν (.inr rfl)) hp ((mul_norm_le_unitNorm ha'.le μ).trans h𝔡')
    ((mul_norm_add_unit_le hU ha μ ν).trans h𝔡') ((mul_norm_add_unit_le hU ha ν μ).trans h𝔡') ((mul_norm_le_unitNorm ha'.le ν).trans h𝔡') (hD μ ν (.inl rfl)) (hD ν μ (.inr rfl)) hαN hρ
  rw [← expMul_ofReal] at h
  exact h.1.trans h.2

end CoreLean.WilsonLoop
