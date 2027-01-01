module

public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
import CoreLean.WilsonLoop.Core.ProductRemainder

/-!
# The logarithm of the relative average under two moves

The logarithm `(1/i) log 𝓜_U(B)` of the relative average at one bond is additive up to the second
order under the composition of two moves of the configuration. This is the estimate of
`𝐀ᶜ - 𝐀ᴾ` in the proof of Supplement `lem:moved-readings`, without units.

## Main statements

* `WilsonLoop.norm_sub_sub_le_of_expU_eq_mul`: the defect of a product of exponentials.
* `WilsonLoop.norm_sub_le_of_expU_eq_mul`: a factor of a product against a matrix which is near the
  difference of the two logarithms.
* `RelativeAverage.exists_norm_relLog_moveC_le`: the logarithm is at most linear and its remainder
  at most quadratic.
* `RelativeAverage.exists_norm_relLog_moveC_sub_le`: the additivity up to `C α ρ`.

## References

Supplement `lem:moved-readings`, `lem:product-field`. Core `prop:relative-average`(v)–(vii),
`eq:linear-part`, `eq:product-lipschitz`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open WilsonLoop LatticePaths LatticeKappa BlockHolonomies Blocks AverageHolo AxialReference
  RegularAverages RelativeAverage Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The defect of a product of exponentials** (Core `eq:product-lipschitz`, Supplement
`lem:product-field`): if `e^{iZ} = e^{iX}e^{iY}` with `‖X‖, ‖Y‖ ≤ 1/8` and `‖Z‖ < 1/4`, then
`‖Z - X - Y‖ ≤ 64 ‖X‖ ‖Y‖`. -/
theorem WilsonLoop.norm_sub_sub_le_of_expU_eq_mul {X Y Z : Mat} (hX : ‖X‖ ≤ 1 / 8)
    (hY : ‖Y‖ ≤ 1 / 8) (hZ : ‖Z‖ < 1 / 4)
    (h : expU (Complex.I • Z) = expU (Complex.I • X) * expU (Complex.I • Y)) :
    ‖Z - X - Y‖ ≤ 64 * ‖X‖ * ‖Y‖ := by
  have hψ : psi X Y = Z := by
    have e := congrArg (Units.val (α := Mat)) h
    simp only [expU_val, Units.val_mul] at e
    rw [← psi_zero_right hZ, psi_eq_Log, psi_eq_Log, ← e, smul_zero, NormedSpace.exp_zero, mul_one]
  rw [← hψ, sub_right_comm]
  exact (norm_psi_sub_sub_le_mul_mul hX hY).trans_eq (by ring)

namespace RelativeAverage

open Classical in
/-- **The logarithm of the relative average is at most linear and its remainder quadratic** (Core
`prop:relative-average`(v), (vi)), for a move `A'` of the base which is at most `c` and a form `B`
which is at most `b ≤ c` on the bonds of the box. -/
theorem exists_norm_relLog_moveC_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), U.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS U (boxR y (loD h) (hiD h μ μ)) c →
      ∀ (A' B : Form1 N n) {b : ℝ}, 0 ≤ b → b ≤ c →
      (∀ κ z, BoxBond y h μ κ z → ‖A' κ z‖ ≤ c) → (∀ κ z, BoxBond y h μ κ z → ‖B κ z‖ ≤ b) →
        ‖relLog (moveC U A') B y μ h‖ ≤ C * b ∧ ‖Crem (moveC U A') B y μ h‖ ≤ C * b ^ 2 := by
  obtain ⟨c, _, C₁, C₂, _, hc, -, hC₁, hC₂, -, H⟩ := relative_average_box_uniform (N := N) h
  refine ⟨min (c / 2) 1, C₁ + C₂, by positivity, by positivity, ?_⟩
  intro n _ hn U hU y μ hP A' B b hb hbc hA hB
  have hc' : min (c / 2) 1 ≤ c := (min_le_left _ _).trans (by linarith)
  obtain ⟨hbc, hb₁⟩ := le_min_iff.1 hbc
  obtain ⟨-, hQ, hC⟩ := H μ U hU hn y c c hc.le hc.le le_rfl le_rfl (hP.mono subset_rfl hc') A'
    (fun κ z hz ↦ (hA κ z hz).trans hc') B
  have hr := norm_restrictF_box_le hb hB
  have hrem : ‖Crem (moveC U A') B y μ h‖ ≤ C₂ * b ^ 2 :=
    (hC (by linarith)).1.trans (by gcongr)
  refine ⟨?_, hrem.trans (by gcongr; exact le_add_of_nonneg_left hC₁)⟩
  rw [linear_part]
  calc _ ≤ C₁ * b + C₂ * b ^ 2 :=
        (norm_add_le _ _).trans (add_le_add (hQ.trans (by gcongr)) hrem)
    _ ≤ C₁ * b + C₂ * b := by gcongr; exact pow_le_of_le_one hb hb₁ two_ne_zero
    _ = _ := by ring

open Classical in
/-- **The logarithm of the relative average under the composition of two moves** (Supplement, the
bound of `𝐀ᶜ - 𝐀ᴾ` in the proof of `lem:moved-readings`): if `e^{iB₂} = e^{iB}e^{iB₁}` on the bonds
of the box, where `B₁` and `B₂` are at most `α ≤ c` and `B` at most `ρ ≤ α`, then
`(1/i) log 𝓜_{e^{iB₁}U}(B) = (1/i) log 𝓜_U(B₂) - (1/i) log 𝓜_U(B₁)` up to `C α ρ`. -/
theorem exists_norm_relLog_moveC_sub_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 4 ≤ n →
      ∀ (U : Config N n), U.IsGaugeField → ∀ (y : Site n) (μ : Fin 4),
      PlaqBoundHS U (boxR y (loD h) (hiD h μ μ)) c →
      ∀ (B₁ B B₂ : Form1 N n) {α ρ : ℝ}, 0 ≤ ρ → ρ ≤ α → α ≤ c →
      (∀ κ z, BoxBond y h μ κ z → ‖B₁ κ z‖ ≤ α) → (∀ κ z, BoxBond y h μ κ z → ‖B κ z‖ ≤ ρ) →
      (∀ κ z, BoxBond y h μ κ z → ‖B₂ κ z‖ ≤ α) →
      (∀ κ z, BoxBond y h μ κ z →
        expU (Complex.I • B₂ κ z) = expU (Complex.I • B κ z) * expU (Complex.I • B₁ κ z)) →
        ‖relLog (moveC U B₁) B y μ h - (relLog U B₂ y μ h - relLog U B₁ y μ h)‖ ≤
          C * α * ρ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_norm_relLog_moveC_le N h
  obtain ⟨c₂, _, K, _, _, hc₂, -, hK, -, -, H₂⟩ := relative_average_box_uniform (N := N) h
  obtain ⟨c₃, K', hc₃, hK', H₃⟩ := relative_average_vii_box_uniform (N := N) h
  obtain ⟨c₄, C₄, hc₄, hC₄, H₄⟩ := exists_norm_Crem_sub_Crem_le G hG h
  refine ⟨min (min c₁ c₂) (min (min c₃ c₄) (1 / 8)), C₁ + 9 * C₄ + K' + 64 * K, by positivity,
    by positivity, ?_⟩
  intro n _ hn U hU y μ hP B₁ B B₂ α ρ hρ hρα hαc h₁ hB h₂ hprod
  have hP' {c : ℝ} (hc : min (min c₁ c₂) (min (min c₃ c₄) (1 / 8)) ≤ c) := hP.mono subset_rfl hc
  simp only [le_min_iff] at hαc
  obtain ⟨⟨hα₁, hα₂⟩, ⟨hα₃, hα₄⟩, hα₅⟩ := hαc
  have hα := hρ.trans hρα
  have h₀ : ∀ κ z, BoxBond y h μ κ z → ‖(0 : Form1 N n) κ z‖ ≤ α :=
    fun _ _ _ ↦ norm_zero.trans_le hα
  -- the defect `B₂ - B - B₁` of the product
  have hg : ∀ κ z, BoxBond y h μ κ z → ‖(B₂ - B - B₁) κ z‖ ≤ 64 * ρ * α := fun κ z hz ↦ by
    refine (norm_sub_sub_le_of_expU_eq_mul ((hB κ z hz).trans (hρα.trans hα₅))
      ((h₁ κ z hz).trans hα₅) ((h₂ κ z hz).trans_lt (by linarith)) (hprod κ z hz)).trans ?_
    have := hB κ z hz
    have := h₁ κ z hz
    gcongr
  have hdiff : ∀ κ z, BoxBond y h μ κ z → ‖(B₂ - B₁) κ z‖ ≤ 9 * ρ := fun κ z hz ↦ by
    have e : (B₂ - B₁) κ z = (B₂ - B - B₁) κ z + B κ z := by simp only [Pi.sub_apply]; abel
    rw [e]
    refine (norm_add_le_of_le (hg κ z hz) (hB κ z hz)).trans ?_
    nlinarith
  -- the remainder at the moved base, and the difference of the two remainders at `U`
  have r := (H₁ hn U hU y μ (hP' ((min_le_left _ _).trans (min_le_left _ _))) B₁ B hρ
    (hρα.trans hα₁) (fun κ z hz ↦ (h₁ κ z hz).trans hα₁) hB).2
  have r' := (H₄ hn U hU y μ (hP' ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))) B₂ B₁ hα hα₄ h₂ h₁).trans
    (mul_le_mul_of_nonneg_left (norm_restrictF_box_le (by positivity) hdiff) (by positivity))
  -- the change of the base in the linear part, and the linear part of the defect
  have q := H₃ μ U hU hn y c₃ α hc₃.le hα le_rfl hα₃ (hP' ((min_le_right _ _).trans
    ((min_le_left _ _).trans (min_le_left _ _)))) B₁ 0 h₁ h₀ B
  have g := (H₂ μ U hU hn y c₂ α hc₂.le hα le_rfl hα₂ (hP' ((min_le_left _ _).trans
    (min_le_right _ _))) 0 h₀ (B₂ - B - B₁)).2.1.trans
    (mul_le_mul_of_nonneg_left (norm_restrictF_box_le (by positivity) hg) hK)
  rw [RelativeAverage.moveC_zero] at q g
  rw [sub_zero] at q
  have hq := q.trans (c := K' * α * ρ) (by
    have := norm_restrictF_box_le hρ hB
    have := norm_restrictF_box_le hα h₁
    gcongr)
  have e : relLog (moveC U B₁) B y μ h - (relLog U B₂ y μ h - relLog U B₁ y μ h) =
      Crem (moveC U B₁) B y μ h - (Crem U B₂ y μ h - Crem U B₁ y μ h) +
      (((2 * h + 1 : ℕ) : ℂ) • Qlin (moveC U B₁) y μ h B -
        ((2 * h + 1 : ℕ) : ℂ) • Qlin U y μ h B) -
      ((2 * h + 1 : ℕ) : ℂ) • Qlin U y μ h (B₂ - B - B₁) := by
    simp only [linear_part, map_sub, smul_sub]
    abel
  rw [e]
  calc _ ≤ C₁ * ρ ^ 2 + C₄ * α * (9 * ρ) + K' * α * ρ + K * (64 * ρ * α) :=
        norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le r r') hq) g
    _ ≤ C₁ * (α * ρ) + C₄ * α * (9 * ρ) + K' * α * ρ + K * (64 * ρ * α) := by
        rw [sq]
        gcongr
    _ = _ := by ring

end RelativeAverage

/-- **The two logarithms of a product** (Supplement, the last of the six terms in the bound of
`𝐀ᶜ - 𝐀ᴾ` in `lem:moved-readings`): let `e^{iY₂} = e^{iX}e^{iY₁}` with small matrices, and let `Y₃`
be within `e` of `Y₂ - Y₁`. Then `X` is within `e + 128 ‖Y₁‖ (‖Y₃‖ + e)` of `Y₃`. -/
theorem WilsonLoop.norm_sub_le_of_expU_eq_mul {X Y₁ Y₂ Y₃ : Mat} {e : ℝ} (hX : ‖X‖ ≤ 1 / 8)
    (hY₁ : ‖Y₁‖ ≤ 1 / 128) (hY₂ : ‖Y₂‖ < 1 / 4)
    (h : expU (Complex.I • Y₂) = expU (Complex.I • X) * expU (Complex.I • Y₁))
    (he : ‖Y₃ - (Y₂ - Y₁)‖ ≤ e) :
    ‖Y₃ - X‖ ≤ e + 128 * ‖Y₁‖ * (‖Y₃‖ + e) := by
  have hd := norm_sub_sub_le_of_expU_eq_mul hX (hY₁.trans (by norm_num)) hY₂ h
  have h₁ : ‖Y₃ - X‖ ≤ e + 64 * ‖X‖ * ‖Y₁‖ := by
    rw [show Y₃ - X = Y₃ - (Y₂ - Y₁) + (Y₂ - X - Y₁) by abel]
    exact norm_add_le_of_le he hd
  have h₂ : ‖X‖ ≤ ‖Y₃‖ + ‖Y₃ - X‖ := norm_le_norm_add_norm_sub Y₃ X
  have h₃ : ‖X‖ * ‖Y₁‖ ≤ ‖X‖ * (1 / 128) := by gcongr
  have h₄ : ‖X‖ ≤ 2 * (‖Y₃‖ + e) := by linarith
  have h₅ : ‖X‖ * ‖Y₁‖ ≤ 2 * (‖Y₃‖ + e) * ‖Y₁‖ := by gcongr
  linarith

end CoreLean
