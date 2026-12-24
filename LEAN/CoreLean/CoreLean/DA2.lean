module

public import CoreLean.DA1
public import CoreLean.OpNorm

@[expose] public section

/-! # `lem:direct-action`, DA2: one plaquette along the disc

For the form `𝐀_τ = (t + τζ)𝓗` (`zform`, `ζ` at the first ends of the bonds) and a plaquette `p = p_{μν}(x)` whose bonds
carry the bounds of `lem:direct-action` (`‖Ad_{𝐔(b)}‖ ≤ 2`, `a_j‖𝓗‖, a_j²‖∇_𝐔𝓗‖ ≤ h`, `|∂ζ| ≤ c_ζ/a_j`,
`|𝐔(∂p) − id| ≤ α(a₀/a_j)²`), for `|t|, |τ| ≤ 1`: `a_j‖𝐀_τ‖ ≤ 2h ≤ ρ` and `a_j²‖D_𝐔𝐀_τ‖ ≤ 2(1 + c_ζ)h ≤ 2ρ`,
`ρ = (2 + c_ζ)h`, so that `‖W_τ − 𝐔(∂p)‖ ≤ 10ρ(a₀/a_j)²` for `W_τ = (e^{ia₀𝐀_τ}𝐔)(∂p)` (`cor:moved-plaquette`,
`moved_plaquette_cfg`); then `‖W_τ − id‖ ≤ (√Nα + 10ρ)(a₀/a_j)² ≤ 1/32`, and by `norm_aW_sub_le`
`|a(W_τ) − a(W₀)| ≤ 21ρ(√Nα + 10ρ)(a₀/a_j)⁴`.
* `zform`, `move_eq_expMul`, `dcov_zform`, `plaquette_disc_bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace DirectAction

open MovedPlaquette LatticePaths RegularAverages

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`𝐀_τ = (t + τζ)𝓗`**, with `ζ` at the first end of the bond. -/
def zform (t τ : ℂ) (ζ : Site n → ℝ) (H : Form1 N n) : Form1 N n := fun μ y => (t + τ * (ζ y : ℂ)) • H μ y

omit [NeZero N] [NeZero n] in
lemma move_eq_expMul (U : Config N n) (A : Form1 N n) (η : ℝ) : move U A η = expMul (η : ℂ) A U := by
  funext μ x
  simp only [move, expMul, smul_smul]

omit [NeZero N] [NeZero n] in
/-- `D_{𝐔}𝐀_τ = (t + τζ(x))D_𝐔𝓗 + τ(ζ(x + e_μ) − ζ(x))η⁻¹Ad_{𝐔(x,μ)}𝓗_ν(x + e_μ)`. -/
lemma dcov_zform (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t τ : ℂ) (η : ℝ) (μ ν : Fin 4) (x : Site n) :
    Dcov U (zform t τ ζ H) η μ ν x = (t + τ * (ζ x : ℂ)) • Dcov U H η μ ν x +
      (τ * ((ζ (x + unit n μ) : ℂ) - ζ x)) • (((η : ℂ)⁻¹) • Ad (U μ x) (H ν (x + unit n μ))) := by
  simp only [Dcov, zform, Ad_smul, smul_sub, smul_smul]
  have e : ∀ (a b : ℂ) (M : Mat), a • M = b • M + (a - b) • M := fun a b M => by rw [sub_smul]; abel
  rw [e ((η : ℂ)⁻¹ * (t + τ * (ζ (x + unit n μ) : ℂ))) ((t + τ * (ζ x : ℂ)) * (η : ℂ)⁻¹)
    (Ad (U μ x) (H ν (x + unit n μ)))]
  have e2 : (η : ℂ)⁻¹ * (t + τ * (ζ (x + unit n μ) : ℂ)) - (t + τ * (ζ x : ℂ)) * (η : ℂ)⁻¹ =
      τ * ((ζ (x + unit n μ) : ℂ) - ζ x) * (η : ℂ)⁻¹ := by ring
  rw [e2, show (η : ℂ)⁻¹ * (t + τ * (ζ x : ℂ)) = (t + τ * (ζ x : ℂ)) * (η : ℂ)⁻¹ by ring]
  abel

omit [NeZero N] [NeZero n] in
lemma norm_coef_le {t τ : ℂ} (ht : ‖t‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ‖t + τ * (z : ℂ)‖ ≤ 2 := by
  have h1 : ‖τ * (z : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz0]
    nlinarith only [hτ, hz0, hz1, norm_nonneg τ]
  linarith only [norm_add_le t (τ * (z : ℂ)), ht, h1]

omit [NeZero N] [NeZero n] in
/-- **The bound of one covariant difference of `𝐀_τ`.** -/
lemma norm_dcov_zform_le (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) {t τ : ℂ} (ht : ‖t‖ ≤ 1)
    (hτ : ‖τ‖ ≤ 1) {η a h c : ℝ} (hη : 0 < η) (ha : η ≤ a) (hh : 0 ≤ h) (hc : 0 ≤ c) (μ ν : Fin 4) (x : Site n)
    (hζx : 0 ≤ ζ x ∧ ζ x ≤ 1) (hAd : ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖)
    (hH : a * ‖H ν (x + unit n μ)‖ ≤ h) (hD : a ^ 2 * ‖Dcov U H η μ ν x‖ ≤ h)
    (hdζ : |ζ (x + unit n μ) - ζ x| ≤ c * η / a) :
    a ^ 2 * ‖Dcov U (zform t τ ζ H) η μ ν x‖ ≤ 2 * ((2 + c) * h) := by
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  rw [dcov_zform]
  have hc0 := norm_coef_le ht hτ hζx.1 hζx.2
  have hd : ‖τ * ((ζ (x + unit n μ) : ℂ) - ζ x)‖ ≤ c * η / a := by
    rw [norm_mul, show ((ζ (x + unit n μ) : ℂ) - ζ x) = ((ζ (x + unit n μ) - ζ x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have := abs_nonneg (ζ (x + unit n μ) - ζ x)
    nlinarith only [hτ, hdζ, this, norm_nonneg τ]
  have hinv : ‖(η : ℂ)⁻¹‖ = η⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have h2 : ‖(((η : ℂ)⁻¹) • Ad (U μ x) (H ν (x + unit n μ)))‖ ≤ η⁻¹ * (2 * ‖H ν (x + unit n μ)‖) := by
    rw [norm_smul, hinv]; exact mul_le_mul_of_nonneg_left (hAd _) (by positivity)
  have hsum := norm_add_le ((t + τ * (ζ x : ℂ)) • Dcov U H η μ ν x)
    ((τ * ((ζ (x + unit n μ) : ℂ) - ζ x)) • (((η : ℂ)⁻¹) • Ad (U μ x) (H ν (x + unit n μ))))
  rw [norm_smul, norm_smul] at hsum
  have hDn := norm_nonneg (Dcov U H η μ ν x)
  have hHn := norm_nonneg (H ν (x + unit n μ))
  have t1 : a ^ 2 * (‖t + τ * (ζ x : ℂ)‖ * ‖Dcov U H η μ ν x‖) ≤ 2 * h := by
    calc a ^ 2 * (‖t + τ * (ζ x : ℂ)‖ * ‖Dcov U H η μ ν x‖) ≤ a ^ 2 * (2 * ‖Dcov U H η μ ν x‖) := by gcongr
      _ = 2 * (a ^ 2 * ‖Dcov U H η μ ν x‖) := by ring
      _ ≤ 2 * h := by linarith only [hD]
  have t2 : a ^ 2 * (‖τ * ((ζ (x + unit n μ) : ℂ) - ζ x)‖ *
      ‖(((η : ℂ)⁻¹) • Ad (U μ x) (H ν (x + unit n μ)))‖) ≤ 2 * c * h := by
    calc _ ≤ a ^ 2 * ((c * η / a) * (η⁻¹ * (2 * ‖H ν (x + unit n μ)‖))) := by
          gcongr
      _ = 2 * c * (a * ‖H ν (x + unit n μ)‖) := by field_simp
      _ ≤ 2 * c * h := by gcongr
  calc a ^ 2 * ‖_‖ ≤ a ^ 2 * (‖t + τ * (ζ x : ℂ)‖ * ‖Dcov U H η μ ν x‖ + ‖τ * ((ζ (x + unit n μ) : ℂ) - ζ x)‖ *
        ‖(((η : ℂ)⁻¹) • Ad (U μ x) (H ν (x + unit n μ)))‖) := by gcongr
    _ ≤ 2 * h + 2 * c * h := by rw [mul_add]; exact add_le_add t1 t2
    _ ≤ 2 * ((2 + c) * h) := by nlinarith only [hh, hc]

omit [NeZero N] [NeZero n] in
lemma norm_zform_le {t τ : ℂ} (ht : ‖t‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) (ζ : Site n → ℝ)
    (H : Form1 N n) {a h c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) (μ : Fin 4) (y : Site n) (hζy : 0 ≤ ζ y ∧ ζ y ≤ 1)
    (hH : a * ‖H μ y‖ ≤ h)
    (ha : 0 ≤ a) : a * ‖zform t τ ζ H μ y‖ ≤ (2 + c) * h := by
  simp only [zform]
  rw [norm_smul]
  have := norm_coef_le ht hτ hζy.1 hζy.2
  have hn := norm_nonneg (H μ y)
  nlinarith only [this, hH, hn, ha, hc, hh, mul_nonneg ha hn]

/-- **One plaquette along the disc** (see the module documentation). -/
theorem plaquette_disc_bound (hN : 1 ≤ N) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) {η a h c α : ℝ} (hη : 0 < η) (ha : η ≤ a) (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hρ : (2 + c) * h ≤ 1 / 512) (μ ν : Fin 4) (x : Site n)
    (hAd1 : ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (hAd4 : ∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α * (η / a) ^ 2)
    (hH1 : a * ‖H μ x‖ ≤ h) (hH2 : a * ‖H ν (x + unit n μ)‖ ≤ h)
    (hH3 : a * ‖H μ (x + unit n ν)‖ ≤ h) (hH4 : a * ‖H ν x‖ ≤ h)
    (hD1 : a ^ 2 * ‖Dcov U H η μ ν x‖ ≤ h) (hD2 : a ^ 2 * ‖Dcov U H η ν μ x‖ ≤ h)
    (hζx : 0 ≤ ζ x ∧ ζ x ≤ 1) (hζμ : 0 ≤ ζ (x + unit n μ) ∧ ζ (x + unit n μ) ≤ 1)
    (hζν : 0 ≤ ζ (x + unit n ν) ∧ ζ (x + unit n ν) ≤ 1)
    (hζ1 : |ζ (x + unit n μ) - ζ x| ≤ c * η / a) (hζ2 : |ζ (x + unit n ν) - ζ x| ≤ c * η / a)
    {t τ : ℂ} (ht : ‖t‖ ≤ 1) (hτ : ‖τ‖ ≤ 1) :
    ‖actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x - actionTerm (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x‖ ≤
      21 * ((2 + c) * h) * (Real.sqrt N * α + 10 * ((2 + c) * h)) * (η / a) ^ 4 := by
  set ρ := (2 + c) * h with hρdef
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  have hρ0 : 0 ≤ ρ := by positivity
  -- the moved plaquettes for `|s| ≤ 1`
  have hW : ∀ s : ℂ, ‖s‖ ≤ 1 →
      ‖((plaq (expMul (η : ℂ) (zform t s ζ H) U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤
        10 * ρ * (η / a) ^ 2 := by
    intro s hs1
    have h := (moved_plaquette_cfg hN U (zform t s ζ H) μ ν x hη ha hα hρ0 hAd1 hAd4 hP
      (norm_zform_le ht hs1 ζ H hc hh μ x hζx hH1 ha0.le) (norm_zform_le ht hs1 ζ H hc hh ν _ hζμ hH2 ha0.le)
      (norm_zform_le ht hs1 ζ H hc hh μ _ hζν hH3 ha0.le) (norm_zform_le ht hs1 ζ H hc hh ν x hζx hH4 ha0.le)
      (norm_dcov_zform_le U H ζ ht hs1 hη ha hh hc μ ν x hζx hAd1 hH2 hD1 hζ1)
      (norm_dcov_zform_le U H ζ ht hs1 hη ha hh hc ν μ x hζx hAd4 hH3 hD2 hζ2) hsm hρ).2
    rwa [move_eq_expMul] at h
  have ht2 : (η / a) ^ 2 ≤ 1 := pow_le_one₀ (div_pos hη ha0).le ((div_le_one ha0).2 ha)
  have hP1 : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * α * (η / a) ^ 2 := by
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    calc Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ Real.sqrt N * (α * (η / a) ^ 2) :=
          mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
      _ = _ := by ring
  set δ := (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 2 with hδdef
  have hnear : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖((plaq (expMul (η : ℂ) (zform t s ζ H) U) μ ν x : GLN) : Mat) - 1‖ ≤ δ := by
    intro s hs1
    have e : ((plaq (expMul (η : ℂ) (zform t s ζ H) U) μ ν x : GLN) : Mat) - 1 =
        (((plaq (expMul (η : ℂ) (zform t s ζ H) U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) +
          (((plaq U μ ν x : GLN) : Mat) - 1) := by abel
    rw [e, hδdef]
    exact (norm_add_le _ _).trans (by nlinarith only [hW s hs1, hP1])
  have hδ : δ ≤ 1 / 32 := by
    rw [hδdef]
    have h1 : Real.sqrt N * α + 10 * ρ ≤ 1 / 32 := by linarith only [hsm, hρ]
    have h0 : 0 ≤ Real.sqrt N * α + 10 * ρ := by positivity
    nlinarith only [h1, h0, ht2, sq_nonneg (η / a)]
  have hτ0 : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; norm_num
  have hX : ‖((plaq (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x : GLN) : Mat) -
      ((plaq (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x : GLN) : Mat)‖ ≤ 20 * ρ * (η / a) ^ 2 := by
    have e : ((plaq (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x : GLN) : Mat) -
        ((plaq (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x : GLN) : Mat) =
        (((plaq (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) -
          (((plaq (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith only [hW τ hτ, hW 0 hτ0])
  have hb := norm_aW_sub_le (plaq (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x)
    (plaq (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x) hδ (hnear τ hτ) (hnear 0 hτ0)
  have hδ0 : 0 ≤ δ := by positivity
  calc ‖actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x - actionTerm (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x‖
      ≤ 21 / 20 * δ * (20 * ρ * (η / a) ^ 2) := hb.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    _ = 21 * ρ * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4 := by rw [hδdef]; ring

end DirectAction
end CoreLean
