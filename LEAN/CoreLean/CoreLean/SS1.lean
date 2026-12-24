module

public import CoreLean.MovedPlaquette
public import CoreLean.CubeGaugeArith
public import CoreLean.CurrentExpansion

@[expose] public section

/-! # `prop:space-stability`, SS1: `cor:moved-plaquette` for a configuration

`cor:moved-plaquette` as the core states it: `𝐔` is a configuration (not necessarily `G`-valued) such that `Ad_{𝐔(b)}`
changes the operator norm by a factor of at most `2` on the bonds `b` of `p = p_{μν}(x)`, `a ≥ a₀`,
`|𝐔(∂p) − id| ≤ α₀(a₀/a)²`, `a‖𝐀(b)‖ ≤ ρ`, `a²‖(D_{𝐔,μ}𝐀_ν)(x)‖, a²‖(D_{𝐔,ν}𝐀_μ)(x)‖ ≤ 2ρ`, `√Nα₀, ρ ≤ 1/512`. Then
`|(e^{ia₀𝐀}𝐔)(∂p) − 𝐔(∂p)| ≤ ‖(e^{ia₀𝐀}𝐔)(∂p) − 𝐔(∂p)‖ ≤ 10ρ(a₀/a)²`. The proof is the core's: `eq:moved-plaquette`
(`moved_identity`), the sum `𝖺 + 𝖻 − 𝖼 − 𝖽` (`sum_identity`), `‖Ad_P Z − Z‖ ≤ 4‖P − id‖‖Z‖` for `‖P − id‖ ≤ 1/2`,
`e^s − 1 − s ≤ s²` for the product of the four exponentials (`prod_exp_small`), and `‖𝐔(∂p)‖ ≤ 2`. The operator norms
of `a₀𝖺, …, a₀𝖽` are at most `(1, 2, 3, 2)·ρa₀/a` (the core bounds each by `4ρa₀/a`), and the constant obtained is `5`.
* `norm_Ad_P_sub_le`, `moved_plaquette_cfg`. -/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace MovedPlaquette

open LatticePaths LatticeKappa RegularAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {n : ℕ} [NeZero n]

/-- `‖Ad_P Z − Z‖ ≤ 4‖P − id‖‖Z‖` for `‖P − id‖ ≤ 1/2`. -/
theorem norm_Ad_P_sub_le (P : GLN) (Z : Mat) (hP : ‖(P : Mat) - 1‖ ≤ 1 / 2) :
    ‖Ad P Z - Z‖ ≤ 4 * ‖(P : Mat) - 1‖ * ‖Z‖ := by
  have hInv := (CubeGaugeArith.norm_inv_sub_one_le (P : Mat) hP).2.1
  rw [Ring.inverse_unit] at hInv
  calc ‖Ad P Z - Z‖ ≤ 2 * ‖(P : Mat) - 1‖ * ‖Z‖ * ‖((P⁻¹ : GLN) : Mat)‖ := _root_.CoreLean.norm_Ad_sub_le _ _
    _ ≤ 2 * ‖(P : Mat) - 1‖ * ‖Z‖ * 2 := by gcongr
    _ = 4 * ‖(P : Mat) - 1‖ * ‖Z‖ := by ring

/-- **`cor:moved-plaquette`** for a configuration whose adjoint maps on the bonds of `p` change the operator norm by a
factor of at most `2`. -/
theorem moved_plaquette_cfg (hN : 1 ≤ N) (U : Config N n) (A : Fin 4 → Site n → Mat) (μ ν : Fin 4) (x : Site n)
    {η a ρ α₀ : ℝ} (hη : 0 < η) (ha : η ≤ a) (hα₀ : 0 ≤ α₀) (hρ : 0 ≤ ρ)
    (hAd1 : ∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) (hAd4 : ∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖)
    (hP : hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ α₀ * (η / a) ^ 2)
    (hA1 : a * ‖A μ x‖ ≤ ρ) (hA2 : a * ‖A ν (x + unit n μ)‖ ≤ ρ)
    (hA3 : a * ‖A μ (x + unit n ν)‖ ≤ ρ) (hA4 : a * ‖A ν x‖ ≤ ρ)
    (hD1 : a ^ 2 * ‖Dcov U A η μ ν x‖ ≤ 2 * ρ) (hD2 : a ^ 2 * ‖Dcov U A η ν μ x‖ ≤ 2 * ρ)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hρs : ρ ≤ 1 / 512) :
    hs (((plaq (move U A η) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)) ≤
        ‖((plaq (move U A η) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ∧
      ‖((plaq (move U A η) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat)‖ ≤ 10 * ρ * (η / a) ^ 2 := by
  have hN0 : 0 < N := hN
  have ha0 : 0 < a := lt_of_lt_of_le hη ha
  refine ⟨hs_le_opNorm hN0 _, ?_⟩
  have hη0 := hη.le
  have ht0 : 0 < η / a := div_pos hη ha0
  have ht1 : η / a ≤ 1 := (div_le_one ha0).2 ha
  have ht2 : (η / a) ^ 2 ≤ 1 := pow_le_one₀ ht0.le ht1
  have ht3 : (η / a) ^ 3 ≤ (η / a) ^ 2 := pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have hsN0 : 0 ≤ Real.sqrt N * α₀ := mul_nonneg (Real.sqrt_nonneg _) hα₀
  have htρ0 : 0 ≤ η / a * ρ := mul_nonneg ht0.le hρ
  have ht2ρ0 : 0 ≤ (η / a) ^ 2 * ρ := mul_nonneg (sq_nonneg _) hρ
  -- the unit conversions `η‖Y‖ ≤ tρ` and `η²‖Y‖ ≤ 2t²ρ`
  have nA : ∀ Y : Mat, a * ‖Y‖ ≤ ρ → η * ‖Y‖ ≤ η / a * ρ := fun Y hY => by
    have e : η * ‖Y‖ = η / a * (a * ‖Y‖) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hY ht0.le
  have nD : ∀ Y : Mat, a ^ 2 * ‖Y‖ ≤ 2 * ρ → η * (η * ‖Y‖) ≤ 2 * ((η / a) ^ 2 * ρ) := fun Y hY => by
    have e : η * (η * ‖Y‖) = (η / a) ^ 2 * (a ^ 2 * ‖Y‖) := by field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hY (sq_nonneg (η / a))
    linarith only [this]
  -- the plaquette: `‖P − id‖ ≤ √Nα₀t² ≤ 1/512`, `‖Ad_P Z‖ ≤ (1 + 4/512)‖Z‖`, `‖P‖ ≤ 2`
  have nP : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * α₀ * (η / a) ^ 2 := by
    calc ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ Real.sqrt N * hs (((plaq U μ ν x : GLN) : Mat) - 1) :=
          opNorm_le_sqrt_mul_hs _
      _ ≤ Real.sqrt N * (α₀ * (η / a) ^ 2) := mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
      _ = Real.sqrt N * α₀ * (η / a) ^ 2 := by ring
  have nP' : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_left ht2 hsN0
    linarith only [nP, this, hsm]
  have hAdP : ∀ Z : Mat, ‖Ad (plaq U μ ν x) Z‖ ≤ (1 + 4 / 512) * ‖Z‖ := fun Z => by
    have h1 := norm_Ad_P_sub_le (plaq U μ ν x) Z (by linarith only [nP'])
    have h2 := norm_le_insert' (Ad (plaq U μ ν x) Z) Z
    have h3 := mul_le_mul_of_nonneg_right nP' (norm_nonneg Z)
    linarith only [h1, h2, h3]
  have hPn : ‖((plaq U μ ν x : GLN) : Mat)‖ ≤ 2 := by
    have h1 := norm_le_insert' ((plaq U μ ν x : GLN) : Mat) 1
    have h2 : ‖(1 : Mat)‖ ≤ 1 := _root_.CoreLean.opNorm_one_le
    linarith only [h1, h2, nP']
  -- the four exponents of `eq:moved-plaquette`: `‖a₀𝖺‖ + ‖a₀𝖻‖ + ‖a₀𝖼‖ + ‖a₀𝖽‖ ≤ 8tρ`
  have hT : (([Complex.I • ((η : ℂ) • A μ x), Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x * U ν x) (A μ (x + unit n ν)))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x) (A ν x)))]).map norm).sum ≤ 8 * (η / a * ρ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg,
      norm_I_eta η hη0, Ad_mul]
    have na := nA _ hA1
    have nb := mul_le_mul_of_nonneg_left (hAd1 (A ν (x + unit n μ))) hη0
    have nb' := nA _ hA2
    have nc1 := mul_le_mul_of_nonneg_left (hAdP (Ad (U ν x) (A μ (x + unit n ν)))) hη0
    have nc2 := mul_le_mul_of_nonneg_left (hAd4 (A μ (x + unit n ν))) hη0
    have nc3 := nA _ hA3
    have nd1 := mul_le_mul_of_nonneg_left (hAdP (A ν x)) hη0
    have nd2 := nA _ hA4
    linarith only [na, nb, nb', nc1, nc2, nc3, nd1, nd2, htρ0]
  have htρ : η / a * ρ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_right ht1 hρ
    linarith only [this, hρs]
  obtain ⟨hE, -⟩ := prod_exp_small _ hT (by linarith only [htρ])
  have hsumX : ([Complex.I • ((η : ℂ) • A μ x), Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x * U ν x) (A μ (x + unit n ν)))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x) (A ν x)))]).sum = Complex.I • ((η : ℂ) •
      (A μ x + Ad (U μ x) (A ν (x + unit n μ)) - Ad (plaq U μ ν x * U ν x) (A μ (x + unit n ν)) -
        Ad (plaq U μ ν x) (A ν x))) := by
    simp only [List.sum_cons, List.sum_nil, add_zero, smul_sub, smul_add]
    abel
  rw [hsumX, sum_identity U A hη.ne'] at hE
  -- the first-order part: `η‖S‖ ≤ 4t²ρ + 12√Nα₀t³ρ`
  have hS : η * ‖(η : ℂ) • (Dcov U A η μ ν x - Dcov U A η ν μ x) +
      ((Ad (U ν x) (A μ (x + unit n ν)) + A ν x) -
        Ad (plaq U μ ν x) (Ad (U ν x) (A μ (x + unit n ν)) + A ν x))‖ ≤
      4 * ((η / a) ^ 2 * ρ) + 12 * (Real.sqrt N * α₀) * (η / a) ^ 3 * ρ := by
    have nZ0 : ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖ ≤ ‖Ad (U ν x) (A μ (x + unit n ν))‖ + ‖A ν x‖ :=
      norm_add_le _ _
    have nZ1 := mul_le_mul_of_nonneg_left (hAd4 (A μ (x + unit n ν))) hη0
    have nZ2 := mul_le_mul_of_nonneg_left nZ0 hη0
    have nZ : η * ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖ ≤ 3 * (η / a * ρ) := by
      linarith only [nZ1, nZ2, nA _ hA3, nA _ hA4]
    have h2 : ‖(η : ℂ) • (Dcov U A η μ ν x - Dcov U A η ν μ x)‖ ≤
        η * ‖Dcov U A η μ ν x‖ + η * ‖Dcov U A η ν μ x‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη0, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hη0
    have h3 : ‖(Ad (U ν x) (A μ (x + unit n ν)) + A ν x) -
        Ad (plaq U μ ν x) (Ad (U ν x) (A μ (x + unit n ν)) + A ν x)‖ ≤
        4 * ‖((plaq U μ ν x : GLN) : Mat) - 1‖ * ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖ := by
      rw [norm_sub_rev]; exact norm_Ad_P_sub_le _ _ (by linarith only [nP'])
    have h1 := norm_add_le ((η : ℂ) • (Dcov U A η μ ν x - Dcov U A η ν μ x))
      ((Ad (U ν x) (A μ (x + unit n ν)) + A ν x) - Ad (plaq U μ ν x) (Ad (U ν x) (A μ (x + unit n ν)) + A ν x))
    have h4 : ‖((plaq U μ ν x : GLN) : Mat) - 1‖ * (η * ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖) ≤
        (Real.sqrt N * α₀ * (η / a) ^ 2) * (3 * (η / a * ρ)) :=
      mul_le_mul nP nZ (by positivity) (by positivity)
    have h7 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hη0
    have e8 : (Real.sqrt N * α₀ * (η / a) ^ 2) * (3 * (η / a * ρ)) =
        3 * (Real.sqrt N * α₀) * (η / a) ^ 3 * ρ := by ring
    have e9 : η * (η * ‖Dcov U A η μ ν x‖ + η * ‖Dcov U A η ν μ x‖ +
        4 * ‖((plaq U μ ν x : GLN) : Mat) - 1‖ * ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖) =
        η * (η * ‖Dcov U A η μ ν x‖) + η * (η * ‖Dcov U A η ν μ x‖) +
        4 * (‖((plaq U μ ν x : GLN) : Mat) - 1‖ * (η * ‖Ad (U ν x) (A μ (x + unit n ν)) + A ν x‖)) := by ring
    linarith only [h4, nD _ hD1, nD _ hD2, h7, e8, e9]
  have hmove : ((plaq (move U A η) μ ν x : GLN) : Mat) =
      ([Complex.I • ((η : ℂ) • A μ x), Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
        -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x * U ν x) (A μ (x + unit n ν)))),
        -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x) (A ν x)))].map exp).prod * ((plaq U μ ν x : GLN) : Mat) := by
    rw [moved_identity]
    simp only [Units.val_mul, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Matrix.mul_assoc]
  generalize ([Complex.I • ((η : ℂ) • A μ x), Complex.I • ((η : ℂ) • Ad (U μ x) (A ν (x + unit n μ))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x * U ν x) (A μ (x + unit n ν)))),
      -(Complex.I • ((η : ℂ) • Ad (plaq U μ ν x) (A ν x)))].map exp).prod = E at hE hmove
  generalize (η : ℂ) • (Dcov U A η μ ν x - Dcov U A η ν μ x) +
      ((Ad (U ν x) (A μ (x + unit n ν)) + A ν x) -
        Ad (plaq U μ ν x) (Ad (U ν x) (A μ (x + unit n ν)) + A ν x)) = S at hE hS
  -- `‖E − id‖ ≤ (8tρ)² + η‖S‖ ≤ 5ρt²`
  have hES : ‖E - 1‖ ≤ 5 * ((η / a) ^ 2 * ρ) := by
    have e : E - 1 = (E - 1 - Complex.I • ((η : ℂ) • S)) + Complex.I • ((η : ℂ) • S) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_I_eta η hη0]
    have k1 : (8 * (η / a * ρ)) ^ 2 = 64 * ρ * ((η / a) ^ 2 * ρ) := by ring
    have k2 := mul_le_mul hsm (mul_le_mul_of_nonneg_right ht3 hρ) (by positivity) (by norm_num)
    have k3 := mul_le_mul_of_nonneg_right hρs ht2ρ0
    have e4 : (Real.sqrt N * α₀) * (η / a) ^ 3 * ρ = (Real.sqrt N * α₀) * ((η / a) ^ 3 * ρ) := by ring
    linarith only [hE, hS, k1, k2, k3, e4, ht2ρ0]
  have hdiff : ((plaq (move U A η) μ ν x : GLN) : Mat) - ((plaq U μ ν x : GLN) : Mat) =
      (E - 1) * ((plaq U μ ν x : GLN) : Mat) := by
    rw [hmove, Matrix.sub_mul, Matrix.one_mul]
  rw [hdiff]
  have h5 := mul_le_mul hES hPn (norm_nonneg _) (by positivity)
  have e6 : 10 * ρ * (η / a) ^ 2 = 5 * ((η / a) ^ 2 * ρ) * 2 := by ring
  rw [e6]
  exact (norm_mul_le _ _).trans h5

end MovedPlaquette
end CoreLean

end
