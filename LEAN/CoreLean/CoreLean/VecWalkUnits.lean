/-
`lem:vector-commutator`(iii) of BALABAN_CORE.tex: the statements (i)–(iv) of `lem:walk-units` for `F = h_□G_□h_□` on `1`-forms
("the identities and the commutator are applied to the components; and a `1`-form supported in a block is one whose
components are. So the proof applies word for word"). The proof of `lem:walk-units` is carried out for `1`-forms:

* the identities on the components, on the fine model (`Dd` either kind, `HL h` the multiplication by `h` on the components):
  `vec_DF` (`𝒟(F λ)_ν = h^𝒟𝒟v_ν + (∂_𝒟h)v_ν`, `v = G_□(hλ)`), `vec_FD` (`F𝒟λ = hG_□𝒟(hλ) - hG_□μ`,
  `μ = (∂_𝒟h)T_𝒟λ`, by the second identity `eq:unit-leibniz` on each component), `vec_DFD` (`v = v₁ - v₂` for the source
  `h𝒟'λ`);
* the bounds, from the local bounds of `G_□` (`thm:propagators`(viii) for the local sequence, `lem:cube-small-field`(iii)) and the
  facts of `lem:walk-cube` as inputs, with the constants of the core: (i) `vec_units_i_DF` (`2C_hB`), `vec_units_i_FD`
  (`(1 + 2N_cC_hE_u)B`), `vec_units_i_Lap` (`(1 + 4C_h + 12C_hLE_u)B`); (ii) `vec_units_ii` (`1 + C_h + 5LE_u + 8C_hL²E_u`
  and `1 + C_h + 5LE_u + 16N_cC_h²L²E_u`); (iii) `vec_units_iii` (`8N_cC_hL + 3N_cC_h²L²`); (iv) `vec_units_iv`
  (`2C_h`, `4C_h`, `6N_cC_h²`); and `consts_le_Cn`: these constants are at most `C_n = 2¹⁰NN_cC_h²L⁶E_u`.
-/
module

public import CoreLean.WalkUnitsL2DFD
public import CoreLean.WalkVFacG3

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The identities on the components -/

/-- **`𝒟(Fλ)_ν = h^𝒟𝒟v_ν + (∂_𝒟h)v_ν`**, `v = G(hλ)`. -/
theorem vec_DF (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (G : Module.End ℂ (Fin 4 → Site n → Mat))
    (l : Fin 4 → Site n → Mat) (ν : Fin 4) (x : Site n) :
    Dd b U κ ((HL h (G (HL h l))) ν) x =
      ((h (x + sh b κ) : ℝ) : ℂ) • Dd b U κ (G (HL h l) ν) x + ((h (x + sh b κ) - h x : ℝ) : ℂ) • G (HL h l) ν x :=
  Dd_hmul b U κ h (G (HL h l) ν) x

/-- **`F𝒟λ = hG𝒟(hλ) - hGμ`**, `μ = (∂_𝒟h)T_𝒟λ`, on the components. -/
theorem vec_FD (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (G : Module.End ℂ (Fin 4 → Site n → Mat))
    (l : Fin 4 → Site n → Mat) :
    HL h (G (HL h (fun ν => Dd b U κ (l ν)))) =
      HL h (G (fun ν => Dd b U κ (hmul h (l ν)))) -
        HL h (G (fun ν => hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ (l ν)))) := by
  have e : HL h (fun ν => Dd b U κ (l ν)) =
      (fun ν => Dd b U κ (hmul h (l ν))) - (fun ν => hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ (l ν))) := by
    funext ν
    rw [HL_apply]
    beta_reduce
    rw [hmul_Dd]
    rfl
  rw [e, map_sub, map_sub]

/-- **`v = v₁ - v₂`** for the source `h𝒟'λ`: `G(h𝒟'λ) = G𝒟'(hλ) - Gμ'`. -/
theorem vec_DFD (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (G : Module.End ℂ (Fin 4 → Site n → Mat))
    (l : Fin 4 → Site n → Mat) :
    G (HL h (fun ν => Dd b U κ (l ν))) =
      G (fun ν => Dd b U κ (hmul h (l ν))) - G (fun ν => hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ (l ν))) := by
  have e : HL h (fun ν => Dd b U κ (l ν)) =
      (fun ν => Dd b U κ (hmul h (l ν))) - (fun ν => hmul (fun x => h (x + sh b κ) - h x) (Tsh b U κ (l ν))) := by
    funext ν
    rw [HL_apply]
    beta_reduce
    rw [hmul_Dd]
    rfl
  rw [e, map_sub]

/-! ### The bounds -/

/-- **(i), `𝒟Fλ`**: `B(a + m_ha²)qΛ ≤ 2C_hBaqΛ`. -/
theorem vec_units_i_DF {hD dh m a Ch B q Λ nDv nv t : ℝ} (hhD : |hD| ≤ 1) (hdh : |dh| ≤ m) (hma : m * a ≤ Ch)
    (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B) (hqΛ : 0 ≤ q * Λ)
    (hDv : nDv ≤ B * a * (q * Λ)) (hv : nv ≤ B * a ^ 2 * (q * Λ)) (ht : t ≤ |hD| * nDv + |dh| * nv)
    (hnDv : 0 ≤ nDv) (hnv : 0 ≤ nv) :
    t ≤ 2 * Ch * B * a * (q * Λ) := by
  have h1 : |hD| * nDv ≤ B * a * (q * Λ) := by nlinarith [abs_nonneg hD]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hdh
  have h2 : |dh| * nv ≤ m * (B * a ^ 2 * (q * Λ)) := mul_le_mul hdh hv hnv hm0
  have h3 : m * (B * a ^ 2 * (q * Λ)) ≤ Ch * (B * a * (q * Λ)) := by
    have : 0 ≤ B * a * (q * Λ) := by positivity
    have e : m * (B * a ^ 2 * (q * Λ)) = (m * a) * (B * a * (q * Λ)) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hma this
  have : 0 ≤ B * a * (q * Λ) := by positivity
  nlinarith

/-- **(i), `F𝒟λ`**: `BaqΛ + 2N_cBm_ha²E_uqΛ ≤ (1 + 2N_cC_hE_u)BaqΛ`. -/
theorem vec_units_i_FD {m a Ch B q Λ Nc Eu t1 t2 : ℝ} (hma : m * a ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B) (hqΛ : 0 ≤ q * Λ)
    (hNc : 0 ≤ Nc) (hEu : 0 ≤ Eu)
    (h1 : t1 ≤ B * a * (q * Λ)) (h2 : t2 ≤ 2 * Nc * B * m * a ^ 2 * Eu * (q * Λ)) :
    t1 + t2 ≤ (1 + 2 * Nc * Ch * Eu) * B * a * (q * Λ) := by
  have e : 2 * Nc * B * m * a ^ 2 * Eu * (q * Λ) = 2 * Nc * Eu * (m * a) * (B * a * (q * Λ)) := by ring
  have : 2 * Nc * Eu * (m * a) * (B * a * (q * Λ)) ≤ 2 * Nc * Eu * Ch * (B * a * (q * Λ)) := by
    have : 0 ≤ 2 * Nc * Eu := by positivity
    have h0 : 0 ≤ B * a * (q * Λ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hma this]
  nlinarith

/-- **(i), `Δ_𝐔Fλ`**: `BqΛ + (12m_hLaE_u + 4C_h(Ma_j)^{-2}a²)BqΛ ≤ (1 + 4C_h + 12C_hLE_u)BqΛ`. -/
theorem vec_units_i_Lap {m a Ch B q Λ L Eu Mi t1 t2 : ℝ} (hma : m * a ≤ Ch) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hqΛ : 0 ≤ q * Λ) (hL : 0 ≤ L) (hEu : 0 ≤ Eu) (hCh : 0 ≤ Ch) (hMi : Mi * a ^ 2 ≤ 1) (hMi0 : 0 ≤ Mi)
    (h1 : t1 ≤ B * (q * Λ)) (h2 : t2 ≤ (12 * m * L * a * Eu + 4 * Ch * Mi * a ^ 2) * B * (q * Λ)) :
    t1 + t2 ≤ (1 + 4 * Ch + 12 * Ch * L * Eu) * B * (q * Λ) := by
  have hX : 0 ≤ B * (q * Λ) := by positivity
  have e1 : 12 * m * L * a * Eu ≤ 12 * Ch * L * Eu := by
    have : 0 ≤ 12 * L * Eu := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hma this]
  have e2 : 4 * Ch * Mi * a ^ 2 ≤ 4 * Ch := by nlinarith
  have := mul_le_mul_of_nonneg_right (add_le_add e1 e2) hX
  nlinarith

/-- **(ii)**: the two Hölder parts, `|f₁| ≤ ((1 + C_h)B(β₀) + 5LE_uB)a|ζ|qΛ` and `|f₂| ≤ 4|ζ|t`,
`t = 2C_hL²E_uBaqΛ`, give `(1 + C_h + 5LE_u + 8C_hL²E_u)B_e(β₀)a|ζ|qΛ`, `B_e = B + B(β₀)`. -/
theorem vec_units_ii {Ch B Bβ L Eu a ζ q Λ f1 f2 : ℝ} (hCh : 0 ≤ Ch) (hB : 0 ≤ B) (hBβ : 0 ≤ Bβ) (hL : 0 ≤ L)
    (hEu : 0 ≤ Eu) (hX : 0 ≤ a * ζ * (q * Λ))
    (h1 : f1 ≤ ((1 + Ch) * Bβ + 5 * L * Eu * B) * (a * ζ * (q * Λ)))
    (h2 : f2 ≤ 4 * (2 * Ch * L ^ 2 * Eu * B) * (a * ζ * (q * Λ))) :
    f1 + f2 ≤ (1 + Ch + 5 * L * Eu + 8 * Ch * L ^ 2 * Eu) * (B + Bβ) * (a * ζ * (q * Λ)) := by
  have hk : ((1 + Ch) * Bβ + 5 * L * Eu * B) + 4 * (2 * Ch * L ^ 2 * Eu * B) ≤
      (1 + Ch + 5 * L * Eu + 8 * Ch * L ^ 2 * Eu) * (B + Bβ) := by
    nlinarith [mul_nonneg (mul_nonneg hL hEu) hBβ, mul_nonneg (mul_nonneg (mul_nonneg hCh (sq_nonneg L)) hEu) hBβ,
      mul_nonneg hCh hB, mul_nonneg hB (by norm_num : (0:ℝ) ≤ 1)]
  nlinarith [mul_le_mul_of_nonneg_right hk hX]

/-- **(iii)**: `‖𝒟v‖ ≤ 8N_cC_hLE_uB'qΛ_ε`, `‖v‖ ≤ 3N_cC_hL²E_uBaqΛ`, `|h^𝒟| ≤ 1`, `|∂h| ≤ m_h`, `m_ha ≤ C_h`:
`‖𝒟F𝒟'λ‖ ≤ (8N_cC_hL + 3N_cC_h²L²)E_uB'qΛ_ε` (with `B ≤ B'`, `Λ ≤ Λ_ε`). -/
theorem vec_units_iii {Nc Ch L Eu B B' a m q Λ Λε nDv nv t hD dh : ℝ} (hNc : 0 ≤ Nc) (hCh : 0 ≤ Ch) (hL : 0 ≤ L)
    (hEu : 0 ≤ Eu) (hB : 0 ≤ B) (hBB : B ≤ B') (ha : 0 ≤ a) (hq : 0 ≤ q) (hΛ : 0 ≤ Λ) (hΛε : Λ ≤ Λε)
    (hma : m * a ≤ Ch) (hhD : |hD| ≤ 1) (hdh : |dh| ≤ m)
    (hDv : nDv ≤ 8 * Nc * Ch * L * Eu * B' * q * Λε) (hv : nv ≤ 3 * Nc * Ch * L ^ 2 * Eu * B * a * q * Λ)
    (hnDv : 0 ≤ nDv) (hnv : 0 ≤ nv) (ht : t ≤ |hD| * nDv + |dh| * nv) :
    t ≤ (8 * Nc * Ch * L + 3 * Nc * Ch ^ 2 * L ^ 2) * Eu * B' * q * Λε := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hdh
  have h1 : |hD| * nDv ≤ 8 * Nc * Ch * L * Eu * B' * q * Λε := by nlinarith [abs_nonneg hD]
  have h2 : |dh| * nv ≤ m * (3 * Nc * Ch * L ^ 2 * Eu * B * a * q * Λ) := mul_le_mul hdh hv hnv hm0
  have h3 : m * (3 * Nc * Ch * L ^ 2 * Eu * B * a * q * Λ) ≤ 3 * Nc * Ch ^ 2 * L ^ 2 * Eu * B' * q * Λε := by
    have e : m * (3 * Nc * Ch * L ^ 2 * Eu * B * a * q * Λ) = (m * a) * (3 * Nc * Ch * L ^ 2 * Eu * B * q * Λ) := by ring
    rw [e]
    have h0 : 0 ≤ 3 * Nc * Ch * L ^ 2 * Eu * B * q * Λ := by positivity
    have a1 : (m * a) * (3 * Nc * Ch * L ^ 2 * Eu * B * q * Λ) ≤ Ch * (3 * Nc * Ch * L ^ 2 * Eu * B * q * Λ) :=
      mul_le_mul_of_nonneg_right hma h0
    have a2 : Ch * (3 * Nc * Ch * L ^ 2 * Eu * B * q * Λ) ≤ 3 * Nc * Ch ^ 2 * L ^ 2 * Eu * B' * q * Λε := by
      have hk : 0 ≤ 3 * Nc * Ch ^ 2 * L ^ 2 * Eu * q := by positivity
      have : B * Λ ≤ B' * Λε := mul_le_mul hBB hΛε hΛ (hB.trans hBB)
      nlinarith [mul_le_mul_of_nonneg_left this hk]
    linarith
  nlinarith

/-- **(iv)**: `‖g𝒟Fλ‖₂ ≤ (a + m_ha²)B‖g‖qΛ₂ ≤ 2C_hBa‖g‖qΛ₂`, `‖g𝒟𝒟'Fλ‖₂ ≤ (1 + 2m_ha + C_h(Ma_j)^{-2}a²)B‖g‖qΛ₂
≤ 4C_hB‖g‖qΛ₂`. -/
theorem vec_units_iv {m a Ch B g q Λ Mi t1 t2 : ℝ} (hma : m * a ≤ Ch) (hCh : 1 ≤ Ch) (ha : 0 ≤ a) (hX : 0 ≤ B * g * q * Λ)
    (hMi : Mi * a ^ 2 ≤ 1) (hm : 0 ≤ m)
    (h1 : t1 ≤ (a + m * a ^ 2) * (B * g * q * Λ)) (h2 : t2 ≤ (1 + 2 * m * a + Ch * Mi * a ^ 2) * (B * g * q * Λ)) :
    t1 ≤ 2 * Ch * a * (B * g * q * Λ) ∧ t2 ≤ 4 * Ch * (B * g * q * Λ) := by
  constructor
  · have : a + m * a ^ 2 ≤ 2 * Ch * a := by nlinarith [mul_le_mul_of_nonneg_right hma ha]
    nlinarith [mul_le_mul_of_nonneg_right this hX]
  · have : 1 + 2 * m * a + Ch * Mi * a ^ 2 ≤ 4 * Ch := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this hX]

/-- **The constants are at most `C_n = 2¹⁰NN_cC_h²L⁶E_u`** (for `N, N_c, C_h, L, E_u ≥ 1`). -/
theorem consts_le_Cn {Nn Nc Ch L Eu : ℝ} (hN : 1 ≤ Nn) (hNc : 1 ≤ Nc) (hCh : 1 ≤ Ch) (hL : 1 ≤ L) (hEu : 1 ≤ Eu) :
    let Cn := 2 ^ 10 * Nn * Nc * Ch ^ 2 * L ^ 6 * Eu
    2 * Ch ≤ Cn ∧ 1 + 2 * Nc * Ch * Eu ≤ Cn ∧ 1 + 4 * Ch + 12 * Ch * L * Eu ≤ Cn ∧
      1 + Ch + 5 * L * Eu + 8 * Ch * L ^ 2 * Eu ≤ Cn ∧ 1 + Ch + 5 * L * Eu + 16 * Nc * Ch ^ 2 * L ^ 2 * Eu ≤ Cn ∧
      8 * Nc * Ch * L + 3 * Nc * Ch ^ 2 * L ^ 2 ≤ Cn ∧ 4 * Ch ≤ Cn ∧ 6 * Nc * Ch ^ 2 ≤ Cn := by
  intro Cn
  -- each monomial `N^αN_c^βC_h^γL^δE_u^ε` with exponents within those of `C_n` is at most `C_n/2¹⁰`
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL6 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL (by norm_num)
  have hL1 : L ≤ L ^ 2 := by nlinarith
  have hC2 : Ch ≤ Ch ^ 2 := by nlinarith
  have hP : 1 ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have a1 : 1 ≤ Nn * Nc := by nlinarith
    have a2 : 1 ≤ Ch ^ 2 := by nlinarith
    have a3 : 1 ≤ L ^ 6 := le_trans hL2 hL6
    have : 1 ≤ Nn * Nc * Ch ^ 2 := by nlinarith
    have : 1 ≤ Nn * Nc * Ch ^ 2 * L ^ 6 := by nlinarith
    nlinarith
  -- the monomials
  have m1 : Ch ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Ch * 1 ≤ Ch * (Nn * Nc * Ch * L ^ 6 * Eu) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h3 : 1 ≤ Nn * Nc * Ch := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hNc) hCh
      have h4 : 1 ≤ Nn * Nc * Ch * L ^ 6 := one_le_mul_of_one_le_of_one_le h3 (le_trans hL2 hL6)
      exact one_le_mul_of_one_le_of_one_le h4 hEu
    nlinarith
  have m2 : Nc * Ch * Eu ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Nc * Ch * Eu * 1 ≤ Nc * Ch * Eu * (Nn * Ch * L ^ 6) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 ≤ Nn * Ch := by nlinarith
      nlinarith [le_trans hL2 hL6]
    nlinarith
  have m3 : Ch * L * Eu ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Ch * L * Eu * 1 ≤ Ch * L * Eu * (Nn * Nc * Ch * L ^ 5) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 ≤ L ^ 5 := one_le_pow₀ hL
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hNc) hCh) this
    have e : Ch * L * Eu * (Nn * Nc * Ch * L ^ 5) = Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by ring
    linarith
  have m4 : L * Eu ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by nlinarith
  have m5 : Ch * L ^ 2 * Eu ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Ch * L ^ 2 * Eu * 1 ≤ Ch * L ^ 2 * Eu * (Nn * Nc * Ch * L ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 ≤ L ^ 4 := one_le_pow₀ hL
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hNc) hCh) this
    have e : Ch * L ^ 2 * Eu * (Nn * Nc * Ch * L ^ 4) = Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by ring
    linarith
  have m6 : Nc * Ch ^ 2 * L ^ 2 * Eu ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Nc * Ch ^ 2 * L ^ 2 * Eu * 1 ≤ Nc * Ch ^ 2 * L ^ 2 * Eu * (Nn * L ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 ≤ L ^ 4 := one_le_pow₀ hL
      nlinarith
    have e : Nc * Ch ^ 2 * L ^ 2 * Eu * (Nn * L ^ 4) = Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by ring
    linarith
  have m7 : Nc * Ch * L ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Nc * Ch * L ≤ Nc * Ch * L * Eu := by nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ Nc) (by linarith : (0:ℝ) ≤ Ch)) (by linarith : (0:ℝ) ≤ L)]
    have : Nc * Ch * L * Eu * 1 ≤ Nc * Ch * L * Eu * (Nn * Ch * L ^ 5) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hCh) (one_le_pow₀ hL)
    have e : Nc * Ch * L * Eu * (Nn * Ch * L ^ 5) = Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by ring
    linarith
  have m8 : Nc * Ch ^ 2 * L ^ 2 ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Nc * Ch ^ 2 * L ^ 2 ≤ Nc * Ch ^ 2 * L ^ 2 * Eu := by
      have : 0 ≤ Nc * Ch ^ 2 * L ^ 2 := by positivity
      nlinarith
    linarith
  have m9 : Nc * Ch ^ 2 ≤ Nn * Nc * Ch ^ 2 * L ^ 6 * Eu := by
    have : Nc * Ch ^ 2 ≤ Nc * Ch ^ 2 * L ^ 2 := by
      have : 0 ≤ Nc * Ch ^ 2 := by positivity
      nlinarith
    linarith
  have hCn : Cn = 2 ^ 10 * (Nn * Nc * Ch ^ 2 * L ^ 6 * Eu) := by simp only [Cn]; ring
  rw [hCn]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end WalkLocal
end CoreLean

end
