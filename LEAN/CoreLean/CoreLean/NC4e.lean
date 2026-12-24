module

public import CoreLean.NC4d

@[expose] public section

/-! # `lem:near-cancellation`, Step 4 (part 5): the transformed data at the bonds of `Q`

Proof of `lem:near-cancellation`, Step 4: "Then `B̂ = B − dλ + N` with `N(c) ≔ 𝗋(λ(c₋), B(c), λ(c₊))`. [...] Let `c` be
a bond of `Q` of the direction `ν`, `n ≔ n_x(c)`, `Y₀ ≔ Y_ν`, `L_n ≔ λ(c₋) = Σ_κn_κY_κ`, so that `λ(c₊) = L_n + Y₀`
[...] `Δ(c) ≔ B(c) − Y₀` [...] `‖L_n‖ ≤ 32Rhα ≤ 2^{−7}` [...] we obtain, at the bonds of `Q`,
`N(c) = 𝗽_x(n, ν) + ρ(c)`, `‖ρ(c)‖ ≤ C(1 + |n|₁)³h^{3+β}α²` [...] Also `‖N(c)‖ ≤ C(1 + |n|₁)²h²α²`."

At a bond `c = ⟨x + n, x + n + e_ν⟩` of `Q`, `x ∈ Q₂`: `λ(x + m) = L_m` (`lamB_shift`), `|n|₁ ≤ 20R` (`n1_le`), and
`N(c) ≔ T_vB(c) − B(c) + dλ(c) = Φ(L_n, Δ(c))` with `Φ` of NC4b, `Y₀ = Y_ν` (`N_eq_Phi`). With `‖L_n‖ ≤ |n|₁hα`,
`‖ℓ_n‖ ≤ |n|₁h²α`, `‖Δ‖ ≤ |n|₁h²α`, `‖Δ − ℓ‖ ≤ |n|₁²h^{2+β}α` (NC4a) and `h³ ≤ h^{2+β}` (`β ≤ 1`, `h ≤ 1`),
`phi_expansion` and `poly_eq` give `‖N(c) − 𝗽_x(n)‖ ≤ 2^{24}(1 + |n|₁)³h·h^{2+β}α²` (`N_poly`), with
`𝗽_x(n) = Σ_κn_κa_κ + Σ_{κ,κ'}n_κn_κ'A_{κκ'}`, `‖a_κ‖ ≤ 2^{12}h²α²`, `‖A_{κκ'}‖ ≤ 2^{18}h²α²` (`coeff_bounds`); and
`‖N(c)‖ ≤ 3072(1 + |n|₁)²h²α²` (`N_norm`, `Phi_zero_bound`, `Phi_lip`).
* `lamB_shift`, `n1_le`, `N_eq_Phi`, `bond_xe_inCube`, `Lsum_norm`, `h_cube_le`, `coeff_bounds`, `N_poly`, `N_norm`. -/

open Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- `λ(x + m) = L_m = Σ_κm_κY_κ`. -/
theorem lamB_shift (B : V hG Ed) (x m : Z4) :
    ((lamB Γ B x (lpt (x + m)) : gc hG) : Mat) = Lsum (fun κ => Bz Γ B x κ) m := by
  rw [lamB_coe]
  unfold Lsum
  refine Finset.sum_congr rfl fun κ _ => ?_
  simp

/-- **`|n|₁ ≤ 20R`** for the bonds of `Q` and `x ∈ Q₂`. -/
theorem n1_le {x n : Z4} {ν : Fin 4} (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) :
    n1 n ≤ 20 * R := by
  have h : ∀ k, |(n k : ℝ)| ≤ 5 * R := fun k => by
    have h1 := hx k
    have h2 := hn.1 k
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1, h2]
  calc n1 n = ∑ k, |(n k : ℝ)| := rfl
    _ ≤ ∑ _k : Fin 4, 5 * R := Finset.sum_le_sum fun k _ => h k
    _ = 20 * R := by simp; ring

/-- **`N(c) = Φ(L_n, Δ(c))`**. -/
theorem N_eq_Phi (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (hha : 0 ≤ h * α)
    (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x n : Z4} {ν : Fin 4} (hx : lpt x ∈ cube q R)
    (hn : InCube q (4 * R) (x + n, ν)) :
    ((gaugeMap Γ (lamB Γ B x) B (Γ.bond ⟨(x + n, ν), hn⟩) : gc hG) : Mat) -
        (B (Γ.bond ⟨(x + n, ν), hn⟩) : Mat) + (dl Γ (lamB Γ B x) (Γ.bond ⟨(x + n, ν), hn⟩) : Mat) =
      Phi (Bz Γ B x ν) (Lsum (fun κ => Bz Γ B x κ) n) (Bz Γ B (x + n) ν - Bz Γ B x ν) := by
  have hS := (hatB_norm Γ hR hB hha hsmall hx (Γ.bond ⟨(x + n, ν), hn⟩)).1
  rw [gaugeMap_coe Γ _ B _ hS]
  have hsrc : Γ.src (Γ.bond ⟨(x + n, ν), hn⟩) = lpt (x + n) := Γ.src_bond _
  have htgt : Γ.tgt (Γ.bond ⟨(x + n, ν), hn⟩) = lpt (x + (n + ev ν)) :=
    (Γ.tgt_bond _).trans (congrArg lpt (add_assoc _ _ _))
  have hBc : (B (Γ.bond ⟨(x + n, ν), hn⟩) : Mat) = Bz Γ B (x + n) ν := by
    classical
    unfold Bz; rw [dite_eq_left_of_eq_true (eq_true hn)]
  have hsum : Lsum (fun κ => Bz Γ B x κ) (n + ev ν) = Lsum (fun κ => Bz Γ B x κ) n + Bz Γ B x ν := by
    unfold Lsum
    have e : ∀ κ, (((n + ev ν) κ : ℤ) : ℂ) • Bz Γ B x κ =
        ((n κ : ℤ) : ℂ) • Bz Γ B x κ + (if κ = ν then Bz Γ B x κ else 0) := fun κ => by
      rw [Pi.add_apply, ev_apply]
      split_ifs with h
      · push_cast; rw [add_smul, one_smul]
      · push_cast; rw [add_zero, add_zero]
    rw [Finset.sum_congr rfl fun κ _ => e κ, Finset.sum_add_distrib]
    congr 1
    simp
  simp only [dl, Submodule.coe_sub, hsrc, htgt, lamB_shift, hBc, hsum, Phi, rfun]
  rw [add_sub_cancel]
  abel


/-- The bond `⟨x + e_κ, x + e_κ + e_ν⟩` of a point `x ∈ Q₂` is a bond of `Q`. -/
theorem bond_xe_inCube (hR : 2 ≤ R) {x : Z4} (hx : lpt x ∈ cube q R) (κ ν : Fin 4) :
    InCube q (4 * R) (x + ev κ, ν) := by
  have hb : ∀ (w : Z4), (∀ i, |(w i : ℝ)| ≤ 2) → lpt (x + w) ∈ cube q (4 * R) := fun w hw i => by
    have h1 := hx i
    have h2 := hw i
    simp only [lpt_apply, Pi.add_apply, Int.cast_add] at h1 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith only [h1, h2, hR]
  have hev : ∀ (k : Fin 4) i, |((ev k) i : ℝ)| ≤ 1 := fun k i => by
    rw [ev_apply]; split_ifs <;> simp
  refine ⟨hb (ev κ) fun i => (hev κ i).trans (by norm_num), ?_⟩
  rw [add_assoc]
  refine hb (ev κ + ev ν) fun i => ?_
  rw [Pi.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (by linarith only [hev κ i, hev ν i])

/-- `‖L_m‖ ≤ |m|₁c` for `‖Y_κ‖ ≤ c`. -/
theorem Lsum_norm {Y : Fin 4 → Mat} {c : ℝ} (hY : ∀ κ, ‖Y κ‖ ≤ c) (m : Z4) :
    ‖Lsum Y m‖ ≤ n1 m * c := by
  unfold Lsum
  refine (norm_sum_le _ _).trans ?_
  rw [n1, Finset.sum_mul]
  refine Finset.sum_le_sum fun κ _ => ?_
  rw [norm_smul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hY κ) (abs_nonneg _)

/-- `h³ ≤ h^{2+β}` for `0 < h ≤ 1`, `β ≤ 1`. -/
theorem h_cube_le {h β : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hβ : β ≤ 1) : h ^ 3 ≤ h ^ (2 + β) := by
  have := Real.rpow_le_rpow_of_exponent_ge h0 h1 (show 2 + β ≤ (3 : ℝ) by linarith only [hβ])
  rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this

/-- **The coefficients of `𝗽_x`**: `‖a_κ‖ ≤ 2^{12}h²α²`, `‖A_{κκ'}‖ ≤ 2^{18}h²α²`. -/
theorem coeff_bounds (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x : Z4} (hx : lpt x ∈ cube q R) (ν : Fin 4) :
    (∀ κ, ‖fderiv ℂ (Rf (Bz Γ B x ν)) 0 (Bz Γ B x κ) + Gd (Bz Γ B x ν) 0 (Dk Γ B ν κ x)‖ ≤ 2 ^ 12 * (h ^ 2 * α ^ 2)) ∧
    ∀ κ κ', ‖coeffA1 (Bz Γ B x ν) (Bz Γ B x κ) (Bz Γ B x κ') + coeffA2 (Bz Γ B x ν) (Bz Γ B x κ) (Dk Γ B ν κ' x)‖ ≤
      2 ^ 18 * (h ^ 2 * α ^ 2) := by
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hY : ∀ κ, ‖Bz Γ B x κ‖ ≤ h * α := fun κ => hB.first x κ (bond_x_inCube hR hx κ)
  have hD : ∀ κ, ‖Dk Γ B ν κ x‖ ≤ h ^ 2 * α := fun κ =>
    hB.diff1 x ν κ (bond_x_inCube hR hx ν) (bond_xe_inCube hR hx κ ν)
  have hY0 : ‖Bz Γ B x ν‖ ≤ 1 / 1024 := (hY ν).trans (by nlinarith only [hsmall, hR, hha])
  have hh2 : h ^ 2 * α ≤ h * α := by
    have := mul_le_mul_of_nonneg_right h1 hha
    have e : h ^ 2 * α = h * (h * α) := by ring
    linarith only [this, e]
  refine ⟨fun κ => ?_, fun κ κ' => ?_⟩
  · refine (coeff_a_bound hY0 _ _).trans ?_
    have := mul_le_mul (hY ν) (add_le_add (hY κ) ((hD κ).trans hh2)) (by positivity) hha
    nlinarith only [this]
  · refine (coeff_A_bound hY0 _ _ _).trans ?_
    have e1 : (‖Bz Γ B x κ‖ + ‖Bz Γ B x κ'‖) ^ 2 ≤ (2 * (h * α)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hY κ, hY κ']) 2
    have e2 := mul_le_mul (hY ν) e1 (by positivity) hha
    have e3 := mul_le_mul (hD κ') (hY κ) (norm_nonneg _) (by positivity)
    have hα3 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0 hα1 (by norm_num)
    have hh3 : h ^ 3 ≤ h ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have k1 : h * α * (2 * (h * α)) ^ 2 ≤ 4 * (h ^ 2 * α ^ 2) := by
      have : h * α * (2 * (h * α)) ^ 2 = 4 * (h ^ 3 * α ^ 3) := by ring
      rw [this]
      have := mul_le_mul hh3 hα3 (by positivity) (by positivity)
      linarith only [this]
    have k2 : h ^ 2 * α * (h * α) ≤ h ^ 2 * α ^ 2 := by
      have : h ^ 2 * α * (h * α) = h ^ 3 * α ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hh3 (by positivity)
    nlinarith only [e2, e3, k1, k2]

/-- **`‖N(c) − 𝗽_x(n)‖ ≤ 2^{24}(1 + |n|₁)³h·h^{2+β}α²`** (see the module documentation). -/
theorem N_poly (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x n : Z4} {ν : Fin 4}
    (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) :
    ‖Phi (Bz Γ B x ν) (Lsum (fun κ => Bz Γ B x κ) n) (Bz Γ B (x + n) ν - Bz Γ B x ν) -
        (∑ κ, ((n κ : ℤ) : ℂ) • (fderiv ℂ (Rf (Bz Γ B x ν)) 0 (Bz Γ B x κ) + Gd (Bz Γ B x ν) 0 (Dk Γ B ν κ x)) +
          ∑ κ, ∑ κ', (((n κ : ℤ) : ℂ) * ((n κ' : ℤ) : ℂ)) •
            (coeffA1 (Bz Γ B x ν) (Bz Γ B x κ) (Bz Γ B x κ') + coeffA2 (Bz Γ B x ν) (Bz Γ B x κ) (Dk Γ B ν κ' x)))‖ ≤
      2 ^ 24 * (1 + n1 n) ^ 3 * (h * h ^ (2 + β) * α ^ 2) := by
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hY : ∀ κ, ‖Bz Γ B x κ‖ ≤ h * α := fun κ => hB.first x κ (bond_x_inCube hR hx κ)
  have hD : ∀ κ, ‖Dk Γ B ν κ x‖ ≤ h ^ 2 * α := fun κ =>
    hB.diff1 x ν κ (bond_x_inCube hR hx ν) (bond_xe_inCube hR hx κ ν)
  have hm0 : 0 ≤ n1 n := n1_nonneg n
  have hm := n1_le hx hn
  have hY0 : ‖Bz Γ B x ν‖ ≤ 1 / 1024 := (hY ν).trans (by nlinarith only [hsmall, hR, hha])
  have hL := Lsum_norm hY n
  have hl := Lsum_norm hD n
  have hLs : ‖Lsum (fun κ => Bz Γ B x κ) n‖ ≤ 1 / 128 := by
    refine hL.trans ?_
    have := mul_le_mul_of_nonneg_right hm hha
    nlinarith only [this, hsmall]
  have hΔ := delta_bound Γ hR hB hx hn
  have hΔs : ‖Bz Γ B (x + n) ν - Bz Γ B x ν‖ ≤ 1 / 2048 := by
    have h2 := hB.first (x + n) ν hn
    refine (norm_sub_le _ _).trans ?_
    nlinarith only [h2, hY ν, hsmall, hR, hha]
  have hβα : 0 ≤ h ^ (2 + β) * α := mul_nonneg (Real.rpow_nonneg h0.le _) hα0
  have hΔl : ‖Bz Γ B (x + n) ν - Bz Γ B x ν - Lsum (fun κ => Dk Γ B ν κ x) n‖ ≤ n1 n ^ 2 * (h ^ (2 + β) * α) :=
    delta_ell_bound Γ hR hB hx hn hβα
  have hexp := phi_expansion (Lsum (fun κ => Dk Γ B ν κ x) n) hY0 hLs hΔs
  rw [poly_eq hY0] at hexp
  refine hexp.trans ?_
  -- the four terms
  set m := n1 n with hmdef
  set P := h * h ^ (2 + β) * α ^ 2 with hPdef
  have hh3 := h_cube_le h0 h1 hβ1
  have hh4 : h ^ 4 ≤ h * h ^ (2 + β) := by
    have : h ^ 4 = h * h ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hh3 h0.le
  have hα2 : α ^ 3 ≤ α ^ 2 := pow_le_pow_of_le_one hα0 hα1 (by norm_num)
  have hα4 : α ^ 4 ≤ α ^ 2 := pow_le_pow_of_le_one hα0 hα1 (by norm_num)
  have hP0 : 0 ≤ P := by positivity
  have hm1 : 1 ≤ 1 + m := by linarith only [hm0]
  have hm2 : m ^ 2 ≤ (1 + m) ^ 3 := by nlinarith only [hm0]
  have hm3 : m ^ 3 ≤ (1 + m) ^ 3 := pow_le_pow_left₀ hm0 (by linarith only) 3
  have hm4 : (m + 1) * m ^ 2 ≤ (1 + m) ^ 3 := by nlinarith only [hm0]
  have t1 : ‖Bz Γ B (x + n) ν - Bz Γ B x ν‖ ^ 2 ≤ (1 + m) ^ 3 * P := by
    have a1 : ‖Bz Γ B (x + n) ν - Bz Γ B x ν‖ ^ 2 ≤ (m * (h ^ 2 * α)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hΔ 2
    have a2 : (m * (h ^ 2 * α)) ^ 2 = m ^ 2 * (h ^ 4 * α ^ 2) := by ring
    have a3 : h ^ 4 * α ^ 2 ≤ P := by rw [hPdef]; exact mul_le_mul_of_nonneg_right hh4 (by positivity)
    have a4 := mul_le_mul hm2 a3 (by positivity) (by positivity)
    linarith only [a1, a2, a4]
  have t2 : ‖Bz Γ B x ν‖ * (64 * ‖Lsum (fun κ => Bz Γ B x κ) n‖) ^ 3 ≤ 64 ^ 3 * ((1 + m) ^ 3 * P) := by
    have a1 : (64 * ‖Lsum (fun κ => Bz Γ B x κ) n‖) ^ 3 ≤ (64 * (m * (h * α))) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 3
    have a2 := mul_le_mul (hY ν) a1 (by positivity) hha
    have a3 : h * α * (64 * (m * (h * α))) ^ 3 = 64 ^ 3 * (m ^ 3 * (h ^ 4 * α ^ 4)) := by ring
    have a4 : h ^ 4 * α ^ 4 ≤ P := by
      rw [hPdef]; exact mul_le_mul hh4 hα4 (by positivity) (by positivity)
    have a5 := mul_le_mul hm3 a4 (by positivity) (by positivity)
    nlinarith only [a2, a3, a5]
  have t3 : ‖Lsum (fun κ => Dk Γ B ν κ x) n‖ * (64 * ‖Lsum (fun κ => Bz Γ B x κ) n‖) ^ 2 ≤
      64 ^ 2 * ((1 + m) ^ 3 * P) := by
    have a1 : (64 * ‖Lsum (fun κ => Bz Γ B x κ) n‖) ^ 2 ≤ (64 * (m * (h * α))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hL]) 2
    have a2 := mul_le_mul hl a1 (by positivity) (by positivity)
    have a3 : m * (h ^ 2 * α) * (64 * (m * (h * α))) ^ 2 = 64 ^ 2 * (m ^ 3 * (h ^ 4 * α ^ 3)) := by ring
    have a4 : h ^ 4 * α ^ 3 ≤ P := by
      rw [hPdef]; exact mul_le_mul hh4 hα2 (by positivity) (by positivity)
    have a5 := mul_le_mul hm3 a4 (by positivity) (by positivity)
    nlinarith only [a2, a3, a5]
  have t4 : (‖Lsum (fun κ => Bz Γ B x κ) n‖ + ‖Bz Γ B x ν‖) *
      ‖Bz Γ B (x + n) ν - Bz Γ B x ν - Lsum (fun κ => Dk Γ B ν κ x) n‖ ≤ (1 + m) ^ 3 * P := by
    have a1 : ‖Lsum (fun κ => Bz Γ B x κ) n‖ + ‖Bz Γ B x ν‖ ≤ (m + 1) * (h * α) := by
      linarith only [hL, hY ν]
    have a2 := mul_le_mul a1 hΔl (norm_nonneg _) (by positivity)
    have a3 : (m + 1) * (h * α) * (m ^ 2 * (h ^ (2 + β) * α)) = (m + 1) * m ^ 2 * P := by rw [hPdef]; ring
    have a4 := mul_le_mul_of_nonneg_right hm4 hP0
    linarith only [a2, a3, a4]
  nlinarith only [t1, t2, t3, t4, hP0, hm1]

/-- **`‖N(c)‖ ≤ 3072(1 + |n|₁)²h²α²`**. -/
theorem N_norm (hR : 2 ≤ R) {h α β : ℝ} {B : V hG Ed} (hB : DataBounds Γ h α β B) (h0 : 0 < h) (h1 : h ≤ 1)
    (hα0 : 0 ≤ α) (hsmall : 2 ^ 12 * R * (h * α) ≤ 1) {x n : Z4} {ν : Fin 4}
    (hx : lpt x ∈ cube q R) (hn : InCube q (4 * R) (x + n, ν)) :
    ‖Phi (Bz Γ B x ν) (Lsum (fun κ => Bz Γ B x κ) n) (Bz Γ B (x + n) ν - Bz Γ B x ν)‖ ≤
      3072 * (1 + n1 n) ^ 2 * (h ^ 2 * α ^ 2) := by
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hY : ∀ κ, ‖Bz Γ B x κ‖ ≤ h * α := fun κ => hB.first x κ (bond_x_inCube hR hx κ)
  have hm0 : 0 ≤ n1 n := n1_nonneg n
  have hm := n1_le hx hn
  have hY0 : ‖Bz Γ B x ν‖ ≤ 1 / 1024 := (hY ν).trans (by nlinarith only [hsmall, hR, hha])
  have hL := Lsum_norm hY n
  have hLs : ‖Lsum (fun κ => Bz Γ B x κ) n‖ ≤ 1 / 64 := by
    refine hL.trans ?_
    have := mul_le_mul_of_nonneg_right hm hha
    nlinarith only [this, hsmall]
  have hΔ := delta_bound Γ hR hB hx hn
  have hΔs : ‖Bz Γ B (x + n) ν - Bz Γ B x ν‖ ≤ 1 / 1024 := by
    have h2 := hB.first (x + n) ν hn
    refine (norm_sub_le _ _).trans ?_
    nlinarith only [h2, hY ν, hsmall, hR, hha]
  have h0b := Phi_zero_bound hY0 hLs
  have hlip := Phi_lip (w := 0) hY0 hLs (by simp) hΔs
  rw [sub_zero] at hlip
  have htri := norm_le_insert' (Phi (Bz Γ B x ν) (Lsum (fun κ => Bz Γ B x κ) n) (Bz Γ B (x + n) ν - Bz Γ B x ν))
    (Phi (Bz Γ B x ν) (Lsum (fun κ => Bz Γ B x κ) n) 0)
  have hh : h ^ 2 * α ≤ h * α := by
    have := mul_le_mul_of_nonneg_right h1 hha
    have e : h ^ 2 * α = h * (h * α) := by ring
    linarith only [this, e]
  have a1 := mul_le_mul hL (hY ν) (norm_nonneg _) (by positivity)
  have a2 := mul_le_mul (show ‖Lsum (fun κ => Bz Γ B x κ) n‖ + ‖Bz Γ B x ν‖ ≤ (n1 n + 1) * (h * α) by
    linarith only [hL, hY ν]) hΔ (norm_nonneg _) (by positivity)
  have a3 : (n1 n + 1) * (h * α) * (n1 n * (h ^ 2 * α)) ≤ (1 + n1 n) ^ 2 * (h ^ 2 * α ^ 2) := by
    have e : (n1 n + 1) * (h * α) * (n1 n * (h ^ 2 * α)) = (n1 n + 1) * n1 n * (h * (h ^ 2 * α ^ 2)) := by ring
    rw [e]
    have b1 : h * (h ^ 2 * α ^ 2) ≤ h ^ 2 * α ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ h ^ 2 * α ^ 2)
      linarith only [this]
    have b2 : (n1 n + 1) * n1 n ≤ (1 + n1 n) ^ 2 := by nlinarith only [hm0]
    exact mul_le_mul b2 b1 (by positivity) (by positivity)
  have a4 : n1 n * (h * α) * (h * α) ≤ (1 + n1 n) ^ 2 * (h ^ 2 * α ^ 2) := by
    have e : n1 n * (h * α) * (h * α) = n1 n * (h ^ 2 * α ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hm0]) (by positivity)
  nlinarith only [htri, h0b, hlip, a1, a2, a3, a4]

end RetainedNear
end CoreLean

end
