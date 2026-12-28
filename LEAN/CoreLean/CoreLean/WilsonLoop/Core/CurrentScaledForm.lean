module

public import CoreLean.WilsonLoop.Core.CauchyConstituents
public import CoreLean.WilsonLoop.Core.CurrentLinearPart

/-!
# The current of the exponential of a form times a function

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:second-pair-frame`(ii) and its proof: for a
form `A` and a function `φ` on the sites, `∂*∂(φA)` is `φ∂*∂A` up to products of differences of `φ`
with `A` and with its first differences.  With `eq:current-expansion` at the trivial configuration,
`∂*∂A = J(e^{iaA}) - 𝐅(1, A)`, the current of `e^{iaφA}` is therefore at most that of `e^{iaA}` up
to a multiple of the bounds of `A` and of its first differences.  The Core uses this for
`φ = 1 - θ_♭` with the cut-off function `θ_♭` of the frame of the second configuration.

All the bounds are taken in a unit `w ≥ |a|`, as in
`pow_mul_norm_currentRemainder_one_le_of_mul_le_on`, and `A` is read at the bonds and plaquettes of
a set `D` which contains the plaquettes at the bond.

## Main statements

* `norm_dStarD_scaleForm_sub_le`: `w³‖∂*∂(φA) - φ∂*∂A‖ ≤ 3(4κ₁ + 2κ₂)ε`.
* `pow_mul_norm_current_scaleForm_le`: `w³‖J(e^{iaφA})‖ ≤ w³‖J(e^{iaA})‖ + 100√N ε`.

## References

* Core `lem:second-pair-frame`(ii), `eq:current-expansion`, `lem:current-expansion`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage

variable {N n : ℕ} [NeZero n] {a : ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {φ : Site n → ℂ} {A : Form1 N n} {D : Finset (Site n)} {w ε κ₁ κ₂ : ℝ}

/-- The first difference of `φA` at the trivial configuration. -/
theorem Dfw_one_scaleForm (φ : Site n → ℂ) (A : Form1 N n) (ν μ : Fin 4) (y : Site n) :
    Dfw a 1 ν (scaleForm φ A μ) y =
      φ (y + unit n ν) • Dfw a 1 ν (A μ) y + (a⁻¹ * (φ (y + unit n ν) - φ y)) • A μ y := by
  simp only [Dfw, scaleForm_apply, Pi.one_apply, Ad_one]
  module

/-- One term of `∂*∂(φA) - φ∂*∂A`: the plaquettes `p_{νμ}(m)` and `p_{νμ}(m + e_ν)`
at the bond `(μ, m + e_ν)`. -/
private theorem Dbw_D1_scaleForm (φ : Site n → ℂ) (A : Form1 N n) (ν μ : Fin 4) (m : Site n) :
    Dbw a 1 ν (D1 a 1 (scaleForm φ A) ν μ) (m + unit n ν) -
        φ (m + unit n ν) • Dbw a 1 ν (D1 a 1 A ν μ) (m + unit n ν) =
      -(a⁻¹ * (φ (m + unit n ν) - φ m)) • D1 a 1 A ν μ m -
        (a⁻¹ * a⁻¹ * ((φ (m + unit n ν + unit n ν) - φ (m + unit n ν)) -
          (φ (m + unit n ν) - φ m))) • A μ (m + unit n ν) -
        (a⁻¹ * (φ (m + unit n ν + unit n ν) - φ (m + unit n ν))) • Dfw a 1 ν (A μ) (m + unit n ν) +
        (a⁻¹ * a⁻¹ * ((φ (m + unit n ν + unit n μ) - φ (m + unit n ν)) -
          (φ (m + unit n μ) - φ m))) • A ν (m + unit n μ) +
        (a⁻¹ * (φ (m + unit n ν + unit n μ) - φ (m + unit n ν))) •
          Dfw a 1 ν (A ν) (m + unit n μ) := by
  simp only [Dbw, D1, Dfw, scaleForm_apply, Pi.one_apply, Ad_one, Config.val, Bool.false_eq_true,
    ↓reduceIte, _root_.inv_one, add_sub_cancel_right, add_right_comm m (unit n μ) (unit n ν)]
  module

/-- **The product rule for `∂*∂` at an interior bond of `D`** (Core, the proof of
`lem:second-pair-frame`(ii)): if in the unit `w` the values of `A` at the bonds of `D` and its first
differences at the plaquettes of `D` are at most `ε`, and the first and second differences of `φ`
at most `κ₁` and `κ₂`, then `w³‖∂*∂(φA) - φ∂*∂A‖ ≤ 3(4κ₁ + 2κ₂)ε`. -/
theorem norm_dStarD_scaleForm_sub_le (hw : 0 < w)
    (h₀ : ∀ b ∈ bondsIn D, w * ‖A b.1 b.2‖ ≤ ε)
    (h₁ : ∀ y ν μ, plaqCorners y ν μ ⊆ D → w ^ 2 * ‖Dfw a 1 ν (A μ) y‖ ≤ ε)
    (hφ₁ : ∀ y ν, w * ‖a⁻¹ * (φ (y + unit n ν) - φ y)‖ ≤ κ₁)
    (hφ₂ : ∀ y ν μ, w ^ 2 * ‖a⁻¹ * a⁻¹ * ((φ (y + unit n ν + unit n μ) - φ (y + unit n ν)) -
      (φ (y + unit n μ) - φ y))‖ ≤ κ₂)
    {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    w ^ 3 * ‖dStarD a 1 (scaleForm φ A) b.1 b.2 - φ b.2 • dStarD a 1 A b.1 b.2‖ ≤
      3 * (4 * κ₁ + 2 * κ₂) * ε := by
  obtain ⟨μ, x⟩ := b
  have hbD := innerBondsIn_subset_bondsIn D hb
  have hε₀ : 0 ≤ ε := (mul_nonneg hw.le (norm_nonneg _)).trans (h₀ _ hbD)
  have hκ₁ : 0 ≤ κ₁ := (mul_nonneg hw.le (norm_nonneg _)).trans (hφ₁ x μ)
  have hκ₂ : 0 ≤ κ₂ := (mul_nonneg (sq_nonneg w) (norm_nonneg _)).trans (hφ₂ x μ μ)
  -- products of a difference of `φ` and a value or a difference of `A`
  have two {c : ℂ} {X : Mat} {p q r s : ℝ} (hc : p * ‖c‖ ≤ r) (hX : q * ‖X‖ ≤ s) (hq : 0 ≤ q)
      (hr : 0 ≤ r) (hpq : p * q = w ^ 3) : w ^ 3 * ‖c • X‖ ≤ r * s := by
    rw [norm_smul, ← hpq, mul_mul_mul_comm]
    exact mul_le_mul hc hX (by positivity) hr
  have term (ν : Fin 4) (hν : ν ≠ μ) : w ^ 3 * ‖Dbw a 1 ν (D1 a 1 (scaleForm φ A) ν μ) x -
      φ x • Dbw a 1 ν (D1 a 1 A ν μ) x‖ ≤ (4 * κ₁ + 2 * κ₂) * ε := by
    obtain ⟨m, rfl⟩ : ∃ m, x = m + unit n ν := ⟨x - unit n ν, (sub_add_cancel _ _).symm⟩
    obtain ⟨hx, hm⟩ := mem_innerBondsIn.1 hb ν hν
    simp only [add_sub_cancel_right] at hm
    obtain ⟨m₀, mν, mμ, mνμ⟩ := plaqCorners_subset_iff.1 hm
    obtain ⟨-, xν, -, xνμ⟩ := plaqCorners_subset_iff.1 hx
    have mμν : m + unit n μ + unit n ν ∈ D := by rwa [add_right_comm]
    have mμνν : m + unit n μ + unit n ν + unit n ν ∈ D := by
      rwa [add_right_comm m, add_right_comm]
    have hD : w ^ 2 * ‖D1 a 1 A ν μ m‖ ≤ 2 * ε := by
      have k₁ := h₁ m ν μ hm
      have k₂ := h₁ m μ ν (plaqCorners_comm m ν μ ▸ hm)
      have := mul_le_mul_of_nonneg_left (norm_sub_le (Dfw a 1 ν (A μ) m) (Dfw a 1 μ (A ν) m))
        (sq_nonneg w)
      simp only [D1]
      linarith
    rw [Dbw_D1_scaleForm]
    have t₁ := two (c := -(a⁻¹ * (φ (m + unit n ν) - φ m))) (by rw [norm_neg]; exact hφ₁ m ν) hD
      (sq_nonneg w) hκ₁ (by ring)
    have t₂ := two (hφ₂ m ν ν) (h₀ (μ, m + unit n ν) hbD) hw.le hκ₂ (by ring)
    have t₃ := two (hφ₁ (m + unit n ν) ν) (h₁ (m + unit n ν) ν μ hx) (sq_nonneg w) hκ₁ (by ring)
    have t₄ := two (hφ₂ m ν μ) (h₀ (ν, m + unit n μ) (mem_bondsIn.2 ⟨mμ, mμν⟩)) hw.le hκ₂ (by ring)
    have t₅ := two (hφ₁ (m + unit n ν) μ) (h₁ (m + unit n μ) ν ν
      (plaqCorners_subset_iff.2 ⟨mμ, mμν, mμν, mμνν⟩)) (sq_nonneg w) hκ₁ (by ring)
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)) le_rfl))
      (by positivity : 0 ≤ w ^ 3)).trans ?_
    simp only [mul_add]
    linarith
  have hsum : dStarD a 1 (scaleForm φ A) μ x - φ x • dStarD a 1 A μ x =
      ∑ ν ∈ Finset.univ.erase μ, (Dbw a 1 ν (D1 a 1 (scaleForm φ A) ν μ) x -
        φ x • Dbw a 1 ν (D1 a 1 A ν μ) x) := by
    simp only [dStarD_apply, Ds2, Finset.smul_sum, ← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ)]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, smul_zero, sub_self, zero_add]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    simp [Finset.ne_of_mem_erase hν]
  rw [hsum]
  calc _ ≤ w ^ 3 * ∑ ν ∈ Finset.univ.erase μ, ‖Dbw a 1 ν (D1 a 1 (scaleForm φ A) ν μ) x -
        φ x • Dbw a 1 ν (D1 a 1 A ν μ) x‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ ∑ _ν ∈ Finset.univ.erase μ, (4 * κ₁ + 2 * κ₂) * ε := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ν hν ↦ term ν (Finset.ne_of_mem_erase hν)
    _ = _ := by simp; ring

variable {G : GaugeGroup N} (hG : G.LieInput) [NeZero N]

/-- **The current of `e^{iaφA}`** (Core, the proof of `lem:second-pair-frame`(ii), with
`φ = 1 - θ_♭`): at an interior bond `b` of `D`, if `|φ| ≤ 1` and the first and second differences of
`φ` are at most `κ₁` and `κ₂`, `κ₁ + κ₂ ≤ 2`, in a unit `w ≥ |a|`, and `A` and its first differences
are at most `ε ≤ (144√N)⁻¹` in the same unit on the bonds and plaquettes of `D`, then
`w³‖J(e^{iaφA})(b)‖ ≤ w³‖J(e^{iaA})(b)‖ + 100√N ε`. -/
theorem pow_mul_norm_current_scaleForm_le (ha : a ≠ 0) (hA : ∀ μ x, A μ x ∈ G.lieC) (hw : ‖a‖ ≤ w)
    (h₀ : ∀ b ∈ bondsIn D, w * ‖A b.1 b.2‖ ≤ ε)
    (h₁ : ∀ y ν μ, plaqCorners y ν μ ⊆ D → w ^ 2 * ‖Dfw a 1 ν (A μ) y‖ ≤ ε)
    (hε : ε ≤ 1 / (144 * √N)) (hφ : ∀ y, ‖φ y‖ ≤ 1)
    (hφ₁ : ∀ y ν, w * ‖a⁻¹ * (φ (y + unit n ν) - φ y)‖ ≤ κ₁)
    (hφ₂ : ∀ y ν μ, w ^ 2 * ‖a⁻¹ * a⁻¹ * ((φ (y + unit n ν + unit n μ) - φ (y + unit n ν)) -
      (φ (y + unit n μ) - φ y))‖ ≤ κ₂)
    (hκ : κ₁ + κ₂ ≤ 2) {b : Fin 4 × Site n} (hb : b ∈ innerBondsIn D) :
    w ^ 3 * ‖current a hG (expMul a (scaleForm φ A) 1) b.1 b.2‖ ≤
      w ^ 3 * ‖current a hG (expMul a A 1) b.1 b.2‖ + 100 * √N * ε := by
  have hw₀ : 0 < w := (norm_pos_iff.2 ha).trans_le hw
  have hbD := innerBondsIn_subset_bondsIn D hb
  have hε₀ : 0 ≤ ε := (mul_nonneg hw₀.le (norm_nonneg _)).trans (h₀ _ hbD)
  have hκ₁ : 0 ≤ κ₁ := (mul_nonneg hw₀.le (norm_nonneg _)).trans (hφ₁ b.2 b.1)
  have hκ₂ : 0 ≤ κ₂ := (mul_nonneg (sq_nonneg w) (norm_nonneg _)).trans (hφ₂ b.2 b.1 b.1)
  have hN : 1 ≤ √N := Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  have hNε : √N * ε ≤ 1 / 144 := by
    rw [le_div_iff₀ (by positivity)] at hε
    linarith
  have h3ε : 3 * ε ≤ 1 / (48 * √N) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- the remainders of the two expansions
  have r₁ := pow_mul_norm_currentRemainder_one_le_of_mul_le_on a hG ha hA hw h₀ h₁
    (by linarith) hb
  have r₂ := pow_mul_norm_currentRemainder_one_le_of_mul_le_on a hG ha (A := scaleForm φ A)
    (fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ (hA μ x)) (ε := 3 * ε) hw
    (fun b hb ↦ by
      rw [scaleForm_apply, norm_smul]
      have := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg (A b.1 b.2)) (hφ b.2)) hw₀.le
      linarith [h₀ b hb])
    (fun y ν μ hy ↦ by
      obtain ⟨y₀, -, yμ, -⟩ := plaqCorners_subset_iff.1 hy
      rw [Dfw_one_scaleForm]
      calc _ ≤ w ^ 2 * (1 * ‖Dfw a 1 ν (A μ) y‖ +
            ‖a⁻¹ * (φ (y + unit n ν) - φ y)‖ * ‖A μ y‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (sq_nonneg _)
            rw [norm_smul, norm_smul]
            gcongr
            exact hφ _
        _ = w ^ 2 * ‖Dfw a 1 ν (A μ) y‖ +
            w * ‖a⁻¹ * (φ (y + unit n ν) - φ y)‖ * (w * ‖A μ y‖) := by ring
        _ ≤ ε + 2 * ε := by
            gcongr
            · exact h₁ y ν μ hy
            · exact (hφ₁ y ν).trans (by linarith)
            · exact h₀ (μ, y) (mem_bondsIn.2 ⟨y₀, yμ⟩)
        _ = 3 * ε := by ring) h3ε hb
  have r₃ := norm_dStarD_scaleForm_sub_le hw₀ h₀ h₁ hφ₁ hφ₂ hb
  have e₁ := current_expMul_oneC_sub_dStarD a hG A b.1 b.2
  have e₂ := current_expMul_oneC_sub_dStarD a hG (scaleForm φ A) b.1 b.2
  rw [oneC_eq_one] at e₁ e₂
  have e : current a hG (expMul a (scaleForm φ A) 1) b.1 b.2 =
      currentRemainder a hG 1 (scaleForm φ A) b.1 b.2 +
        (dStarD a 1 (scaleForm φ A) b.1 b.2 - φ b.2 • dStarD a 1 A b.1 b.2) +
        φ b.2 • (current a hG (expMul a A 1) b.1 b.2 - currentRemainder a hG 1 A b.1 b.2) := by
    rw [← e₁, ← e₂]
    module
  have hsq : √N * √N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hw3 : 0 ≤ w ^ 3 := by positivity
  have hbd : w ^ 3 * ‖current a hG (expMul a (scaleForm φ A) 1) b.1 b.2‖ ≤
      512 * N * (2 * (3 * ε) ^ 2 + (3 * ε) ^ 3) + 3 * (4 * κ₁ + 2 * κ₂) * ε +
        (w ^ 3 * ‖current a hG (expMul a A 1) b.1 b.2‖ + 512 * N * (2 * ε ^ 2 + ε ^ 3)) := by
    rw [e]
    refine (mul_le_mul_of_nonneg_left (norm_add₃_le) hw3).trans ?_
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add r₂ r₃) ?_
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) (hφ b.2)).trans
      (norm_sub_le _ _)) hw3).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl r₁
  refine hbd.trans ?_
  -- `512 N (20 ε² + 28 ε³) ≤ 512 · 21 N ε² ≤ 75 √N ε`
  have hε1 : ε ≤ 1 / 144 := by nlinarith
  have q : (N : ℝ) * ε ^ 2 ≤ 1 / 144 * (√N * ε) := by
    calc (N : ℝ) * ε ^ 2 = √N * ε * (√N * ε) := by linear_combination -ε ^ 2 * hsq
      _ ≤ _ := mul_le_mul_of_nonneg_right hNε (by positivity)
  have q₃ : (N : ℝ) * ε ^ 3 ≤ 1 / 144 * (N * ε ^ 2) := by
    have : 0 ≤ (N : ℝ) * ε ^ 2 := by positivity
    nlinarith
  have q₁ : 3 * (4 * κ₁ + 2 * κ₂) * ε ≤ 24 * (√N * ε) := by
    have : ε ≤ √N * ε := le_mul_of_one_le_left hε₀ hN
    nlinarith
  have q₀ : 0 ≤ √N * ε := by positivity
  linarith

end CoreLean.WilsonLoop

end
