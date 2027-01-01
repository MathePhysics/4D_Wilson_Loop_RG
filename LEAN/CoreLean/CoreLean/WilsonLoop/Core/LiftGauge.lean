module

public import CoreLean.WilsonLoop.Core.FaceLiftNearOne
public import CoreLean.WilsonLoop.Core.UnitFieldBounds

/-!
# A gauge in which a slowly varying configuration is close to the trivial one

Core, the proof of `lem:cut-source-size`: for a configuration `e^{iX}` with `‖X‖ ≤ η` whose exponents differ by at most `δ` on neighbouring bonds, the gauge transformation `u(z) = exp(i Σ_σ (z - y)_σ X_σ(y))` brings the configuration within `K(δ + η²)` of `1` on the cube of two blocks in each direction about `y`.

* `RelativeAverage.InLiftBox`, `RelativeAverage.liftGauge`: the cube and the gauge transformation.
* `RelativeAverage.exists_liftGauge_near_one`: the bounds.
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The cube with the offsets `-h ≤ v_σ ≤ 3h + 1` from `y`: the blocks of half-width `h` about `y + (2h + 1)e`, `e ∈ {0, 1}⁴`. -/
def InLiftBox {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (z : Site n) : Prop := ∀ σ, rep y h z σ ≤ 3 * h + 1

/-- **The gauge transformation `u(z) = exp(i Σ_σ (z - y)_σ X_σ(y))`**. -/
def liftGauge {n : ℕ} [NeZero n] (X : Form1 N n) (y : Site n) (h : ℕ) (z : Site n) : GLN := expU (Complex.I • ∑ σ, ((rep y h z σ : ℤ) : ℂ) • X σ y)

/-- In the cube the offset of the next site is the offset with one added. -/
theorem InLiftBox.rep_add_unit {n : ℕ} [NeZero n] {y z : Site n} {h : ℕ} (hn : 4 * h + 3 ≤ n) (hz : InLiftBox y h z) (ν : Fin 4) : rep y h (z + unit n ν) = rep y h z + Pi.single ν 1 := by
  funext σ
  by_cases hσ : σ = ν
  · subst hσ
    rw [Pi.add_apply, Pi.single_eq_same]
    have h₁ := rep_range y h z σ
    have h₂ := hz σ
    refine (rep_unique y h (by omega) (by omega) ?_).symm
    rw [Int.cast_add, rep_cast, Int.cast_one, Pi.add_apply, unit, Pi.single_eq_same]
    ring
  · rw [rep_add_unit_ne y h hσ, Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]

/-- **The configuration `e^{iX}` in the gauge `u` is close to `1` on the cube** (Core, `lem:cut-source-size`): within `K(δ + η²)`, for `‖X‖ ≤ η` with differences at most `δ`; the gauge transformation is within `Kη` of `1`. -/
theorem exists_liftGauge_near_one (h : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} [NeZero n], 4 * h + 3 ≤ n → ∀ (X : Form1 N n) (y : Site n) {η δ : ℝ}, ‖X‖ ≤ η → (∀ ν κ z, ‖X ν (z + unit n κ) - X ν z‖ ≤ δ) → K * η ≤ 1 →
    liftGauge X y h y = 1 ∧ (∀ z, InLiftBox y h z → ‖(liftGauge X y h z : Mat) - 1‖ ≤ K * η ∧ ‖(((liftGauge X y h z)⁻¹ : GLN) : Mat) - 1‖ ≤ K * η) ∧
      ∀ ν z, InLiftBox y h z → ‖(((UX X).gauge (liftGauge X y h) ν z : GLN) : Mat) - 1‖ ≤ K * (δ + η ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 * h + 1 := ⟨_, rfl⟩
  have hR₁ : 1 ≤ R := by rw [hR]; linarith only [(Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 8 * R + 2 := ⟨_, rfl⟩
  have hK₁₁ : 1 ≤ K₁ := by linarith only [hK₁, hR₁]
  have hKK : K₁ ≤ K₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith only [hK₁₁]) hK₁₁
  refine ⟨K₁ ^ 2, hK₁₁.trans hKK, fun {n} _ hn X y η δ hX hδ hη ↦ ?_⟩
  have hη₀ : 0 ≤ η := (norm_nonneg X).trans hX
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ 0 0 y)
  have hXv (ν : Fin 4) (z : Site n) : ‖X ν z‖ ≤ η := ((norm_le_pi_norm (X ν) z).trans (norm_le_pi_norm X ν)).trans hX
  have hT : K₁ * η ≤ 1 := (mul_le_mul_of_nonneg_right hKK hη₀).trans hη
  -- the exponent
  obtain ⟨S, hS⟩ : ∃ S : Site n → Mat, S = fun z ↦ ∑ σ, ((rep y h z σ : ℤ) : ℂ) • X σ y := ⟨_, rfl⟩
  have hu (z : Site n) : liftGauge X y h z = expU (Complex.I • S z) := by rw [hS]; rfl
  have hrep (z : Site n) (hz : InLiftBox y h z) (σ : Fin 4) : |(rep y h z σ : ℝ)| ≤ R := by
    have h₁ := (rep_range y h z σ).1
    have h₂ : |rep y h z σ| ≤ 3 * (h : ℤ) + 1 := abs_le.2 ⟨by omega, hz σ⟩
    rw [hR]
    exact_mod_cast h₂
  have hSn (z : Site n) (hz : InLiftBox y h z) : ‖S z‖ ≤ 4 * R * η := by
    rw [hS]
    have h₁ (σ : Fin 4) : ‖((rep y h z σ : ℤ) : ℂ) • X σ y‖ ≤ R * η := by
      rw [norm_smul, Complex.norm_intCast]
      exact mul_le_mul (hrep z hz σ) (hXv σ y) (norm_nonneg _) (by linarith only [hR₁])
    refine (norm_sum_le_of_le (s := Finset.univ) (f := fun σ : Fin 4 ↦ ((rep y h z σ : ℤ) : ℂ) • X σ y) (n := fun _ ↦ R * η) fun σ _ ↦ h₁ σ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hIn (A : Mat) : ‖Complex.I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hinv (A : Mat) : (expU A)⁻¹ = expU (-A) := expU_inv A
  have hexp (A : Mat) (hA : ‖A‖ ≤ 4 * R * η) : ‖(expU A : Mat) - 1‖ ≤ K₁ ^ 2 * η := by
    have h₁ : 4 * R * η ≤ K₁ * η / 2 := by rw [hK₁]; linarith only [hη₀]
    have h₂ := exp_small_bound (norm_nonneg A) (by linarith only [hA, h₁, hT])
    have h₃ : ‖A‖ ^ 2 ≤ ‖A‖ := by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg A) (by linarith only [hA, h₁, hT])
    have h₄ := mul_le_mul_of_nonneg_right hKK hη₀
    rw [expU_val]
    exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ A).trans (by linarith only [h₁, h₂, h₃, h₄, hA])
  refine ⟨?_, fun z hz ↦ ⟨?_, ?_⟩, fun ν z hz ↦ ?_⟩
  · have h₁ : S y = 0 := by
      rw [hS]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have h₂ : (0 : ℤ) = rep y h y σ := rep_unique y h (by omega) (by omega) (by rw [Int.cast_zero, sub_self])
      rw [← h₂, Int.cast_zero, zero_smul]
    rw [hu, h₁, smul_zero, expU_zero]
  · rw [hu]
    exact hexp _ ((hIn _).trans_le (hSn z hz))
  · rw [hu, hinv]
    exact hexp _ ((norm_neg _).trans_le ((hIn _).trans_le (hSn z hz)))
  · have hS' : S (z + unit n ν) = S z + X ν y := by
      rw [hS]
      simp only [hz.rep_add_unit hn ν, Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single ν (fun σ _ hσ ↦ by rw [Pi.single_eq_of_ne hσ, Int.cast_zero, zero_smul]) (fun h ↦ (h (Finset.mem_univ ν)).elim), Pi.single_eq_same, Int.cast_one, one_smul]
    obtain ⟨l, hl⟩ : ∃ l : List Mat, l = [Complex.I • S z, Complex.I • X ν z, -(Complex.I • (S z + X ν y))] := ⟨_, rfl⟩
    have h₁ : (((UX X).gauge (liftGauge X y h) ν z : GLN) : Mat) = (l.map NormedSpace.exp).prod := by
      rw [Config.gauge, hu, hu, hS', hinv, hl]
      simp only [UX, moveC, oneC, mul_one, Units.val_mul, expU_val, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_assoc]
    have h₂ : l.sum = Complex.I • (X ν z - X ν y) := by
      rw [hl]
      simp only [List.sum_cons, List.sum_nil, add_zero, smul_add, smul_sub]
      abel
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (l.map norm).sum := ⟨_, rfl⟩
    have h₃ : t ≤ K₁ * η := by
      rw [ht, hl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_neg, hIn]
      have := norm_add_le (S z) (X ν y)
      rw [hK₁]
      linarith only [this, hSn z hz, hXv ν z, hXv ν y]
    have h₄ : 0 ≤ t := by
      rw [ht]
      exact List.sum_nonneg (by simp)
    have h₅ : Real.exp t - 1 - t ≤ t ^ 2 := by linarith only [exp_small_bound h₄ (h₃.trans hT)]
    have h₆ : t ^ 2 ≤ K₁ ^ 2 * η ^ 2 := (pow_le_pow_left₀ h₄ h₃ 2).trans_eq (by ring)
    have h₇ : ‖X ν z - X ν y‖ ≤ K₁ ^ 2 * δ := by
      have h₈ := WilsonLoop.norm_sub_le_d1_mul (f := X ν) (K := δ) (fun κ x ↦ hδ ν κ x) z y
      have h₉ : ((Blocks.d1 z y : ℕ) : ℝ) ≤ 4 * R := by
        unfold Blocks.d1
        push_cast
        have h (σ : Fin 4) : ((Blocks.cd (z σ - y σ) : ℕ) : ℝ) ≤ R := by
          rw [← rep_cast y h z σ]
          refine (Nat.cast_le.2 (Blocks.cd_intCast_le (rep y h z σ))).trans ?_
          rw [Nat.cast_natAbs, Int.cast_abs]
          exact hrep z hz σ
        refine (Finset.sum_le_sum fun σ _ ↦ h σ).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [norm_sub_rev]
      exact h₈.trans (mul_le_mul_of_nonneg_right (by linarith only [h₉, hKK, hK₁, hR₁]) hδ₀)
    have h₈ := (prod_exp_bound l).1
    rw [← ht, h₂] at h₈
    rw [h₁]
    have h₉ := norm_le_norm_add_norm_sub' ((l.map NormedSpace.exp).prod - 1) (Complex.I • (X ν z - X ν y))
    rw [hIn] at h₉
    linarith only [h₅, h₆, h₇, h₈, h₉]

end RelativeAverage

end CoreLean

end

end
