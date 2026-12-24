module

public import CoreLean.RetainedVectorSchauder

@[expose] public section

/-! Plaquette and one-bond bounds in the vector Schauder chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SequenceAverages NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a" => a0 S
local notation "spacing[" y "]" => (a * aB S y)

/-- The fine sites of a chart with radius four times its scale. -/
def schauderCubeAt (x : Fine) (K : ℕ) : Set Fine :=
  {z | Blocks.dinf z x ≤ 4 * K}

private theorem schauder_fine_spacing_le (y : Bp S) : a ≤ spacing[y] := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ hL)

/-- The small chart bounds both adjoint transports on a bond of the cube. -/
theorem retained_schauder_chart_transport_on_region (V : Config N (SequenceAverages.N0 S))
    (A : Forms) {b : ℝ} (hb : a ≤ b) (i : Fin 4) (x : Fine)
    (hA : b * ‖A i x‖ ≤ 1 / 32)
    (hV : V i x = expU (Complex.I • ((a : ℂ) • A i x))) :
    ∀ Z : Mat, ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  intro Z
  let Y : Mat := (a : ℂ) • A i x
  have hY : ‖Y‖ ≤ 1 / 32 := by
    rw [show ‖Y‖ = a * ‖A i x‖ by
      dsimp only [Y]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans hA
  have hSmall (X : Mat) (hx : ‖X‖ ≤ 1 / 32) : ‖Ad (expU (Complex.I • X)) Z‖ ≤ 2 * ‖Z‖ := by
    have h := norm_Ad_exp_sub_le hx Z
    have ht := mul_le_mul_of_nonneg_right hx (norm_nonneg Z)
    have htriangle : ‖Ad (expU (Complex.I • X)) Z‖ ≤
        ‖Ad (expU (Complex.I • X)) Z - Z‖ + ‖Z‖ := by
      calc
        _ = ‖(Ad (expU (Complex.I • X)) Z - Z) + Z‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith only [h, htriangle, ht, norm_nonneg Z]
  rw [hV, expU_inv, ← smul_neg]
  exact ⟨hSmall Y hY, hSmall (-Y) (by simpa only [norm_neg] using hY)⟩

/-- The small chart bounds both adjoint transports on a bond of the cube. -/
theorem retained_schauder_chart_transport (V : Config N (SequenceAverages.N0 S))
    (A : Forms) (y : Bp S) (i : Fin 4) (x : Fine)
    (hA : spacing[y] * ‖A i x‖ ≤ 1 / 32)
    (hV : V i x = expU (Complex.I • ((a : ℂ) • A i x))) :
    ∀ Z : Mat, ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V i x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
  retained_schauder_chart_transport_on_region V A (schauder_fine_spacing_le y) i x hA hV

/-- The scaled plaquette estimate for the actual chart configuration. -/
theorem retained_schauder_chart_plaquette_on_region (V : Config N (SequenceAverages.N0 S))
    (A : Forms) (Q : Set Fine) {b c : ℝ} (hb : a ≤ b) (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 32)
    (hA : ∀ i x, x ∈ Q → x + unit _ i ∈ Q →
      b * ‖A i x‖ ≤ c ∧ V i x = expU (Complex.I • ((a : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ Q → x + unit _ i ∈ Q →
      x + unit _ j ∈ Q → x + unit _ j + unit _ i ∈ Q →
      b ^ 2 * ‖Dfw (a : ℂ) RelativeAverage.oneC j (A i) x‖ ≤ c)
    (i j : Fin 4) (x : Fine)
    (hx : x ∈ Q) (hxᵢ : x + unit _ i ∈ Q)
    (hxⱼ : x + unit _ j ∈ Q)
    (hxᵢⱼ : x + unit _ i + unit _ j ∈ Q) :
    ‖((plaq V i j x : Matˣ) : Mat) - 1‖ ≤ 3 * c * (a / b) ^ 2 := by
  let t := a / b
  let Y₁ : Mat := (a : ℂ) • A i x
  let Y₂ : Mat := (a : ℂ) • A j (x + unit _ i)
  let Y₃ : Mat := -((a : ℂ) • A i (x + unit _ j))
  let Y₄ : Mat := -((a : ℂ) • A j x)
  have ha : 0 < a := a0_pos S
  have hbpos : 0 < b := ha.trans_le hb
  have ht : 0 ≤ t := div_nonneg ha.le hbpos.le
  have ht₁ : t ≤ 1 := (div_le_one hbpos).2 hb
  have hxⱼᵢ : x + unit _ j + unit _ i ∈ Q := by
    rwa [show x + unit _ j + unit _ i = x + unit _ i + unit _ j by abel]
  obtain ⟨h₁, hV₁⟩ := hA i x hx hxᵢ
  obtain ⟨h₂, hV₂⟩ := hA j (x + unit _ i) hxᵢ hxᵢⱼ
  obtain ⟨h₃, hV₃⟩ := hA i (x + unit _ j) hxⱼ hxⱼᵢ
  obtain ⟨h₄, hV₄⟩ := hA j x hx hxⱼ
  have hScale (X : Mat) (h : b * ‖X‖ ≤ c) : ‖(a : ℂ) • X‖ ≤ c * t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hBound : ‖X‖ ≤ c / b := (le_div_iff₀ hbpos).2 (by rwa [mul_comm])
    exact (mul_le_mul_of_nonneg_left hBound ha.le).trans_eq (by dsimp only [t]; ring)
  have hNorm : ‖Y₁‖ + ‖Y₂‖ + ‖Y₃‖ + ‖Y₄‖ ≤ 4 * c * t := by
    have h₁' := hScale _ h₁
    have h₂' := hScale _ h₂
    have h₃' := hScale _ h₃
    have h₄' := hScale _ h₄
    dsimp only [Y₁, Y₂, Y₃, Y₄]
    rw [norm_neg, norm_neg]
    linarith only [h₁', h₂', h₃', h₄']
  let D₁ := Dfw (a : ℂ) RelativeAverage.oneC i (A j) x
  let D₂ := Dfw (a : ℂ) RelativeAverage.oneC j (A i) x
  have hD₁ : ‖D₁‖ ≤ c / b ^ 2 := by
    apply (le_div_iff₀ (pow_pos hbpos 2)).2
    rw [mul_comm]
    exact hdA j i x hx hxⱼ hxᵢ hxᵢⱼ
  have hD₂ : ‖D₂‖ ≤ c / b ^ 2 := by
    apply (le_div_iff₀ (pow_pos hbpos 2)).2
    rw [mul_comm]
    exact hdA i j x hx hxᵢ hxⱼ hxⱼᵢ
  have hSum : Y₁ + Y₂ + Y₃ + Y₄ = (a : ℂ)^2 • (D₁ - D₂) := by
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    have he : (a : ℂ)^2 * (a : ℂ)⁻¹ = (a : ℂ) := by
      rw [pow_two, mul_assoc, mul_inv_cancel₀ haC, mul_one]
    dsimp only [Y₁, Y₂, Y₃, Y₄, D₁, D₂]
    simp only [Dfw, RelativeAverage.oneC, Ad_one, ← smul_sub, smul_smul, he]
    module
  have hSumNorm : ‖Y₁ + Y₂ + Y₃ + Y₄‖ ≤ 2 * c * t ^ 2 := by
    rw [hSum, norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
    calc
      _ ≤ a ^ 2 * (c / b^2 + c / b^2) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hD₁ hD₂)) (sq_nonneg _)
      _ = _ := by dsimp only [t]; field_simp [hbpos.ne']; ring
  have he₁ : V i x = expU (Complex.I • Y₁) := hV₁
  have he₂ : V j (x + unit _ i) = expU (Complex.I • Y₂) := hV₂
  have he₃ : (V i (x + unit _ j))⁻¹ = expU (Complex.I • Y₃) := by
    rw [hV₃, expU_inv]
    dsimp only [Y₃]
    rw [smul_neg]
  have he₄ : (V j x)⁻¹ = expU (Complex.I • Y₄) := by
    rw [hV₄, expU_inv]
    dsimp only [Y₄]
    rw [smul_neg]
  have hp : plaq V i j x =
      expU (Complex.I • Y₁) * expU (Complex.I • Y₂) * expU (Complex.I • Y₃) * expU (Complex.I • Y₄) :=
    (plaq_eq V i j x).trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) he₁ he₂) he₃) he₄)
  have hpMat := congrArg (fun U : Matˣ => (U : Mat)) hp
  simp only [Units.val_mul, expU_val] at hpMat
  rw [hpMat]
  exact InteriorSchauder.plaquette_gauge Y₁ Y₂ Y₃ Y₄ hc₀ hc ht ht₁ hSumNorm hNorm

/-- The scaled plaquette estimate for the actual chart configuration. -/
theorem retained_schauder_chart_plaquette (V : Config N (SequenceAverages.N0 S))
    (A : Forms) (y : Bp S) {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≤ 1 / 32)
    (hA : ∀ i x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      spacing[y] * ‖A i x‖ ≤ c ∧ V i x = expU (Complex.I • ((a : ℂ) • A i x)))
    (hdA : ∀ i j x, x ∈ schauderCube y 4 → x + unit _ i ∈ schauderCube y 4 →
      x + unit _ j ∈ schauderCube y 4 → x + unit _ j + unit _ i ∈ schauderCube y 4 →
      spacing[y] ^ 2 * ‖Dfw (a : ℂ) RelativeAverage.oneC j (A i) x‖ ≤ c)
    (i j : Fin 4) (x : Fine)
    (hx : x ∈ schauderCube y 4) (hxᵢ : x + unit _ i ∈ schauderCube y 4)
    (hxⱼ : x + unit _ j ∈ schauderCube y 4)
    (hxᵢⱼ : x + unit _ i + unit _ j ∈ schauderCube y 4) :
    ‖((plaq V i j x : Matˣ) : Mat) - 1‖ ≤ 3 * c * (a / spacing[y]) ^ 2 :=
  retained_schauder_chart_plaquette_on_region V A (schauderCube y 4) (schauder_fine_spacing_le y)
    hc₀ hc hA hdA i j x hx hxᵢ hxⱼ hxᵢⱼ

end

end CoreLean.WalkLocal
