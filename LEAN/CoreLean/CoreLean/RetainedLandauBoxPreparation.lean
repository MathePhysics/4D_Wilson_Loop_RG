module

public import CoreLean.RetainedLandauBoxRegular
public import CoreLean.RelativeAverageG

@[expose] public section

/-! The small G-valued field on the auxiliary torus prior to axial gauging. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages LatticeKappa RelativeAverage PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "FineN" => SequenceAverages.N0
local notation "Forms[" S "]" => Form1 N (FineN S)
-- Both chart smallness and physical regularity use the same extension.
/-- The tree-gauged extension has a real logarithmic field small in the units
of the original box and is regular for the auxiliary sequence. -/
theorem retained_box_prepare_extension (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hComplex : G.carrier ≤ G.complexified) (R₁ : ℕ) :
    ∃ ρ K₀ K_A : ℝ, 0 < ρ ∧ 0 ≤ K₀ ∧ 0 ≤ K_A ∧
      ∀ (S : SeqDom) (B : CoverGridBox) (target active M' : ℕ), active ≤ target →
      (∀ μ, B.cells μ * S.L ^ S.mM ≤ M') → S.L ^ S.mM ≤ M' →
      let width := S.L ^ (S.mM + target)
      let margin := R₁ * width
      let P := B.fineSites width margin
      let a := sp S.L S.k target
      (∀ n, active < n → S.Ω n = ∅) →
      (∀ μ, B.fineLengths width (margin + 1) μ < FineN S) →
      (∀ y z : Site (FineN S), S.ef y ∈ S.Ω 1 → Blocks.dinf z y ≤ 1 →
        ∃ x ∈ P, reduceCover (FineN S) x = z) →
      ∀ (U : Fin 4 → CoverSite → GLN) (α : ℝ), 0 ≤ α → M' * α ≤ ρ →
      (∀ μ x, x ∈ P → x + coverUnit μ ∈ P → U μ x ∈ G.carrier) →
      (∀ μ ν x, μ ≠ ν → CoverPlaqIn P μ ν x →
        hs ((coverPlaquette U μ ν x : Mat) - 1) ≤ α * (a0 S / a) ^ 2) →
      (∀ μ x, x ∈ P → x + coverUnit μ ∈ P →
        (∀ ν, ν ≠ μ → CoverPlaqIn P μ ν x ∧ CoverPlaqIn P μ ν (x - coverUnit ν)) →
        ‖coverCurrent hG (a0 S) U μ x‖ ≤ α / a ^ 3) →
      ∃ (w : Site (FineN S) → GLN) (A : Forms[S]), (∀ x, w x ∈ G.carrier) ∧
        (∀ μ x, A μ x ∈ G.lie) ∧
        AverageHolo.moveC oneC A = gaugedCoverExtension P U w ∧
        (∀ μ x, ‖A μ x‖ ≤ K_A * (M' * α) * ((S.L : ℝ) ^ target)⁻¹) ∧
        RegularField S hG (gaugedCoverExtension P U w) (K₀ * (M' * α)) := by
  obtain ⟨rG, hrG, hrG₄, hLog⟩ := log_mem_lie G hGc
  let K : ℕ := 2 * R₁ + 1
  let κ : ℝ := 3 * Real.sqrt N * K
  let K₀ : ℝ := 1 + 12 * K + 72 * N * K
  let K_A : ℝ := Real.pi / 2 * κ
  have hκ : 0 < κ := by
    have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
    dsimp only [κ, K]
    positivity
  refine ⟨rG / κ, K₀, K_A, div_pos hrG hκ, by dsimp [K₀]; positivity,
    by dsimp [K_A]; positivity, ?_⟩
  intro S B target active M' hAct hCell hM width margin P a hEmpty hPeriod hRoom U α hα hα₀ hUG hUP hUJ
  let ℓ := K * M' * S.L ^ target
  have hLen (μ : Fin 4) : B.fineLengths width margin μ ≤ ℓ := by
    have h₀ : width * B.cells μ ≤ M' * S.L ^ target := by
      dsimp only [width]
      rw [pow_add, mul_right_comm]
      exact Nat.mul_le_mul_right _ ((mul_comm _ _).le.trans (hCell μ))
    have h₁ : width ≤ M' * S.L ^ target := by
      dsimp only [width]
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hM
    calc
      _ = width * B.cells μ + (2 * R₁) * width := by simp [CoverGridBox.fineLengths, margin, mul_assoc]
      _ ≤ M' * S.L ^ target + (2 * R₁) * (M' * S.L ^ target) :=
        Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)
      _ = ℓ := by dsimp only [ℓ, K]; ring
  have hPeriod' (μ : Fin 4) : B.fineLengths width margin μ < FineN S := by
    have H := hPeriod μ
    simp only [CoverGridBox.fineLengths] at H ⊢
    omega
  let ε := α * (a0 S / a) ^ 2
  obtain ⟨w, hw, hW, hSmall⟩ := exists_gaugedCoverExtension_bounds (n := FineN S) B
    (S.L_odd.pow : Odd width) margin ℓ hLen hPeriod' G U ε (by dsimp [ε]; positivity) hUG hUP
  let W := gaugedCoverExtension P U w
  let A : Forms[S] := fun μ x => (1 / Complex.I : ℂ) • LogM (W μ x : Mat)
  let s : ℝ := ((S.L : ℝ) ^ target)⁻¹
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.Lpos))
  have hRatio : a0 S / a = s := by
    change eta S.L S.k / ((S.L : ℝ) ^ target * eta S.L S.k) = ((S.L : ℝ) ^ target)⁻¹
    field_simp [(a0_pos S).ne']
  have hProd : (ℓ : ℝ) * ε = K * (M' * α) * s := by
    dsimp only [ε]
    rw [hRatio]
    dsimp only [ℓ, s]
    push_cast
    field_simp [(show (S.L : ℝ) ≠ 0 by exact_mod_cast S.Lpos.ne')]
    <;> ring
  have hSize : κ * (M' * α) * s ≤ rG := by
    have H := (le_div_iff₀ hκ).1 hα₀
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ κ * (M' * α)) hs₁).trans (by linarith only [H])
  have hWnorm (μ x) : ‖(W μ x : Mat) - 1‖ ≤ κ * (M' * α) * s := by
    have H := (hSmall μ x).2
    have h := congrArg (fun t : ℝ => 3 * Real.sqrt N * t) hProd
    exact H.trans_eq (by dsimp only [κ]; linear_combination h)
  have hLogA (μ x) := hLog (W μ x) (hW μ x) (κ * (M' * α) * s) (hWnorm μ x) hSize
  have hEq : AverageHolo.moveC oneC A = W := by
    funext μ x
    simp only [AverageHolo.moveC, oneC, mul_one]
    apply Units.ext
    rw [expU_val, ← (hLogA μ x).2.2, exp_LogM]
    exact (hWnorm μ x).trans_lt ((hSize.trans hrG₄).trans_lt (by norm_num))
  refine ⟨w, A, hw, fun μ x => (hLogA μ x).1, hEq, fun μ x => ?_, ?_⟩
  · exact (hLogA μ x).2.1.trans_eq (by dsimp only [K_A]; ring)
  have hM₁ : (1 : ℝ) ≤ M' := by exact_mod_cast (Nat.one_le_pow _ _ S.Lpos).trans hM
  have hK₀ : (1 : ℝ) ≤ K₀ := by
    dsimp only [K₀]
    linarith only [show 0 ≤ (12 : ℝ) * K by positivity, show 0 ≤ 72 * (N : ℝ) * K by positivity]
  have hαC : α ≤ K₀ * (M' * α) := by
    exact (le_mul_of_one_le_left hα hM₁).trans (le_mul_of_one_le_left (by positivity) hK₀)
  have hδε : 3 * (ℓ : ℝ) * ε ≤ 3 * K * (M' * α) := by
    rw [mul_assoc, hProd]
    calc
      _ ≤ 3 * (K * (M' * α)) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hs₁) (by norm_num)
      _ = _ := by ring
  have hKp : (12 * K : ℝ) ≤ K₀ := by dsimp only [K₀]; linarith [show 0 ≤ 72 * (N : ℝ) * K by positivity]
  have hKj : (72 * N * K : ℝ) ≤ K₀ := by dsimp only [K₀]; linarith [show 0 ≤ 12 * (K : ℝ) by positivity]
  have hδP : 4 * (3 * (ℓ : ℝ) * ε) ≤ K₀ * (M' * α) := by
    have H := mul_le_mul_of_nonneg_left hδε (by norm_num : 0 ≤ (4 : ℝ))
    have J := mul_le_mul_of_nonneg_right hKp (show 0 ≤ (M' : ℝ) * α by positivity)
    nlinarith only [H, J]
  have hδJ : 24 * N * (3 * (ℓ : ℝ) * ε) ≤ K₀ * (M' * α) := by
    have H := mul_le_mul_of_nonneg_left hδε (by positivity : 0 ≤ 24 * (N : ℝ))
    have J := mul_le_mul_of_nonneg_right hKj (show 0 ≤ (M' : ℝ) * α by positivity)
    nlinarith only [H, J]
  exact gaugedCoverExtension_regular S G hG hComplex B width margin active target hAct hEmpty
    (B.reduceCover_injOn width (margin + 1) (FineN S) hPeriod) hRoom U w hw α _ _ hα hαC hδP hδJ
    hUG hUP hUJ (fun μ x => (hSmall μ x).1)

end

end CoreLean.RetainedGauge
