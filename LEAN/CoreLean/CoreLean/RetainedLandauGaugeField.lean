module

public import CoreLean.RetainedLandauGaugeRemainder
public import CoreLean.RetainedLandauOperatorsReal

@[expose] public section

/-! The exponential chart of the field after the Landau correction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)

/-- The corrected field exponentiates to the gauge transform and obeys the
weighted value bound. At real inputs it belongs to the real Lie algebra. -/
def GaugeCorrectionFieldProperties (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) (K r : ℝ) : Prop :=
  (AverageHolo.moveC U₀ (aC S • A)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) =
    AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam) ∧
  (∀ μ x, vectorBlockSpacing S x * ‖correctedField S U₀ A lam μ x‖ ≤ 2 * K + 2 * r) ∧
  (∀ (G : GaugeGroup N) (_hG : G.LieInput),
    (∀ μ x, U₀ μ x ∈ G.carrier) → (∀ μ x, A μ x ∈ G.lie) →
    (∀ x, lam x ∈ G.lie) → ∀ μ x, correctedField S U₀ A lam μ x ∈ G.lie)

private lemma scaledCorrectionCoordinate_small (S : SeqDom) (x : Fine[S]) {Z : Mat} {b : ℝ}
    (h : vectorBlockSpacing S x * ‖Z‖ ≤ b) (hb : b ≤ (2 : ℝ)⁻¹ ^ 14) :
    ‖aC S • Z‖ ≤ (2 : ℝ)⁻¹ ^ 14 := by
  simp only [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  exact (mul_le_mul_of_nonneg_right (a0_le_correctionSpacing S x) (norm_nonneg _)).trans
    (h.trans hb)

private lemma scaledCorrectionNext (S : SeqDom) (U₀ : Cfg[S]) (lam : Scalars[S])
    (μ : Fin 4) (x : Fine[S]) :
    lam x + aC S • D0 (aC S) U₀ lam μ x =
      Ad (U₀ μ x) (lam (x + unit (SequenceAverages.N0 S) μ)) := by
  simp only [D0, Dfw, smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
  abel

/-- The coordinatewise logarithm has exactly the prescribed gauge transform as its exponential. -/
theorem correctedField_move_eq_gauge (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {K r : ℝ} (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hr : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (hLam : GaugeCorrectionBound S U₀ lam r) :
    (AverageHolo.moveC U₀ (aC S • A)).gauge (fun x => (expU (Complex.I • lam x))⁻¹) =
      AverageHolo.moveC U₀ (aC S • correctedField S U₀ A lam) := by
  funext μ x
  let l := lam x
  let a := aC S • A μ x
  let d := aC S • D0 (aC S) U₀ lam μ x
  have hChart := correctionLog_chart ((hLam.1 x).trans hr)
    (scaledCorrectionCoordinate_small S x (hA μ x) hK)
    (scaledCorrectionCoordinate_small S x (hLam.2.1 μ x) hr)
  have hExp : expU (Complex.I • correctionLog l a d) =
      expU (-(Complex.I • l)) * expU (Complex.I • a) * expU (Complex.I • (l + d)) := by
    apply Units.ext
    simp only [expU_val, Units.val_mul, correctionLog, smul_smul]
    rw [show Complex.I * (-Complex.I) = 1 by simp [Complex.I_mul_I], one_smul]
    exact exp_LogM (hChart.1.trans_lt (by norm_num))
  change (expU (Complex.I • l))⁻¹ * (expU (Complex.I • a) * U₀ μ x) *
      ((expU (Complex.I • lam (x + unit (SequenceAverages.N0 S) μ)))⁻¹)⁻¹ =
    expU (Complex.I • (aC S • ((aC S)⁻¹ • correctionLog l a d))) * U₀ μ x
  rw [inv_inv, expU_inv, smul_smul (aC S) (aC S)⁻¹, mul_inv_cancel₀ (aC_ne S), one_smul, hExp]
  rw [show l + d = Ad (U₀ μ x) (lam (x + unit (SequenceAverages.N0 S) μ)) from
    scaledCorrectionNext S U₀ lam μ x, ← Ad_smul]
  have hMove := BlockHolonomies.mul_expU (U₀ μ x)
    (Complex.I • lam (x + unit (SequenceAverages.N0 S) μ))
  simpa only [mul_assoc] using
    congrArg (fun v : GLN => expU (-(Complex.I • l)) * expU (Complex.I • a) * v) hMove

/-- With zero gauge parameter the corrected field is the original field. -/
theorem correctedField_zero (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S]) {K : ℝ}
    (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K) :
    correctedField S U₀ A 0 = A := by
  funext μ x
  let a := aC S • A μ x
  have ha : ‖Complex.I • a‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (scaledCorrectionCoordinate_small S x (hA μ x) hK).trans_lt
      (by linarith [Real.log_two_gt_d9])
  have h := map_zero (D0L (aC S) U₀)
  change D0 (aC S) U₀ 0 = 0 at h
  simp only [correctedField, h, Pi.zero_apply, smul_zero]
  have hLog : correctionLog 0 a 0 = a := by
    change (-Complex.I) • LogM (exp (-(Complex.I • (0 : Mat))) *
      exp (Complex.I • a) * exp (Complex.I • ((0 : Mat) + 0))) = a
    simp [LogM_exp ha, smul_smul, Complex.I_mul_I]
  rw [hLog]
  change (aC S)⁻¹ • (aC S • A μ x) = A μ x
  rw [smul_smul, inv_mul_cancel₀ (aC_ne S), one_smul]

/-- The corrected field satisfies the weighted value estimate. -/
theorem correctedField_weighted_bound (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {K r : ℝ} (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hr : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (hLam : GaugeCorrectionBound S U₀ lam r) (μ : Fin 4) (x : Fine[S]) :
    vectorBlockSpacing S x * ‖correctedField S U₀ A lam μ x‖ ≤ 2 * K + 2 * r := by
  let s := vectorBlockSpacing S x
  let a := aC S • A μ x
  let d := aC S • D0 (aC S) U₀ lam μ x
  have hChart := correctionLog_chart ((hLam.1 x).trans hr)
    (scaledCorrectionCoordinate_small S x (hA μ x) hK)
    (scaledCorrectionCoordinate_small S x (hLam.2.1 μ x) hr)
  have hNorm := norm_pos_iff.mpr (aC_ne S)
  change s * ‖(aC S)⁻¹ • correctionLog (lam x) a d‖ ≤ _
  rw [norm_smul, norm_inv]
  calc
    _ ≤ s * (‖aC S‖⁻¹ * (2 * ‖a‖ + 2 * ‖d‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hChart.2 (by positivity))
        (vectorBlockSpacing_pos S x).le
    _ = 2 * (s * ‖A μ x‖) + 2 * (s * ‖D0 (aC S) U₀ lam μ x‖) := by
      simp only [a, d, norm_smul]
      field_simp [hNorm.ne']
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hA μ x) (by norm_num))
      (mul_le_mul_of_nonneg_left (hLam.2.1 μ x) (by norm_num))

private lemma correctionLog_mem_lie {G : GaugeGroup N} (hG : G.LieInput) {l a d : Mat}
    (hl : l ∈ G.lie) (ha : a ∈ G.lie) (hld : l + d ∈ G.lie)
    (hls : ‖l‖ ≤ (2 : ℝ)⁻¹ ^ 14) (has : ‖a‖ ≤ (2 : ℝ)⁻¹ ^ 14)
    (hds : ‖d‖ ≤ (2 : ℝ)⁻¹ ^ 14) : correctionLog l a d ∈ G.lie := by
  let X : Fin 3 → Mat := ![-(Complex.I • l), Complex.I • a, Complex.I • (l + d)]
  let P := expU (X 0) * expU (X 1) * expU (X 2)
  have hP : (P : Mat) = exp (-(Complex.I • l)) * exp (Complex.I • a) *
      exp (Complex.I • (l + d)) := by
    simp [P, X, Units.val_mul]
  have hPmem : P ∈ G.carrier := by
    have h₀ := RelativeAverage.exp_mem_of_lie G (G.neg_mem_lie hl)
    have h₁ := RelativeAverage.exp_mem_of_lie G ha
    have h₂ := RelativeAverage.exp_mem_of_lie G hld
    exact G.carrier.mul_mem (G.carrier.mul_mem (by simpa [X, smul_neg] using h₀)
      (by simpa [X] using h₁)) (by simpa [X] using h₂)
  have hSum : ∑ i, ‖X i‖ < 1 / 10 := by
    rw [Fin.sum_univ_three]
    change ‖-(Complex.I • l)‖ + ‖Complex.I • a‖ + ‖Complex.I • (l + d)‖ < 1 / 10
    simp only [norm_smul, norm_neg, Complex.norm_I, one_mul]
    linarith [norm_add_le l d]
  have hClosed : IsClosed (lieCReal hG : Set Mat) := Submodule.closed_of_finiteDimensional _
  have hBracket : ∀ x ∈ lieCReal hG, ∀ y ∈ lieCReal hG, x * y - y * x ∈ lieCReal hG :=
    fun x hx y hy => G.commutator_mem_lieC hG hx hy
  have hX : ∀ i, X i ∈ lieCReal hG := by
    intro i
    fin_cases i
    · exact (G.lieCSubmodule hG).neg_mem ((G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC hl))
    · exact (G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC ha)
    · exact (G.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC hld)
  have hLie := BakerCampbellHausdorff.bchProd_mem_of_isScalarTower (𝕂 := ℂ) hClosed hBracket hX hSum
  have hProd : BakerCampbellHausdorff.expProd X = (P : Mat) := by
    simp [BakerCampbellHausdorff.expProd, List.ofFn_succ, P, X, Units.val_mul, mul_assoc]
  have hLog : LogM (P : Mat) ∈ G.lieC := by
    change BakerCampbellHausdorff.log1p ℂ ((P : Mat) - 1) ∈ lieCReal hG
    simpa only [BakerCampbellHausdorff.bchProd, hProd] using hLie
  have hCorr : correctionLog l a d = (-Complex.I) • LogM (P : Mat) := by rw [hP]; rfl
  have hChart := correctionLog_chart hls has hds
  have hNear : ‖(P : Mat) - 1‖ < 1 := by rw [hP]; exact hChart.1.trans_lt (by norm_num)
  have hNorm : ‖LogM (P : Mat)‖ < 1 / 4 := by
    have h := hChart.2
    rw [hCorr, norm_smul, norm_neg, Complex.norm_I, one_mul] at h
    linarith
  apply retained_lie_of_hermitian
  · rw [hCorr]
    exact (G.lieCSubmodule hG).smul_mem _ hLog
  · rw [hCorr, neg_smul]
    exact conjTranspose_neg_I_smul_LogM (G.unitary P hPmem) hNear hNorm

/-- The logarithm of the small transformed field has real Lie-algebra values at real inputs. -/
theorem correctedField_mem_lie (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {K r : ℝ} (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hr : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (hLam : GaugeCorrectionBound S U₀ lam r) {G : GaugeGroup N} (hG : G.LieInput)
    (hU : ∀ μ x, U₀ μ x ∈ G.carrier) (hALie : ∀ μ x, A μ x ∈ G.lie)
    (hLamLie : ∀ x, lam x ∈ G.lie) (μ : Fin 4) (x : Fine[S]) :
    correctedField S U₀ A lam μ x ∈ G.lie := by
  have hScaled := G.smul_mem_lie (hALie μ x) (a0 S)
  have hNext : lam x + aC S • D0 (aC S) U₀ lam μ x ∈ G.lie := by
    rw [scaledCorrectionNext]
    exact GaugeGroup.Ad_mem_lie (hU μ x) (hLamLie _)
  have h := correctionLog_mem_lie hG (hLamLie x) hScaled hNext ((hLam.1 x).trans hr)
    (scaledCorrectionCoordinate_small S x (hA μ x) hK)
    (scaledCorrectionCoordinate_small S x (hLam.2.1 μ x) hr)
  simpa only [aC, Complex.ofReal_inv, correctedField] using G.smul_mem_lie h (a0 S)⁻¹

/-- All the chart conclusions used in the correction fixed point. -/
theorem gaugeCorrectionFieldProperties (S : SeqDom) (U₀ : Cfg[S]) (A : Forms[S])
    (lam : Scalars[S]) {K r : ℝ} (hK : K ≤ (2 : ℝ)⁻¹ ^ 14) (hr : r ≤ (2 : ℝ)⁻¹ ^ 14)
    (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K)
    (hLam : GaugeCorrectionBound S U₀ lam r) : GaugeCorrectionFieldProperties S U₀ A lam K r :=
  ⟨correctedField_move_eq_gauge S U₀ A lam hK hr hA hLam,
    correctedField_weighted_bound S U₀ A lam hK hr hA hLam,
    fun _ hG hU hALie hLamLie => correctedField_mem_lie S U₀ A lam hK hr hA hLam hG hU hALie hLamLie⟩

end

end CoreLean.RetainedGauge
