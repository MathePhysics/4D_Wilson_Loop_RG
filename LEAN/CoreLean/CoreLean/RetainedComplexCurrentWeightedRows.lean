module

public import CoreLean.RetainedComplexCurrentAverageDifference
public import CoreLean.RetainedComplexCurrentTransport

@[expose] public section

/-! Weighted bounds for the variations of the actual averages. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet LayerBump
  PairConcrete WalkLocal SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (S : SeqDom)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Layer" => LBond S → Mat
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The reciprocal of a positive determining-block weight has the same rate. -/
theorem complexCurrent_reciprocal_weight {δ : ℝ} {w : Bp S → ℝ}
    (hw : RetainedAverageWeight S δ w) :
    RetainedAverageWeight S δ (fun y => (w y)⁻¹) := by
  refine ⟨fun y => inv_pos.mpr (hw.1 y), fun y z => ?_⟩
  change (w y)⁻¹ ≤ Real.exp (δ / 8 * dB S y z) * (w z)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (hw.1 z), inv_mul_eq_div, div_le_iff₀ (hw.1 y)]
  simpa only [dB, S.dF_comm z.val y.val] using hw.2 z y

/-- The constant determining-block weight has every nonnegative rate. -/
theorem complexCurrent_constant_weight {δ : ℝ} (hδ : 0 ≤ δ) :
    RetainedAverageWeight S δ (fun _ => 1) := by
  refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
  rw [mul_one, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (mul_nonneg (by positivity) (dB_nonneg S y z))

/-- Comparing a site weight with a row weight at a bond read by that
row also compares their physical first-order scales. -/
theorem complexCurrent_weighted_row_link
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {δ : ℝ} (hδ : 0 ≤ δ)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (U : Cfg) (b : LBond S) (A : Form) {e : Fine × Fin 4}
    (he : e ∈ layerAverageSupport S b) :
    w (layerInitialCenter b) * (b.ac * ‖A e.2 e.1‖) ≤
      retainedAverageWeightLoss S δ * landauFieldNorm U w A := by
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hWeight := (retainedAverage_weight_comparison hδ hRM' hw (σ := -1) (by norm_num) b e he).2
  have hSample : retainedAverageFineWeight S w (-1) e.1 * ‖A e.2 e.1‖ ≤ landauFieldNorm U w A :=
    (landauValue_sample_le w (-1) A e.2 e.1).trans (le_max_left _ _)
  have hLoss : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  calc
    _ = retainedAverageLayerWeight S w (-1) b * ‖A e.2 e.1‖ := by
      rw [retainedAverageLayerWeight, neg_neg, Real.rpow_one, mul_assoc]
    _ ≤ (retainedAverageWeightLoss S δ * retainedAverageFineWeight S w (-1) e.1) * ‖A e.2 e.1‖ :=
      mul_le_mul_of_nonneg_right hWeight (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSample hLoss

/-- Weighted layer averages of a field supported on one fine bond. -/
theorem complexCurrent_probe_row_bound
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (P : Form → Layer) (q : LBond S → ℝ)
    (hRow : ∀ (b : LBond S) (B : Form),
      q b * ‖P B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    (∑ b, w (layerInitialCenter b) * b.ac * (q b * ‖P (sgl S i x Z) b‖)) ≤
      (24 * retainedAverageWeightLoss S δ * R) *
        (a0 S ^ 4 * retainedAverageFineWeight S w 3 x * ‖Z‖) := by
  classical
  let B := sgl S i x Z
  let T := layerAveragesThrough S x i
  let W (b : LBond S) := w (layerInitialCenter b) * b.ac
  let K := retainedAverageWeightLoss S δ
  let p := retainedAverageFineWeight S w 3 x
  have hRM' : 4 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hW (b : LBond S) : 0 ≤ W b := mul_nonneg (hw.1 _).le b.ac_pos.le
  have hB (e : Fine × Fin 4) : ‖B e.2 e.1‖ = if e = (x, i) then ‖Z‖ else 0 := by
    obtain ⟨y, μ⟩ := e
    by_cases hm : μ = i <;> by_cases hx : y = x <;> simp [B, sgl, hm, hx]
  have hMass (b : LBond S) :
      (∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖) = if b ∈ T then ‖Z‖ else 0 := by
    simp only [hB, Finset.sum_ite_eq', T, layerAveragesThrough, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hFac (b : LBond S) : W b * (((S.L : ℝ)^b.scale)^4)⁻¹ =
      a0 S ^ 4 * retainedAverageLayerWeight S w 3 b := by
    have hb : b.ac = (S.L : ℝ)^b.scale * a0 S := rfl
    unfold W retainedAverageLayerWeight
    rw [Real.rpow_neg b.ac_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hb]
    field_simp
    <;> ring
  have hK : 0 ≤ K := by unfold K retainedAverageWeightLoss; positivity
  have hp : 0 ≤ p := by
    unfold p retainedAverageFineWeight
    exact mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  calc
    _ ≤ ∑ b, W b * (R * (((S.L : ℝ)^b.scale)^4)⁻¹ * (if b ∈ T then ‖Z‖ else 0)) := by
      refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hW b)
      simpa only [hMass] using hRow b B
    _ = ∑ b ∈ T, W b * (R * (((S.L : ℝ)^b.scale)^4)⁻¹ * ‖Z‖) := by
      simp only [mul_ite, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ _ ∈ T, R * a0 S ^ 4 * (K * p) * ‖Z‖ := by
      refine Finset.sum_le_sum fun b hb => ?_
      have h := (retainedAverage_weight_comparison hδ hRM' hw (σ := 3) (by norm_num) b (x, i)
        (Finset.mem_filter.mp hb).2).2
      calc
        _ = R * (W b * (((S.L : ℝ)^b.scale)^4)⁻¹) * ‖Z‖ := by ring
        _ = R * a0 S ^ 4 * retainedAverageLayerWeight S w 3 b * ‖Z‖ := by rw [hFac]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _)
    _ ≤ 24 * (R * a0 S ^ 4 * (K * p) * ‖Z‖) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast layerAveragesThrough_card_le S (by omega : 2 * S.L ≤ _) x i) (by positivity)
    _ = _ := by unfold K p; ring

/-- If the moved-row difference has the inverse row weight, its action on
the transported test field is bounded by the reciprocal-weight data norm. -/
theorem complexCurrent_test_average_difference_norm
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U : Cfg) (hU : LatticeKappa.IsGField G U)
    {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (P : Form →ₗ[ℂ] Layer)
    (hRow : ∀ (b : LBond S) (B : Form),
      w (layerInitialCenter b) * ‖P B b‖ ≤ R * (((S.L : ℝ)^b.scale)^4)⁻¹ *
        ∑ e ∈ layerAverageSupport S b, ‖B e.2 e.1‖)
    (ν : Layer) :
    currentDataNorm (P (complexCurrentTestField S U ν)) ≤
      (24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R) *
        complexCurrentWeightedDataNorm S (fun y => (w y)⁻¹) ν := by
  have hF : complexCurrentTestField S U ν = ∑ c, singleBump S U c (ν c) := by
    funext i x
    simp only [complexCurrentTestField, field, singleBump, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  rw [hF, map_sum]
  simp only [currentDataNorm, Finset.sum_apply]
  let K := 24 * 1280 * retainedAverageWeightLoss S δ ^ 2 * R
  have hColumn (c : LBond S) (Z : Mat) :
      (∑ b, b.ac * ‖P (singleBump S U c Z) b‖) ≤
        K * (((w (layerInitialCenter c))⁻¹ * c.ac) * ‖Z‖) := by
    have h := complexCurrent_column_bound S hRM U hU hR hδ
      (complexCurrent_reciprocal_weight S hw) (fun F b => P F b) (fun b => w (layerInitialCenter b))
      hRow c Z
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun b _ => ?_
    change b.ac * ‖P (singleBump S U c Z) b‖ =
      (w (layerInitialCenter b))⁻¹ * b.ac * (w (layerInitialCenter b) * ‖P (singleBump S U c Z) b‖)
    field_simp [(hw.1 _).ne']
  calc
    _ ≤ ∑ b, ∑ c, b.ac * ‖P (singleBump S U c (ν c)) b‖ := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) b.ac_pos.le
    _ = ∑ c, ∑ b, b.ac * ‖P (singleBump S U c (ν c)) b‖ := Finset.sum_comm
    _ ≤ ∑ c, K * (((w (layerInitialCenter c))⁻¹ * c.ac) * ‖ν c‖) :=
      Finset.sum_le_sum fun c _ => hColumn c (ν c)
    _ = _ := by simp only [complexCurrentWeightedDataNorm, Finset.mul_sum, K]

end

end CoreLean.RetainedVariational
