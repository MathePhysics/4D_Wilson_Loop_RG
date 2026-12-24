module

public import CoreLean.RetainedConstraintRemainderKernel
public import CoreLean.RetainedConstraintRemainderTaylor
public import CoreLean.RetainedConstraintRemainderTranspose

@[expose] public section

/-! Passage from the local bonding charts to the retained weighted estimates. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet MultiscaleAverages
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logUnit" => (fun U : Matˣ => LogM (U : Mat))
local notation "Q[" U "," c "]" => (fun (A B : Forms) => C2 S (fun _ => True) logUnit U A B c)
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "t[" A "]" => (S.L : ℝ) * V[A]
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "Kvol[" c "]" => ((a0 S)^4 / (LBond.ac c)^4)

private theorem norm_nonneg_of_weight (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (A : Forms) :
    0 ≤ landauValueNorm w (-1) A := by
  apply Real.sSup_nonneg
  rintro z ⟨i, x, rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
    (norm_nonneg _)

theorem constraintSize_nonneg (A : Forms) : 0 ≤ t[A] :=
  mul_nonneg (Nat.cast_nonneg _) (norm_nonneg_of_weight _ (fun _ => zero_le_one) A)

theorem constraintSize_le_on_support (hRM : 2 * (S.L : ℝ) ≤ RM)
    (A : Forms) (c : LBond S) (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c) :
    c.ac * ‖A b.2 b.1‖ ≤ t[A] := by
  apply RetainedGauge.gauge_layer_support_values S hRM A _ c b hb
  intro j hj i x hx
  have hs : j ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x j).1 (S.mem_toDomSeq_Ω.mpr hx)
  have hv := landauValue_sample_le (fun _ => 1) (-1) A i x
  simp only [landauSiteWeight, neg_neg, Real.rpow_one, one_mul] at hv
  have hsp : vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
    simp only [vectorBlockSpacing, sp, mul_comm]
  rw [hsp] at hv
  exact (mul_le_mul_of_nonneg_right (S.sp_mono hs) (norm_nonneg _)).trans hv

private theorem rowWeight_pos {w : Bp S → ℝ} {δ : ℝ} (hw : RetainedAverageWeight S δ w)
    (c : LBond S) : 0 < retainedAverageLayerWeight S w (-1) c :=
  mul_pos (hw.1 _) (Real.rpow_pos_of_pos c.ac_pos _)

private theorem constraintWeighted_le_on_support {w : Bp S → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hw : RetainedAverageWeight S δ w) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (B : Forms) (c : LBond S) (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c) :
    ‖B b.2 b.1‖ ≤ retainedAverageWeightLoss S δ * landauValueNorm w (-1) B /
      retainedAverageLayerWeight S w (-1) c := by
  rw [le_div_iff₀ (rowWeight_pos hw c), mul_comm ‖B b.2 b.1‖]
  have h := (retainedAverage_weight_comparison (S := S) hδ hRM hw (by norm_num : |(-1 : ℝ)| ≤ 3) c b hb).2
  refine (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (landauValue_sample_le w (-1) B b.2 b.1)
    (by unfold retainedAverageWeightLoss; positivity)

private theorem constraintRow_norm (U : Cfg) (c : LBond S) (A : Forms) :
    ‖constraintRemainderRow U c A‖ = ‖RemainderLink.Cseq S (fun _ => True) logUnit U c A‖ / c.ac := by
  rw [constraintRemainderRow, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le,
    div_eq_mul_inv, mul_comm]

private theorem constraintRow_derivative_norm (U : Cfg) (c : LBond S) (A B : Forms) :
    ‖fderiv ℂ (constraintRemainderRow U c) A B‖ =
      ‖fderiv ℂ (RemainderLink.Cseq S (fun _ => True) logUnit U c) A B‖ / c.ac := by
  rw [constraintRemainderRow_deriv, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg c.ac_pos.le, div_eq_mul_inv, mul_comm]

/-- Bounds on the actual supported rows at a fixed regular background. -/
structure ConstraintRemainderRowBounds (U : Cfg) (ε C₂ C₃ C_Q C_K : ℝ) : Prop where
  local_value : ∀ (c : LBond S) A B,
    (∀ b ∈ layerAverageSupport S c, A b.2 b.1 = B b.2 b.1) →
    constraintRemainderRow U c A = constraintRemainderRow U c B
  analytic_zero : ∀ c : LBond S, AnalyticAt ℂ (remMap S (fun _ => True) logUnit U c) 0
  analytic : ∀ (c : LBond S) (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    AnalyticAt ℂ (constraintRemainderRow U c) A
  value : ∀ (c : LBond S) (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ‖constraintRemainderRow U c A‖ ≤ C₂ * t ^ 2 / c.ac
  derivative : ∀ (c : LBond S) (A B : Forms) t m, 0 ≤ t → t ≤ ε → 0 ≤ m →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    (∀ b ∈ layerAverageSupport S c, ‖B b.2 b.1‖ ≤ m) →
    ‖fderiv ℂ (constraintRemainderRow U c) A B‖ ≤ C₃ * m * t
  derivative_single : ∀ (c : LBond S) (A : Forms) t, 0 ≤ t → t ≤ ε →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ∀ i x (Z : Mat), ‖fderiv ℂ (constraintRemainderRow U c) A (sgl S i x Z)‖ ≤
    (if (x,i) ∈ layerAverageSupport S c then C_K * Kvol[c] * ‖Z‖ else 0) * t
  quadratic_single : ∀ (c : LBond S) (A : Forms) t, 0 ≤ t →
    (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
    ∀ i x (Z : Mat), ‖Q[U,c] (sgl S i x Z) A‖ ≤
      if (x,i) ∈ layerAverageSupport S c then C_Q * t * Kvol[c] * ‖Z‖ else 0

theorem constraintRemainderRowBounds_of_level_data (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε C₂ C₃ C_Q C_K : ℝ, 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
    ∀ (S : SeqDom), hS S = h → ∀ (U : Config N (SequenceAverages.N0 S)),
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    (∀ c : LBond S, LayerAverageLevelData S U c ε) →
    ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K := by
  obtain ⟨εA, hεA, hAnalytic⟩ := constraintRemainder_row_analytic (N := N) h hh
  obtain ⟨εR, C₂, hεR, hC₂, hValue⟩ := RetainedGauge.relative_remainder_bound_of_level_data (N := N) h hh
  obtain ⟨εD, C₃, C_K, hεD, hC₃, hC_K, hKernel⟩ := constraintRemainder_row_kernel (N := N) h hh
  obtain ⟨εL, hεL, hLocal⟩ := retainedAverage_local_of_level_data (N := N) h hh
  obtain ⟨εQ, C_Q, hεQ, hC_Q, hProbe⟩ := C2_single_le_of_small_level_data_uniform (N := N) h hh
  let ε := min (min εA εR) (min εD (min εL εQ))
  have hε : 0 < ε := lt_min (lt_min hεA hεR) (lt_min hεD (lt_min hεL hεQ))
  have hA : ε ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hR : ε ≤ εR := (min_le_left _ _).trans (min_le_right _ _)
  have hD : ε ≤ εD := (min_le_right _ _).trans (min_le_left _ _)
  have hL : ε ≤ εL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hQ : ε ≤ εQ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε, C₂, C₃, C_Q, C_K, hε, hC₂, hC₃, hC_Q, hC_K, ?_⟩
  intro S hSame U hn d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c A B hAB
    have hLoc := hLocal S hSame U hn hε.le hL d 2 le_rfl
    have hSupp : ∀ b ∈ layerAverageSupport S c, ‖(A - B) b.2 b.1‖ ≤ 0 := by
      intro b hb
      simp [hAB b hb]
    have hLin := hLoc.sup_bound (A - B) c 0 le_rfl hSupp
    simp only [map_sub, Pi.sub_apply, mul_zero, norm_le_zero_iff, sub_eq_zero] at hLin
    change (c.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U c A =
      (c.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) logUnit U c B
    simp only [RemainderLink.Cseq, RemainderLink.Lseq_apply, hLin]
    rw [layer_remMap_congr_support S U c hn A B hAB]
  · intro c
    have hC := hAnalytic S hSame U c hn ε hε.le hA (d c) 0 0 le_rfl (hε.le.trans hA) (by simp)
    have heq : remMap S (fun _ => True) logUnit U c = fun A =>
        RemainderLink.Cseq S (fun _ => True) logUnit U c A +
          RemainderLink.Lseq S (fun _ => True) logUnit U c A := by
      funext A
      simp [RemainderLink.Cseq]
    rw [heq]
    exact hC.add ((RemainderLink.Lseq S (fun _ => True) logUnit U c).analyticAt 0)
  · intro c A t ht hte hAt
    exact (hAnalytic S hSame U c hn ε hε.le hA (d c) A t ht (hte.trans hA) hAt).fun_const_smul
      (c := (c.ac : ℂ)⁻¹)
  · intro c A t ht hte hAt
    rw [constraintRow_norm]
    exact div_le_div_of_nonneg_right (hValue S hSame U c hn ε hε.le hR (d c) A t ht (hte.trans hR) hAt)
      c.ac_pos.le
  · intro c A B t m ht hte hm hAt hBt
    have h := (hKernel S hSame U c hn ε hε.le hD (d c) A t ht (hte.trans hD) hAt).1 B m hm hBt
    rw [constraintRow_derivative_norm, div_le_iff₀ c.ac_pos]
    exact h.trans_eq (by ring)
  · intro c A t ht hte hAt i x Z
    have h := (hKernel S hSame U c hn ε hε.le hD (d c) A t ht (hte.trans hD) hAt).2 i x Z
    rw [constraintRow_derivative_norm, div_le_iff₀ c.ac_pos]
    refine h.trans_eq ?_
    split_ifs <;> ring
  · intro c A t ht hAt i x Z
    have h := (hProbe S hSame U c hn hε.le hQ (d c)).2 A i x Z (t / c.ac)
      (div_nonneg ht c.ac_pos.le) (fun b hb =>
        (le_div_iff₀ c.ac_pos).2 ((mul_comm _ _).trans_le (hAt b hb)))
    refine h.trans_eq ?_
    split_ifs
    · field_simp [c.ac_pos.ne'] <;> ring
    · rfl

private theorem layerRemainder_analytic {ΩD : Set Torus} {U : Cfg} {ε C₂ C₃ C_Q C_K : ℝ}
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (hRM : 2 * (S.L : ℝ) ≤ RM) (A : Forms) (hA : t[A] ≤ ε) :
    AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A :=
  analyticAt_pi_iff.2 fun c => hChart.analytic c.val A _ (constraintSize_nonneg A) hA
    (constraintSize_le_on_support hRM A c.val)

private theorem layerRemainder_derivative {ΩD : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A) (B : Forms) (c : Layer[ΩD]) :
    fderiv ℂ (retainedConstraintRemainder ΩD U) A B c =
    fderiv ℂ (constraintRemainderRow U c.val) A B := by
  exact (congrArg (fun D : Forms →L[ℂ] Mat => D B) (fderiv_apply h.differentiableAt c)).symm

private theorem layerCubic_derivative {ΩD : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A) (B : Forms) (c : Layer[ΩD]) :
    fderiv ℂ (retainedConstraintCubic ΩD U) A B c =
    fderiv ℂ (fun Y => constraintRemainderRow U c.val Y - Q[U,c.val] Y Y) A B := by
  have hQ : DifferentiableAt ℂ (fun Y => retainedConstraintQuadratic ΩD U Y Y) A :=
    differentiableAt_pi.2 fun c => constraintQuadraticRow_differentiableAt U c.val A
  exact (congrArg (fun D : Forms →L[ℂ] Mat => D B)
    (fderiv_apply (h.differentiableAt.sub hQ) c)).symm

private theorem weighted_direction_bounds {ΩD : Set Torus} {U : Cfg} {ε C₂ C₃ C_Q C_K : ℝ}
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (hε : 0 < ε) (hC₃ : 0 ≤ C₃) {δ : ℝ} (hδ : 0 ≤ δ) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A B : Forms) (c : Layer[ΩD]) :
    (t[A] < ε → retainedAverageLayerWeight S w (-1) c.val *
      ‖fderiv ℂ (retainedConstraintRemainder ΩD U) A B c‖ ≤
      C₃ * S.L * retainedAverageWeightLoss S δ * V[A] * landauValueNorm w (-1) B) ∧
    (retainedAverageLayerWeight S w (-1) c.val * ‖(2 : ℂ) • Q[U,c.val] A B‖ ≤
      C₃ * S.L * retainedAverageWeightLoss S δ * V[A] * landauValueNorm w (-1) B) ∧
    (t[A] ≤ ε / 2 → retainedAverageLayerWeight S w (-1) c.val *
      ‖fderiv ℂ (retainedConstraintCubic ΩD U) A B c‖ ≤ (2 * (S.L : ℝ) / ε) *
      (C₃ * S.L * retainedAverageWeightLoss S δ) * V[A] ^ 2 * landauValueNorm w (-1) B) := by
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith [Nat.cast_nonneg (α := ℝ) S.L]
  let q := retainedAverageLayerWeight S w (-1) c.val
  let loss := retainedAverageWeightLoss S δ
  let M := landauValueNorm w (-1) B
  let m := loss * M / q
  have hq : 0 < q := rowWeight_pos hw c.val
  have hLoss : 0 ≤ loss := by dsimp [loss, retainedAverageWeightLoss]; positivity
  have hm : 0 ≤ m := div_nonneg (mul_nonneg hLoss (norm_nonneg_of_weight w (fun _ => (hw.1 _).le) B)) hq.le
  have hEq : q * m = loss * M := by dsimp only [m]; field_simp [hq.ne']
  have hB := constraintWeighted_le_on_support hδ hw hRM B c.val
  have hA := constraintSize_le_on_support hRM₂ A c.val
  have hPoint := hChart.derivative c.val A B (t[A]) m (constraintSize_nonneg A)
  have hRay := constraintRemainderRow_chart_bounds U c.val A B (hChart.analytic_zero c.val)
    hε (constraintSize_nonneg A) (mul_nonneg hC₃ hm) hA
    (fun Y u hu heu hY => ⟨hChart.analytic c.val Y u hu heu hY,
      hChart.derivative c.val Y B u m hu heu hm hY hB⟩)
  have hFactor : q * (C₃ * m * t[A]) = C₃ * S.L * loss * V[A] * M := by
    calc
      _ = (q * m) * (C₃ * t[A]) := by ring
      _ = _ := by rw [hEq]; ring
  refine ⟨fun hSmall => ?_, ?_, fun hSmall => ?_⟩
  · rw [layerRemainder_derivative (layerRemainder_analytic hChart hRM₂ A hSmall.le)]
    exact (mul_le_mul_of_nonneg_left (hPoint hSmall.le hm hA hB) hq.le).trans_eq hFactor
  · exact (mul_le_mul_of_nonneg_left hRay.1 hq.le).trans_eq hFactor
  · have hε' : t[A] ≤ ε := by linarith
    rw [layerCubic_derivative (layerRemainder_analytic hChart hRM₂ A hε')]
    refine (mul_le_mul_of_nonneg_left (hRay.2 hSmall) hq.le).trans_eq ?_
    change q * (2 * (C₃ * m) * t[A] ^ 2 / ε) = (2 * S.L / ε) * (C₃ * S.L * loss) * V[A] ^ 2 * M
    calc
      _ = (q * m) * (2 * C₃ * t[A] ^ 2 / ε) := by ring
      _ = _ := by rw [hEq]; ring

private theorem remainder_transpose_bounds {ΩD : Set Torus} {U : Cfg} {ε η C₂ C₃ C_Q C_K : ℝ}
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (hη : 0 < η) (hηε : η ≤ ε) (hK : 0 ≤ C_K) (hRM : 2 * (S.L : ℝ) ≤ RM)
    (A : Forms) (hSmall : t[A] ≤ η / 2) (μ : Layer[ΩD] → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ M) :
    landauValueNorm (fun _ => 1) (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (retainedConstraintRemainder ΩD U) A).toLinearMap μ) ≤
      16 * (N : ℝ) * C_K * S.L * V[A] * M ∧
    landauValueNorm (fun _ => 1) (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (retainedConstraintCubic ΩD U) A).toLinearMap μ) ≤
      (2 * (S.L : ℝ) / η) * (16 * (N : ℝ) * C_K * S.L) * V[A] ^ 2 * M := by
  have hεA : t[A] ≤ ε := by linarith
  have ht := constraintSize_nonneg A
  have hAn := layerRemainder_analytic (ΩD := ΩD) hChart hRM A hεA
  constructor
  · refine (retainedConstraintTranspose_of_kernel ΩD _ hRM (mul_nonneg hK ht) ?_ μ hM hμ).trans_eq ?_
    · intro i x Z c
      have h := hChart.derivative_single c.val A _ ht hεA (constraintSize_le_on_support hRM A c.val) i x Z
      change ‖fderiv ℂ (retainedConstraintRemainder ΩD U) A (sgl S i x Z) c‖ ≤ _
      rw [layerRemainder_derivative hAn]
      refine h.trans_eq ?_
      split_ifs <;> ring
    · ring
  · have hc : 0 ≤ 2 * C_K * t[A] ^ 2 / η := by positivity
    refine (retainedConstraintTranspose_of_kernel ΩD _ hRM hc ?_ μ hM hμ).trans_eq ?_
    · intro i x Z c
      let K : ℝ := if (x,i) ∈ layerAverageSupport S c.val then C_K * Kvol[c.val] * ‖Z‖ else 0
      have hK₀ : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
      have h := constraintRemainderRow_chart_bounds U c.val A (sgl S i x Z)
        (hChart.analytic_zero c.val) hη ht hK₀ (constraintSize_le_on_support hRM A c.val)
        (fun Y u hu huu hY => ⟨hChart.analytic c.val Y u hu (huu.trans hηε) hY,
          hChart.derivative_single c.val Y u hu (huu.trans hηε) hY i x Z⟩)
      change ‖fderiv ℂ (retainedConstraintCubic ΩD U) A (sgl S i x Z) c‖ ≤ _
      rw [layerCubic_derivative hAn]
      refine (h.2 hSmall).trans_eq ?_
      dsimp only [K]
      split_ifs <;> ring
    · ring

private theorem quadratic_transpose_bound {ΩD : Set Torus} {U : Cfg} {ε C₂ C₃ C_Q C_K : ℝ}
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K) (hQ : 0 ≤ C_Q)
    (hRM : 2 * (S.L : ℝ) ≤ RM) (A : Forms) (μ : Layer[ΩD] → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ M) :
    landauValueNorm (fun _ => 1) (-3) (retainedConstraintTranspose ΩD
      ((2 : ℂ) • LinearMap.pi fun c : Layer[ΩD] => (LinearMap.proj c.val).comp
        (C2 S (fun _ => True) logUnit U A)) μ) ≤ 32 * (N : ℝ) * C_Q * S.L * V[A] * M := by
  have ht := constraintSize_nonneg A
  have hK : 0 ≤ 2 * C_Q * t[A] := by positivity
  refine (retainedConstraintTranspose_of_kernel ΩD _ hRM hK ?_ μ hM hμ).trans_eq ?_
  · intro i x Z c
    change ‖(2 : ℂ) • C2 S (fun _ => True) logUnit U A (sgl S i x Z) c.val‖ ≤ _
    rw [RemainderLink.C2_symm S (fun _ => True) logUnit U c.val
      (hChart.analytic_zero c.val).contDiffAt A (sgl S i x Z), norm_smul, Complex.norm_two]
    have h := hChart.quadratic_single c.val A _ ht (constraintSize_le_on_support hRM A c.val) i x Z
    refine (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq ?_
    split_ifs <;> ring
  · ring

/-- Assemble the complete weighted and transpose estimates over the retained layer. -/
theorem retainedConstraintRemainderAt_of_row_bounds (ΩD : Set Torus) {U : Cfg}
    {δ ε η C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε) (hη : 0 < η) (hηε : η ≤ ε)
    (hC₃ : 0 ≤ C₃) (hC_Q : 0 ≤ C_Q) (hC_K : 0 ≤ C_K) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K) :
    RetainedConstraintRemainderAt ΩD U δ ε η C₂ C₃ C_Q C_K := by
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith [Nat.cast_nonneg (α := ℝ) S.L]
  refine ⟨?_, fun c A B h => hChart.local_value c.val A B h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    exact layerRemainder_analytic hChart hRM₂ A hA.le
  · intro c A h
    unfold retainedConstraintRemainder
    rw [constraintRemainder_row_zero_scale U c.val A h, smul_zero]
  · intro X Y
    funext c
    exact RemainderLink.C2_symm S (fun _ => True) logUnit U c.val
      (hChart.analytic_zero c.val).contDiffAt X Y
  · intro A hA c
    change retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖constraintRemainderRow U c.val A‖ ≤ _
    have h := hChart.value c.val A _ (constraintSize_nonneg A) hA.le
      (constraintSize_le_on_support hRM₂ A c.val)
    simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
    refine (mul_le_mul_of_nonneg_left h c.val.ac_pos.le).trans_eq ?_
    field_simp [c.val.ac_pos.ne']
  · intro w hw A B hA c
    exact (weighted_direction_bounds hChart hε hC₃ hδ hRM w hw A B c).1 hA
  · intro w hw A B c
    exact (weighted_direction_bounds hChart hε hC₃ hδ hRM w hw A B c).2.1
  · intro w hw A B hA c
    exact (weighted_direction_bounds hChart hε hC₃ hδ hRM w hw A B c).2.2 hA
  · intro T μ M hT hM hμ
    exact (remainder_transpose_bounds hChart hη hηε hC_K hRM₂ T hT μ hM hμ).1
  · intro X μ M hM hμ
    exact quadratic_transpose_bound hChart hC_Q hRM₂ X μ hM hμ
  · intro T μ M hT hM hμ
    exact (remainder_transpose_bounds hChart hη hηε hC_K hRM₂ T hT μ hM hμ).2

end

end CoreLean.WalkLocal
