module

public import CoreLean.PrincipalMatrixLogarithm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

/-! Analyticity of the integral logarithm on its slit-plane spectral domain. -/

namespace CoreLean.Logarithm

open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Ring Topology NNReal ENNReal

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
-- The resolvents on the unit segment admit a single geometric expansion radius.
/-- The principal matrix logarithm is complex analytic at every matrix whose
spectrum avoids the nonpositive real axis. -/
theorem principalLog_analyticAt {W : Mat} (hW : spectrum ℂ W ⊆ Complex.slitPlane) :
    AnalyticAt ℂ principalLog W := by
  let K := Icc (0 : ℝ) 1
  let segment (Z : Mat) (t : ℝ) : Mat := 1 + t • (Z - 1)
  let R (t : ℝ) : Mat := (segment W t)⁻¹ʳ
  have hUnit (t : ℝ) (ht : t ∈ K) : IsUnit (segment W t) := principalLog_segment_isUnit hW t ht
  have hCont (Z : Mat) : Continuous (segment Z) := continuous_const.add (continuous_id.smul continuous_const)
  have hR : ContinuousOn R K := by
    intro t ht
    have hInv : ContinuousAt Ring.inverse (segment W t) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt (hUnit t ht).unit
    exact (hInv.comp (hCont W).continuousAt).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hR.norm
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hBound (t : ℝ) (ht : t ∈ K) : ‖R t‖ ≤ M :=
    (hM₀ (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  let r : ℝ≥0 := ⟨M⁻¹, (inv_pos.mpr hM).le⟩
  let L (t : ℝ) : Mat →L[ℂ] Mat := (-t) • (ContinuousLinearMap.mul ℂ Mat) (R t)
  let P (t : ℝ) : Mat →L[ℂ] Mat := (ContinuousLinearMap.mul ℂ Mat).flip (R t)
  let coeff (n : ℕ) (t : ℝ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => Mat) Mat :=
    (P t).compContinuousMultilinearMap
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n Mat).compContinuousLinearMap fun _ => L t)
  let p : FormalMultilinearSeries ℂ Mat Mat := fun n => ∫ t : ℝ in 0..1, coeff n t
  let F (Z : Mat) : Mat := ∫ t : ℝ in 0..1, (segment Z t)⁻¹ʳ
  have hL (t : ℝ) (ht : t ∈ K) : ‖L t‖ ≤ M := by
    rw [show ‖L t‖ = t * ‖(ContinuousLinearMap.mul ℂ Mat) (R t)‖ by
      simp [L, norm_smul, Real.norm_of_nonneg ht.1]]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      ((ContinuousLinearMap.opNorm_mul_apply_le ℂ Mat _).trans (hBound t ht))
  have hP (t : ℝ) (ht : t ∈ K) : ‖P t‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun X => ?_
    exact (norm_mul_le X (R t)).trans_eq (mul_comm _ _) |>.trans
      (mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _))
  let C := M * max 1 ‖(1 : Mat)‖
  have hC : 0 ≤ C := mul_nonneg hM.le (zero_le_one.trans (le_max_left _ _))
  have hCoeff (n : ℕ) (t : ℝ) (ht : t ∈ K) : ‖coeff n t‖ ≤ C * M ^ n := by
    dsimp only [coeff]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hPre := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n Mat) (fun _ => L t)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hPre
    calc
      _ ≤ ‖P t‖ * (‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n Mat‖ * ‖L t‖ ^ n) :=
        mul_le_mul_of_nonneg_left hPre (norm_nonneg _)
      _ ≤ M * (max 1 ‖(1 : Mat)‖ * M ^ n) := by
        gcongr
        · exact hP t ht
        · exact ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
        · exact hL t ht
      _ = _ := (mul_assoc _ _ _).symm
  have hCoeffCont (n : ℕ) : ContinuousOn (coeff n) K := by
    have hLc : ContinuousOn L K := continuous_id.neg.continuousOn.smul
      ((ContinuousLinearMap.mul ℂ Mat).continuous.comp_continuousOn hR)
    have hPc : ContinuousOn P K :=
      ((ContinuousLinearMap.mul ℂ Mat).flip).continuous.comp_continuousOn hR
    have hPre : ContinuousOn (fun t =>
        (ContinuousMultilinearMap.mkPiAlgebraFin ℂ n Mat).compContinuousLinearMap (fun _ => L t)) K :=
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ n Mat).compContinuousLinearMapLRight).cont.comp_continuousOn
        (continuousOn_pi.2 fun _ => hLc)
    let comp := ContinuousLinearMap.compContinuousMultilinearMapL ℂ (fun _ : Fin n => Mat) Mat Mat
    exact (comp.continuous.comp_continuousOn hPc).clm_apply hPre
  have hPostTerm (n : ℕ) (t : ℝ) (X : Mat) :
      coeff n t (fun _ => X) = (L t X) ^ n * R t := by
    simp [coeff, P, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate]
  have hFact (X : Mat) (t : ℝ) (ht : t ∈ K) :
      segment (W + X) t = segment W t * (1 - L t X) := by
    have hLX : L t X = -(R t * (t • X)) := by simp [L]
    rw [hLX, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc,
      show segment W t * R t = 1 from Ring.mul_inverse_cancel _ (hUnit t ht), one_mul]
    dsimp only [segment]
    rw [add_assoc, ← smul_add]
    congr 2
    abel
  have hCoeffInt (n : ℕ) :=
    ContinuousOn.intervalIntegrable_of_Icc
      (E := ContinuousMultilinearMap ℂ (fun _ : Fin n => Mat) Mat)
      (μ := volume) zero_le_one (hCoeffCont n)
  have hpBound (n : ℕ) : ‖p n‖ ≤ C * M ^ n := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := coeff n) (C := C * M ^ n) (fun t ht => hCoeff n t (Ioc_subset_Icc_self
        (by simpa only [uIoc_of_le zero_le_one] using ht)))
    simpa only [p, sub_zero, abs_one, one_mul, mul_one] using H
  have hRad : (r : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound C
    intro n
    calc
      _ ≤ (C * M ^ n) * (r : ℝ) ^ n := mul_le_mul_of_nonneg_right (hpBound n) (by positivity)
      _ = C := by change (C * M ^ n) * (M⁻¹) ^ n = C; rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hM.ne', one_pow, mul_one]
  have hPower : HasFPowerSeriesOnBall F p W r := by
    refine ⟨hRad, ?_, ?_⟩
    · exact_mod_cast (inv_pos.mpr hM)
    · intro X hX
      have hX' : ‖X‖ < M⁻¹ := by
        rwa [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_coe_iff (norm_nonneg X)] at hX
      let δ := M * ‖X‖
      have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
      have hδ₁ : δ < 1 := by
        simpa only [δ, mul_inv_cancel₀ hM.ne'] using mul_lt_mul_of_pos_left hX' hM
      let f (n : ℕ) (t : ℝ) := coeff n t (fun _ => X)
      let b (n : ℕ) (_ : ℝ) := C * δ ^ n
      have hb : Summable (fun n : ℕ => C * δ ^ n) :=
        (summable_geometric_of_lt_one hδ₀ hδ₁).mul_left C
      have hNorm (n : ℕ) (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖f n t‖ ≤ b n t := by
        have ht' : t ∈ K := Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
        refine ((coeff n t).le_opNorm _).trans ?_
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, b, δ, mul_pow]
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hCoeff n t ht') (by positivity)
      have hSum (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
          HasSum (fun n => f n t) (segment (W + X) t)⁻¹ʳ := by
        have ht' : t ∈ K := Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using ht)
        have hGeo : ‖L t X‖ < 1 := ((L t).le_opNorm X).trans_lt
          ((mul_le_mul_of_nonneg_right (hL t ht') (norm_nonneg _)).trans_lt hδ₁)
        have H := (summable_geometric_of_norm_lt_one hGeo).hasSum
        change HasSum (fun n : ℕ => (L t X) ^ n) (↑(Units.oneSub (L t X) hGeo)⁻¹ : Mat) at H
        rw [← NormedRing.inverse_one_sub _ hGeo] at H
        rw [hFact X t ht', Ring.inverse_mul (Or.inl (hUnit t ht'))]
        simpa only [f, hPostTerm, P, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', R]
          using (P t).hasSum H
      have hInt := intervalIntegral.hasSum_integral_of_dominated_convergence
        (μ := volume) (a := 0) (b := 1) b
        (fun n => by
          rw [uIoc_of_le zero_le_one]
          exact (((ContinuousMultilinearMap.apply ℂ _ Mat (fun _ => X)).continuous.comp_continuousOn
            (hCoeffCont n)).mono (Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        (fun n => ae_of_all _ (hNorm n)) (ae_of_all _ fun _ _ => hb)
        (intervalIntegrable_const (c := ∑' n, C * δ ^ n)) (ae_of_all _ hSum)
      have hEval (n : ℕ) : p n (fun _ => X) = ∫ t : ℝ in 0..1, f n t := by
        dsimp only [p, f]
        rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
        exact ContinuousMultilinearMap.integral_apply (hCoeffInt n).1 _
      change HasSum (fun n => ∫ t : ℝ in 0..1, f n t) (F (W + X)) at hInt
      simpa only [hEval] using hInt
  have hSub : AnalyticAt ℂ (fun Z : Mat => Z - 1) W := analyticAt_id.fun_sub analyticAt_const
  have hAnalytic := hSub.fun_mul hPower.analyticAt
  apply AnalyticAt.congr hAnalytic
  filter_upwards [Metric.ball_mem_nhds W (inv_pos.mpr hM)] with Z hZ
  have hX : ‖Z - W‖ < M⁻¹ := by simpa only [Metric.mem_ball, dist_eq_norm] using hZ
  have hUnitZ (t : ℝ) (ht : t ∈ K) : IsUnit (segment Z t) := by
    have hSmall : ‖L t (Z - W)‖ < 1 := ((L t).le_opNorm _).trans_lt
      ((mul_le_mul_of_nonneg_right (hL t ht) (norm_nonneg _)).trans_lt (by
        simpa only [mul_inv_cancel₀ hM.ne'] using mul_lt_mul_of_pos_left hX hM))
    have H := (hUnit t ht).mul (Units.oneSub (L t (Z - W)) hSmall).isUnit
    change IsUnit (segment W t * (1 - L t (Z - W))) at H
    rwa [← hFact (Z - W) t ht, show W + (Z - W) = Z by abel] at H
  have hRZ : ContinuousOn (fun t => (segment Z t)⁻¹ʳ) K := by
    intro t ht
    have hInv : ContinuousAt Ring.inverse (segment Z t) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt (hUnitZ t ht).unit
    exact (hInv.comp (hCont Z).continuousAt).continuousWithinAt
  have hIntZ : IntervalIntegrable (fun t => (segment Z t)⁻¹ʳ) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le zero_le_one] using hRZ
  change (Z - 1) * F Z = principalLog Z
  exact ((ContinuousLinearMap.mul ℝ Mat (Z - 1)).intervalIntegral_comp_comm hIntZ).symm

end

end CoreLean.Logarithm
