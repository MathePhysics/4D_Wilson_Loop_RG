import CoreLean.Logarithm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The integral logarithm of a complex matrix on the slit-plane domain. -/

namespace CoreLean.Logarithm

open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Ring Topology

noncomputable section

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The logarithm along the straight segment from the identity to the matrix. -/
def principalLog (W : Mat) : Mat :=
  ∫ t : ℝ in 0..1, (W - 1) * (1 + t • (W - 1))⁻¹ʳ

/-- The principal logarithm of the identity vanishes. -/
@[simp]
theorem principalLog_one : principalLog (1 : Mat) = 0 := by
  simp [principalLog]

/-- The series chart lies in the slit-plane domain. -/
theorem principalLog_domain_of_norm_lt_one [NeZero N] {W : Mat} (hW : ‖W - 1‖ < 1) :
    spectrum ℂ W ⊆ Complex.slitPlane := by
  intro z hz
  have hs : z - 1 ∈ spectrum ℂ (W - 1) := by
    have h := (spectrum.add_mem_iff (a := W) (r := z - 1) (s := 1)).1
      (by simpa only [sub_add_cancel] using hz)
    simpa only [map_one, neg_add_eq_sub] using h
  have hn := (spectrum.norm_le_norm_of_mem hs).trans_lt hW
  apply Complex.mem_slitPlane_iff.2
  left
  have h := Complex.abs_re_le_norm (z - 1)
  rw [Complex.sub_re, Complex.one_re] at h
  have hAbs := (abs_lt.mp (h.trans_lt hn)).1
  linarith only [hAbs]

/-- The slit-plane spectral condition makes the whole segment invertible. -/
theorem principalLog_segment_isUnit {W : Mat} (hW : spectrum ℂ W ⊆ Complex.slitPlane)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IsUnit (1 + t • (W - 1)) := by
  by_cases ht₀ : t = 0
  · simp [ht₀]
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  let r : ℝ := 1 - t⁻¹
  have hr : r ≤ 0 := sub_nonpos.mpr (one_le_inv₀ htpos |>.2 ht.2)
  have hspec : (r : ℂ) ∉ spectrum ℂ W := by
    intro h
    simpa only [Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im,
      ne_eq, not_true_eq_false, or_false, not_lt.mpr hr] using hW h
  have hUnit := not_not.mp ((spectrum.mem_iff (a := W)).not.mp hspec)
  have hSegment : 1 + t • (W - 1) =
      (algebraMap ℂ Mat (-(t : ℂ))) * (algebraMap ℂ Mat (r : ℂ) - W) := by
    change 1 + (t : ℂ) • (W - 1) = _
    rw [Algebra.smul_def, mul_sub, mul_sub, mul_one, ← map_mul]
    have htr : -(t : ℂ) * (r : ℂ) = 1 - (t : ℂ) := by
      simp only [r, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr ht₀]
      ring
    rw [htr, map_sub, map_one, map_neg]
    noncomm_ring
  rw [hSegment]
  exact ((isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht₀))).map
    (algebraMap ℂ Mat)).mul hUnit

private theorem commute_integral_right {X : Mat} {f : ℝ → Mat} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (h : ∀ t ∈ uIcc a b, Commute X (f t)) :
    Commute X (∫ t in a..b, f t) := by
  let l := ContinuousLinearMap.mul ℝ Mat X
  let r := (ContinuousLinearMap.mul ℝ Mat).flip X
  change l (∫ t in a..b, f t) = r (∫ t in a..b, f t)
  rw [← l.intervalIntegral_comp_comm hf, ← r.intervalIntegral_comp_comm hf]
  exact intervalIntegral.integral_congr h

set_option maxHeartbeats 2000000 in
-- The derivative of exp(-F(t)) times the segment is zero.
/-- Exponentiating the integral logarithm recovers the matrix throughout its domain. -/
theorem exp_principalLog {W : Mat} (hW : spectrum ℂ W ⊆ Complex.slitPlane) :
    NormedSpace.exp (principalLog W) = W := by
  let A := W - 1
  let Y (t : ℝ) : Mat := 1 + t • A
  let f (t : ℝ) : Mat := A * (Y t)⁻¹ʳ
  let F (t : ℝ) : Mat := ∫ s in 0..t, f s
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := principalLog_segment_isUnit hW t ht
  have hY : Continuous Y := continuous_const.add (continuous_id.smul continuous_const)
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt f t := by
    have hinv : ContinuousAt Ring.inverse (Y t) := by
      simpa only [IsUnit.unit_spec] using NormedRing.inverse_continuousAt (hu t ht).unit
    exact continuousAt_const.mul (hinv.comp hY.continuousAt)
  have hfOn : ContinuousOn f (Icc (0 : ℝ) 1) := fun t ht => (hf t ht).continuousWithinAt
  have hInt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : IntervalIntegrable f volume 0 t :=
    (hfOn.mono (show uIcc 0 t ⊆ Icc (0 : ℝ) 1 by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have hAY (t : ℝ) : Commute A (Y t) :=
    (Commute.one_right A).add_right ((Commute.refl A).smul_right t)
  have hAI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Commute A (Y t)⁻¹ʳ := by
    have hUnit : IsUnit (Y t) := hu t ht
    rw [← hUnit.unit_spec, Ring.inverse_unit]
    exact (show Commute A (hUnit.unit : Mat) by rw [hUnit.unit_spec]; exact hAY t).units_inv_right
  have hff (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      Commute (f s) (f t) := by
    have hYY : Commute (Y s) (Y t) :=
      (Commute.one_left (Y t)).add_left ((hAY t).smul_left s)
    exact (((Commute.refl A).mul_right (hAI t ht)).mul_left
      (((hAI s hs).symm).mul_right hYY.ringInverse_ringInverse))
  have hFF (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      Commute (F s) (F t) := by
    apply commute_integral_right (hInt t ht)
    intro y hy
    rw [uIcc_of_le ht.1] at hy
    have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans ht.2⟩
    symm
    apply commute_integral_right (hInt s hs)
    intro z hz
    rw [uIcc_of_le hs.1] at hz
    exact hff y z hy' ⟨hz.1, hz.2.trans hs.2⟩
  have hDerivative (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun s => NormedSpace.exp (-F s) * Y s) 0 t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hF : HasDerivAt F (f t) t :=
      intervalIntegral.integral_hasDerivAt_right (hInt t ht')
        ((hfOn.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) (hf t ht')
    have hFdiff : HasDerivAt (fun s => -F s - -F t) (-f t) t := hF.neg.sub_const _
    have hExp0 : HasFDerivAt NormedSpace.exp (1 : Mat →L[ℝ] Mat) (-F t - -F t) := by
      rw [sub_self]
      exact hasFDerivAt_exp_zero
    have hExp : HasDerivAt (fun s => NormedSpace.exp (-F s)) (NormedSpace.exp (-F t) * -f t) t := by
      have h := (hExp0.comp_hasDerivAt t hFdiff).const_mul (NormedSpace.exp (-F t))
      simp only [one_apply_eq_self] at h
      apply h.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hc := ((hFF t s ht' ⟨hs.1.le, hs.2.le⟩).neg_left.neg_right).sub_right
        (Commute.refl (-F t))
      change NormedSpace.exp (-F s) = NormedSpace.exp (-F t) * NormedSpace.exp (-F s - -F t)
      rw [← BakerCampbellHausdorff.exp_add_of_commute' ℂ hc]
      congr 1
      abel
    have hY' : HasDerivAt Y A t := by
      simpa only [Y, one_smul, zero_add, id_eq, Pi.add_def] using
        (hasDerivAt_const t (1 : Mat)).add ((hasDerivAt_id t).smul_const A)
    have hzero : -f t * Y t = -A := by
      rw [neg_mul, show f t * Y t = A from Ring.inverse_mul_cancel_right _ _ (hu t ht')]
    convert hExp.mul hY' using 1
    rw [mul_assoc, hzero, mul_neg, neg_add_cancel]
  have hFcont : ContinuousOn F (Icc (0 : ℝ) 1) := by
    have hI : IntegrableOn f (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hfOn.integrableOn_Icc
    exact uIcc_of_le (α := ℝ) zero_le_one ▸ intervalIntegral.continuousOn_primitive_interval hI
  have hExpCont : Continuous (NormedSpace.exp : Mat → Mat) :=
    continuous_iff_continuousAt.2 fun X => (NormedSpace.exp_analytic (𝕂 := ℂ) X).continuousAt
  have hCont : ContinuousOn (fun s => NormedSpace.exp (-F s) * Y s) (Icc (0 : ℝ) 1) :=
    (hExpCont.comp_continuousOn hFcont.neg).mul hY.continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hCont hDerivative
    (intervalIntegrable_const (c := (0 : Mat)))
  have hOne : NormedSpace.exp (-F 1) * W = 1 := by
    apply sub_eq_zero.mp
    simpa [F, Y, A] using h.symm
  calc
    NormedSpace.exp (principalLog W) = NormedSpace.exp (F 1) := rfl
    _ = NormedSpace.exp (F 1) * (NormedSpace.exp (-F 1) * W) := by rw [hOne, mul_one]
    _ = W := by rw [← mul_assoc, BakerCampbellHausdorff.exp_mul_exp_neg ℂ, one_mul]

set_option maxHeartbeats 1500000 in
-- Integrate the uniformly summable Neumann expansion on the unit segment.
/-- The integral gives the series logarithm in the near-identity chart. -/
theorem principalLog_eq_LogM [NeZero N] {W : Mat} (hW : ‖W - 1‖ < 1) : principalLog W = LogM W := by
  let A := W - 1
  let q := ‖A‖
  let f (n : ℕ) (t : ℝ) : Mat := (-t) ^ n • A ^ (n + 1)
  let b (n : ℕ) (_ : ℝ) := q * q ^ n
  have hq : q < 1 := hW
  have hb : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left q
  have hSum (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      HasSum (fun n => f n t) (A * (1 + t • A)⁻¹ʳ) := by
    rw [uIoc_of_le zero_le_one] at ht
    have hNear : ‖-(t • A)‖ < 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg A) ht.2).trans_lt hq
    have hGeo := (summable_geometric_of_norm_lt_one hNear).hasSum
    change HasSum (fun n : ℕ => (-(t • A)) ^ n) (↑(Units.oneSub (-(t • A)) hNear)⁻¹ : Mat) at hGeo
    rw [← NormedRing.inverse_one_sub _ hNear, sub_neg_eq_add] at hGeo
    have h := ((ContinuousLinearMap.mul ℝ Mat) A).hasSum hGeo
    convert h using 1
    · funext n
      change (-t) ^ n • A ^ (n + 1) = A * (-(t • A)) ^ n
      rw [← neg_smul, smul_pow, mul_smul_comm, pow_succ']
    · rfl
  have hBound (n : ℕ) (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖f n t‖ ≤ b n t := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [show ‖f n t‖ = t ^ n * ‖A ^ (n + 1)‖ by
      simp [f, norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le]]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1.le ht.2)).trans ?_
    simpa only [b, q, pow_succ'] using (norm_pow_le A (n + 1))
  have hInt := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) b
    (fun n => (show Continuous (f n) by dsimp only [f]; fun_prop).aestronglyMeasurable)
    (fun n => ae_of_all _ (hBound n)) (ae_of_all _ fun _ _ => hb)
    (intervalIntegrable_const (c := ∑' n, q * q ^ n)) (ae_of_all _ hSum)
  have hTerm (n : ℕ) :
      (∫ t : ℝ in 0..1, f n t) = BakerCampbellHausdorff.logCoeff ℝ (n + 1) • A ^ (n + 1) := by
    have hNeg : (fun t : ℝ => (-t) ^ n) = (fun t => (-1 : ℝ) ^ n * t ^ n) := by
      funext t
      rw [neg_pow]
    dsimp only [f]
    rw [intervalIntegral.integral_smul_const, hNeg, intervalIntegral.integral_const_mul, integral_pow]
    simp only [
      one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_succ, one_div,
      BakerCampbellHausdorff.logCoeff_succ]
  rw [LogM, BakerCampbellHausdorff.log1p_eq_log1p_real (𝕂 := ℂ), BakerCampbellHausdorff.log1p_eq_tsum]
  change (∫ t : ℝ in 0..1, A * (1 + t • A)⁻¹ʳ) =
    ∑' n : ℕ, BakerCampbellHausdorff.logCoeff ℝ n • A ^ n
  have hLog := (BakerCampbellHausdorff.hasSum_log1p (𝕂 := ℝ) (u := A) hq).summable
  rw [← hInt.tsum_eq]
  simp_rw [hTerm]
  simpa only [Finset.sum_range_one, BakerCampbellHausdorff.logCoeff_zero, zero_smul, zero_add] using
    (hLog.sum_add_tsum_nat_add 1)

end

end CoreLean.Logarithm
