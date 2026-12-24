module

public import CoreLean.RetainedLandauGaugeStatement
public import CoreLean.RetainedPairOperatorsDisc

@[expose] public section

/-! Absorbing the first-difference term using the physical Green bound. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkLocal WalkBridge Blocks
open SFBounds BlockFormDirichlet CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : Matˣ => LogM (W : Mat))

/-- The spacing at a fine site dominates the spacing of each domain containing it. -/
theorem regional_spacing_le {j : ℕ} (hj : j ≤ S.k) {x : Site (SequenceAverages.N0 S)}
    (hx : S.ef x ∈ S.Ω j) : sp S.L S.k j ≤ vectorBlockSpacing S x := by
  classical
  have hle : j ≤ S.toDomSeq.sc x := Nat.le_findGreatest hj ((S.mem_toDomSeq_Ω).2 hx)
  simpa only [vectorBlockSpacing, sp, mul_comm] using S.sp_mono hle

/-- The pointwise value and forward-difference bounds contained in the
unweighted first-order field norm. -/
theorem gauge_field_norm_pointwise (U : Cfg) (A : Forms) {M : ℝ}
    (hM : landauFieldNorm U (fun _ => 1) A ≤ M)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing S x * ‖A μ x‖ ≤ M ∧
      ∀ ν : Fin 4, vectorBlockSpacing S x ^ 2 * ‖Dfw (aC S) U ν (A μ) x‖ ≤ M := by
  refine ⟨?_, fun ν => ?_⟩
  · have h := (landauValue_sample_le (fun _ => 1) (-1) A μ x).trans
      ((le_max_left _ _).trans hM)
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one] using h
  · have h := (landauValue_sample_le (fun _ => 1) (-2)
      (fun i : Fin 4 × Fin 4 => Dfw (aC S) U i.1 (A i.2)) (ν, μ) x).trans
      ((le_max_right _ _).trans hM)
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_ofNat] using h

private theorem gauge_field_norm_of_green_rhs {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} {r B M t : ℝ}
    (hgreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hM : 0 ≤ M) (hsmall : B * t ≤ 1 / 4)
    (A F : Forms) (hSolve : GsD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) F = A)
    (hSource : landauValueNorm (fun _ => 1) (-3) F ≤ M + t * landauFieldNorm U (fun _ => 1) A) :
    landauFieldNorm U (fun _ => 1) A ≤ 2 * B * M := by
  let w : Bp S → ℝ := fun _ => 1
  have hw : landauWeightOfRate (r / 8) w := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simpa only [w, mul_one] using
      Real.one_le_exp_iff.2 (mul_nonneg (div_nonneg hr (by norm_num)) (dB_nonneg S y z))
  have h := retained_pair_green_field_norm hG hgreen w hw F
  rw [hSolve] at h
  have hNorm := landauFieldNorm_nonneg U w (fun _ => zero_le_one) A
  have hSource' := h.trans (mul_le_mul_of_nonneg_left hSource hB)
  have hAbs := mul_le_mul_of_nonneg_right hsmall hNorm
  have hBM := mul_nonneg hB hM
  change landauFieldNorm U w A ≤ 2 * B * M
  nlinarith only [hNorm, hSource', hAbs, hBM]

/-- Apply the supported inverse to the source and absorb the coefficient
of the first-order field norm. -/
theorem gauge_field_norm_of_source {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} {r B M t : ℝ}
    (hgreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hM : 0 ≤ M) (hsmall : B * t ≤ 1 / 4)
    (A : Forms) (hSupport : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hSource :
      landauValueNorm (fun _ => 1) (-3)
          (DeltaAD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) ≤
        M + t * landauFieldNorm U (fun _ => 1) A) :
    landauFieldNorm U (fun _ => 1) A ≤ 2 * B * M := by
  let D := S.ef ⁻¹' ΩD
  let Δ := DeltaAD S hG (fun _ => True) logUnit U 1 D (aC_ne S)
  let P := piF1 hG D
  have hInvΔ : IsUnit (ckern P Δ) := hInv.2.2
  have hLeft := cinv_T_P (T := Δ) (piF1_idem hG D) hInvΔ A
  change GsD S hG (fun _ => True) logUnit U 1 D (aC_ne S) (Δ (P A)) = P A at hLeft
  rw [show P A = A from hSupport] at hLeft
  exact gauge_field_norm_of_green_rhs hG hgreen hr hB hM hsmall A (Δ A) hLeft hSource

/-- The supported inverse needs the source estimate only on bonds with
both endpoints in its domain. -/
theorem gauge_field_norm_of_source_on_support {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Cfg} {r B M t : ℝ}
    (hgreen : RetainedGlobalGreenClaims hG ΩD U r B)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hr : 0 ≤ r) (hB : 0 ≤ B) (hM : 0 ≤ M) (ht : 0 ≤ t) (hsmall : B*t ≤ 1 / 4)
    (A : Forms) (hSupport : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hSource : ∀ μ x, x ∈ bondsOf (S.ef ⁻¹' ΩD) μ →
      vectorBlockSpacing S x^3 *
        ‖DeltaAD S hG (fun _ => True) logUnit U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A μ x‖ ≤
        M+t*landauFieldNorm U (fun _ => 1) A) :
    landauFieldNorm U (fun _ => 1) A ≤ 2*B*M := by
  classical
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let Δ := DeltaAD S hG (fun _ => True) logUnit U 1 D (aC_ne S)
  let K := GsD S hG (fun _ => True) logUnit U 1 D (aC_ne S)
  let F : Forms := fun μ => (bondsOf D μ).indicator (Δ A μ)
  have hP : P F = P (Δ A) := by
    funext μ x
    change (bondsOf D μ).indicator (fun y => piProj hG (F μ y)) x =
      (bondsOf D μ).indicator (fun y => piProj hG (Δ A μ y)) x
    by_cases hx : x ∈ bondsOf D μ
    · simp only [F,Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx]
  have hInvΔ : IsUnit (ckern P Δ) := hInv.2.2
  have hRead (R : Forms) : K (P R) = K R := cinv_P (T := Δ) (piF1_idem hG D) R
  have hSolve : K F = A := calc
    K F = K (P F) := (hRead F).symm
    _ = K (P (Δ A)) := congrArg K hP
    _ = K (Δ A) := hRead (Δ A)
    _ = A := by
      have h := cinv_T_P (T := Δ) (piF1_idem hG D) hInvΔ A
      change K (Δ (P A)) = P A at h
      rwa [show P A = A from hSupport] at h
  refine gauge_field_norm_of_green_rhs hG hgreen hr hB hM hsmall A F hSolve ?_
  apply landauValueNorm_le
  intro μ x
  simp only [landauSiteWeight,one_mul,neg_neg,Real.rpow_ofNat]
  by_cases hx : x ∈ bondsOf D μ
  · simpa only [F,Set.indicator_of_mem hx] using hSource μ x hx
  · simp only [F,Set.indicator_of_notMem hx,norm_zero,mul_zero]
    exact add_nonneg hM (mul_nonneg ht (landauFieldNorm_nonneg U (fun _ => 1) (fun _ => zero_le_one) A))

end

end CoreLean.RetainedGauge
