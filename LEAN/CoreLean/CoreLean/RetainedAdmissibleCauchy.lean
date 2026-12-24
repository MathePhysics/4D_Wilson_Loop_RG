module

public import CoreLean.RetainedGaugeAdmissibilityRemainder
public import CoreLean.RetainedLandauGaugeDiamond
public import CoreLean.RelativeAverageKernelsHoloEst
public import CoreLean.CauchyBanach

@[expose] public section

/-! Quadratic and Lipschitz estimates for the admissibility remainder. -/

namespace CoreLean.RetainedGauge

open Metric Set
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

private theorem admissibility_polydisc_estimates
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {f : X × Y → Z} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball (0 : X) ρ ×ˢ ball (0 : Y) ρ))
    (hM : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : Y) ρ, ‖f (x, y)‖ ≤ 1)
    (hZero : ∀ x ∈ ball (0 : X) ρ, f (x, 0) = 0)
    (D : Y →L[ℂ] Z) (hD : HasFDerivAt (fun y => f (0, y)) D 0) :
    let R := fun p : X × Y => f p - D p.2
    let C := 4 / ρ ^ 2
    (∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : Y) ρ, ‖R (x, y)‖ ≤ C * (‖x‖ + ‖y‖) * ‖y‖) ∧
    (∀ x ∈ ball (0 : X) ρ, ∀ y y' : Y, ∀ r : ℝ, 0 ≤ r → 2 * r ≤ ρ →
      ‖y‖ ≤ r → ‖y'‖ ≤ r →
      ‖R (x, y) - R (x, y')‖ ≤ 8 * C * (‖x‖ + 2 * r) * ‖y - y'‖) := by
  classical
  intro R C
  have h0X := mem_ball_self (x := (0 : X)) hρ
  have h0Y := mem_ball_self (x := (0 : Y)) hρ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hySlice : ∀ x ∈ ball (0 : X) ρ, DifferentiableOn ℂ (fun y => f (x, y)) (ball 0 ρ) := by
    intro x hx
    exact hf.comp (((differentiable_const x).prodMk differentiable_id).differentiableOn)
      (fun y hy => ⟨hx, hy⟩)
  have hDNorm (y : Y) : ‖D y‖ ≤ ‖y‖ / ρ := by
    have h := SchwarzCauchy.cauchy_fderiv (hySlice 0 h0X) (hM 0 h0X) h0Y y
    rwa [hD.fderiv, sub_self, norm_zero, sub_zero, one_mul] at h
  have hR : DifferentiableOn ℂ R (ball (0 : X) ρ ×ˢ ball (0 : Y) ρ) :=
    hf.sub (D.differentiable.comp differentiable_snd).differentiableOn
  have hRM (x : X) (hx : x ∈ ball (0 : X) ρ) (y : Y) (hy : y ∈ ball (0 : Y) ρ) :
      ‖R (x, y)‖ ≤ 2 := by
    have hY : ‖y‖ / ρ ≤ 1 := (div_le_iff₀ hρ).2 (by simpa using (mem_ball_zero_iff.1 hy).le)
    exact (norm_sub_le _ _).trans (by linarith [hM x hx y hy, (hDNorm y).trans hY])
  have hRZero (x : X) (hx : x ∈ ball (0 : X) ρ) : R (x, 0) = 0 := by
    simp [R, hZero x hx]
  have hRDerivative : HasFDerivAt (fun y => R (0, y)) (0 : Y →L[ℂ] Z) (0 : Y) := by
    change HasFDerivAt ((fun y => f (0, y)) - ⇑D) (0 : Y →L[ℂ] Z) (0 : Y)
    simpa only [sub_self] using hD.sub D.hasFDerivAt
  have hR0 := (RelativeAverage.holomorphic_estimates hρ hρ hR hRM).2.1 hRDerivative (hRZero 0 h0X)
  let g (p : X × Y) := if p.1 ∈ ball (0 : X) ρ then R p - R (0, p.2) else 0
  have hg : DifferentiableOn ℂ g (ball (0 : X) ρ ×ˢ ball (0 : Y) ρ) := by
    have hg₀ : DifferentiableOn ℂ (fun p : X × Y => ((0 : X), p.2))
        (ball (0 : X) ρ ×ˢ ball (0 : Y) ρ) :=
      ((differentiable_const (0 : X)).prodMk differentiable_snd).differentiableOn
    have hOff := hR.comp hg₀ (fun _ hp => ⟨h0X, hp.2⟩)
    refine (hR.sub hOff).congr fun p hp => ?_
    change (if p.1 ∈ ball (0 : X) ρ then R p - R (0, p.2) else 0) = _
    rw [ite_eq_left hp.1]
    rfl
  have hgM : ∀ x ∈ ball (0 : X) ρ, ∀ y ∈ ball (0 : Y) ρ, ‖g (x, y)‖ ≤ 4 := by
    intro x hx y hy
    change ‖(if x ∈ ball (0 : X) ρ then R (x, y) - R (0, y) else 0)‖ ≤ 4
    rw [ite_eq_left hx]
    exact (norm_sub_le _ _).trans (by linarith [hRM x hx y hy, hRM 0 h0X y hy])
  have hg0 : ∀ x, g (x, 0) = 0 := by
    intro x
    change (if x ∈ ball (0 : X) ρ then R (x, 0) - R (0, 0) else 0) = 0
    by_cases hx : x ∈ ball (0 : X) ρ
    · rw [ite_eq_left hx, hRZero x hx, hRZero 0 h0X, sub_self]
    · exact ite_eq_right hx
  have hg'0 : ∀ y, g (0, y) = 0 := fun y => by simp [g]
  have hMixed := (RelativeAverage.holomorphic_estimates hρ hρ hg hgM).1 hg0 hg'0
  have hValue (x : X) (hx : x ∈ ball (0 : X) ρ) (y : Y) (hy : y ∈ ball (0 : Y) ρ) :
      ‖R (x, y)‖ ≤ C * (‖x‖ + ‖y‖) * ‖y‖ := by
    have h := hMixed x hx y hy
    change ‖(if x ∈ ball (0 : X) ρ then R (x, y) - R (0, y) else 0)‖ ≤ _ at h
    rw [ite_eq_left hx] at h
    have h' := hR0 y hy
    calc
      _ ≤ ‖R (x, y) - R (0, y)‖ + ‖R (0, y)‖ := by
        simpa using norm_add_le (R (x, y) - R (0, y)) (R (0, y))
      _ ≤ 4 * ‖x‖ * ‖y‖ / (ρ * ρ) + 2 * ‖y‖ ^ 2 / ρ ^ 2 := add_le_add h h'
      _ ≤ _ := by
        dsimp [C]
        field_simp [hρ.ne']
        nlinarith
  refine ⟨hValue, ?_⟩
  intro x hx y y' r hr hrρ hy hy'
  rcases hr.eq_or_lt with rfl | hr
  · have hy0 : y = 0 := norm_eq_zero.mp (le_antisymm hy (norm_nonneg _))
    have hy'0 : y' = 0 := norm_eq_zero.mp (le_antisymm hy' (norm_nonneg _))
    simp [hy0, hy'0]
  have hSub : ball (0 : Y) (2 * r) ⊆ ball 0 ρ := ball_subset_ball hrρ
  have hRdiff : DifferentiableOn ℂ (fun y => R (x, y)) (ball 0 (2 * r)) :=
    ((hySlice x hx).sub D.differentiable.differentiableOn).mono hSub
  let M := C * (‖x‖ + 2 * r) * (2 * r)
  have hBound (w : Y) (hw : w ∈ ball (0 : Y) (2 * r)) : ‖R (x, w)‖ ≤ M := by
    have hw' : ‖w‖ ≤ 2 * r := (mem_ball_zero_iff.1 hw).le
    exact (hValue x hx w (hSub hw)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw') hC) hw'
        (norm_nonneg _) (by positivity))
  have hLip := CauchyBanach.norm_sub_le_of_ball (by positivity : 0 < 2 * r) hRdiff hBound
    (A := y') (A' := y) (by linarith) (by linarith)
  have hSimpl : 2 * M / (2 * r) = 2 * C * (‖x‖ + 2 * r) := by
    dsimp [M]
    field_simp [hr.ne']
  rw [hSimpl] at hLip
  exact hLip.trans (mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg hC (show 0 ≤ ‖x‖ + 2 * r by positivity)]) (norm_nonneg _))

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

private def weightedFieldMap (S : SeqDom) : Forms[S] →ₗ[ℂ] Forms[S] :=
  LinearMap.pi fun μ => hmulL (vectorBlockSpacing S) ∘ₗ LinearMap.proj μ

private lemma weightedFieldMap_injective (S : SeqDom) :
    Function.Injective (weightedFieldMap (N := N) S) := by
  intro A B hAB
  funext μ x
  have hEq : (vectorBlockSpacing S x : ℂ) • A μ x = (vectorBlockSpacing S x : ℂ) • B μ x :=
    congrFun (congrFun hAB μ) x
  have hNonzero : (vectorBlockSpacing S x : ℂ) ≠ 0 := by
    exact_mod_cast (vectorBlockSpacing_pos S x).ne'
  have h := congrArg (fun z : Mat => (vectorBlockSpacing S x : ℂ)⁻¹ • z) hEq
  simpa only [smul_smul, inv_mul_cancel₀ hNonzero, one_smul] using h

private lemma norm_weightedFieldMap_le (S : SeqDom) (A : Forms[S]) {r : ℝ} (hr : 0 ≤ r) :
    ‖weightedFieldMap S A‖ ≤ r ↔ ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ r := by
  change ‖fun (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) =>
    (vectorBlockSpacing S x : ℂ) • A μ x‖ ≤ r ↔ _
  simp only [pi_norm_le_iff_of_nonneg hr, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (vectorBlockSpacing_pos S _).le]
/-- The nonlinear remainder bounds with the physical value norm in the first
argument and the correction norm controlling the gauge parameter, its first
differences, and its Laplacian in the second. -/
theorem admissibilityRemainder_weighted_estimates (S : SeqDom) (U₀ : Cfg[S])
    {ρ : ℝ} (hρ : 0 < ρ) (hρSmall : ρ ≤ (2 : ℝ)⁻¹ ^ 14)
    (hChart : ∀ (A : Forms[S]) (lam : Scalars[S]),
      (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) → GaugeCorrectionBound S U₀ lam ρ →
      ∀ y : BPt S, ‖admissibilityLog S U₀ A lam y‖ ≤ 1 ∧
        DifferentiableAt ℂ (fun p : Forms[S] × Scalars[S] => admissibilityLog S U₀ p.1 p.2 y) (A, lam))
    (hDer : AdmissibilityChartAtZero S U₀)
    (A : Forms[S]) {K r : ℝ} (hK : 0 ≤ K) (hKr : K < ρ)
    (hr : 0 ≤ r) (hrρ : 2 * r ≤ ρ) (hA : ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ K) :
    let C := 4 / ρ ^ 2
    (∀ (lam : Scalars[S]), GaugeCorrectionBound S U₀ lam r →
      ∀ y, ‖admissibilityRemainder S U₀ A lam y‖ ≤ C * (K + r) * r) ∧
    (∀ (lam lam' : Scalars[S]) (e : ℝ), 0 ≤ e → GaugeCorrectionBound S U₀ lam r →
      GaugeCorrectionBound S U₀ lam' r → GaugeCorrectionBound S U₀ (lam - lam') e →
      ∀ y, ‖admissibilityRemainder S U₀ A lam y - admissibilityRemainder S U₀ A lam' y‖ ≤
        8 * C * (K + 2 * r) * e) := by
  intro C
  let JF := LinearEquiv.ofInjective (weightedFieldMap (N := N) S) (weightedFieldMap_injective S)
  let JL := LinearEquiv.ofInjective (correctionDiamondMap (N := N) S U₀)
    (correctionDiamondMap_injective S U₀)
  let X := LinearMap.range (weightedFieldMap (N := N) S)
  let Y := LinearMap.range (correctionDiamondMap (N := N) S U₀)
  let F : X →L[ℂ] Forms[S] := JF.symm.toLinearMap.toContinuousLinearMap
  let L : Y →L[ℂ] Scalars[S] := JL.symm.toLinearMap.toContinuousLinearMap
  let pair : X × Y →L[ℂ] Forms[S] × Scalars[S] :=
    (F.comp (ContinuousLinearMap.fst ℂ X Y)).prod (L.comp (ContinuousLinearMap.snd ℂ X Y))
  have hForm (x : X) (hx : x ∈ ball (0 : X) ρ) :
      ∀ μ z, vectorBlockSpacing S z * ‖F x μ z‖ ≤ ρ := by
    apply (norm_weightedFieldMap_le S (F x) hρ.le).1
    change ‖JF (JF.symm x)‖ ≤ ρ
    rw [JF.apply_symm_apply]
    exact (mem_ball_zero_iff.1 hx).le
  have hGauge (y : Y) (hy : y ∈ ball (0 : Y) ρ) : GaugeCorrectionBound S U₀ (L y) ρ := by
    apply (correctionDiamondMap_norm_le_iff S U₀ (L y) hρ.le).1
    change ‖JL (JL.symm y)‖ ≤ ρ
    rw [JL.apply_symm_apply]
    exact (mem_ball_zero_iff.1 hy).le
  let Q := (Qpseq S (fun _ => True) logUnit U₀).toContinuousLinearMap
  have hQ := hasFDerivAt_admissibilityLog_zeroLeft S U₀ hDer
  have hRaw (y : BPt S) :
      (∀ lam, GaugeCorrectionBound S U₀ lam r →
        ‖admissibilityRemainder S U₀ A lam y‖ ≤ C * (K + r) * r) ∧
      (∀ lam lam' e, 0 ≤ e → GaugeCorrectionBound S U₀ lam r → GaugeCorrectionBound S U₀ lam' r →
        GaugeCorrectionBound S U₀ (lam - lam') e →
        ‖admissibilityRemainder S U₀ A lam y - admissibilityRemainder S U₀ A lam' y‖ ≤
          8 * C * (K + 2 * r) * e) := by
    let f (p : X × Y) := admissibilityLog S U₀ (F p.1) (L p.2) y
    let P : (BPt S → Mat) →L[ℂ] Mat := ContinuousLinearMap.proj y
    let D := P.comp (Q.comp L)
    have hD₀ := P.hasFDerivAt.comp 0 hQ
    have hD₀' : HasFDerivAt (fun z => admissibilityLog S U₀ 0 z y) (P.comp Q) (L 0) := by
      rw [map_zero]
      exact hD₀
    have hD : HasFDerivAt (fun z => f (0, z)) D 0 := by
      have he : (fun z => f (0, z)) = (fun z => admissibilityLog S U₀ 0 (L z) y) := by
        funext z
        simp [f]
      rw [he]
      exact hD₀'.comp 0 L.hasFDerivAt
    have hDiff : DifferentiableOn ℂ f (ball (0 : X) ρ ×ˢ ball (0 : Y) ρ) := by
      intro z hz
      exact ((hChart (F z.1) (L z.2) (hForm _ hz.1) (hGauge _ hz.2) y).2.comp z
        pair.differentiableAt).differentiableWithinAt
    have hM (x : X) (hx : x ∈ ball (0 : X) ρ) (z : Y) (hz : z ∈ ball (0 : Y) ρ) :
        ‖f (x, z)‖ ≤ 1 := (hChart (F x) (L z) (hForm x hx) (hGauge z hz) y).1
    have hZero (x : X) (hx : x ∈ ball (0 : X) ρ) : f (x, 0) = 0 := by
      simp only [f, map_zero]
      rw [admissibilityLog_zeroRight S U₀ _
        (correctedField_zero S U₀ (F x) hρSmall (hForm x hx))]
      rfl
    obtain ⟨hValue, hLip⟩ := admissibility_polydisc_estimates hρ hDiff hM hZero D hD
    have hJA : ‖JF A‖ ≤ K := (norm_weightedFieldMap_le S A hK).2 hA
    have hAx : JF A ∈ ball (0 : X) ρ := mem_ball_zero_iff.2 (hJA.trans_lt hKr)
    have hR (lam : Scalars[S]) : f (JF A, JL lam) - D (JL lam) =
        admissibilityRemainder S U₀ A lam y := by
      change admissibilityLog S U₀ (JF.symm (JF A)) (JL.symm (JL lam)) y -
        Qpseq S (fun _ => True) logUnit U₀ (JL.symm (JL lam)) y = _
      rw [JF.symm_apply_apply, JL.symm_apply_apply]
      rfl
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨?_, ?_⟩
    · intro lam hLam
      have hJl : ‖JL lam‖ ≤ r := (correctionDiamondMap_norm_le_iff S U₀ lam hr).2 hLam
      have hBy : JL lam ∈ ball (0 : Y) ρ :=
        mem_ball_zero_iff.2 (hJl.trans_lt (by linarith))
      have h := hValue (JF A) hAx (JL lam) hBy
      change ‖f (JF A, JL lam) - D (JL lam)‖ ≤ _ at h
      rw [hR] at h
      exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hJA hJl) hC) hJl
        (norm_nonneg _) (by positivity))
    · intro lam lam' e he hLam hLam' hDiffLam
      have hJl : ‖JL lam‖ ≤ r := (correctionDiamondMap_norm_le_iff S U₀ lam hr).2 hLam
      have hJl' : ‖JL lam'‖ ≤ r := (correctionDiamondMap_norm_le_iff S U₀ lam' hr).2 hLam'
      have hJDiff : ‖JL lam - JL lam'‖ ≤ e := by
        rw [← map_sub]
        exact (correctionDiamondMap_norm_le_iff S U₀ (lam - lam') he).2 hDiffLam
      have h := hLip (JF A) hAx (JL lam) (JL lam') r hr hrρ hJl hJl'
      change ‖(f (JF A, JL lam) - D (JL lam)) - (f (JF A, JL lam') - D (JL lam'))‖ ≤ _ at h
      rw [hR, hR] at h
      exact h.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add hJA le_rfl) (by positivity)) hJDiff
        (norm_nonneg _) (by positivity))
  exact ⟨fun lam hLam y => (hRaw y).1 lam hLam,
    fun lam lam' e he hLam hLam' hDiffLam y => (hRaw y).2 lam lam' e he hLam hLam' hDiffLam⟩

end

end CoreLean.RetainedGauge
