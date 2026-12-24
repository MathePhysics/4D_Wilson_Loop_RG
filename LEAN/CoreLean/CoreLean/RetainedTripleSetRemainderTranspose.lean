module

public import CoreLean.RetainedTripleSetMoments
public import CoreLean.RetainedTripleSetRemainderJoint
public import CoreLean.RetainedTripleRemainderBounds

@[expose] public section

/-! Weighted constraint transposes on the actual rows of the supported triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet BlockFormDirichlet.LayerBump SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "RM" => ((S.R*S.L^S.mM : ℕ) : ℝ)
local notation "t[" A "]" => (S.L : ℝ)*landauValueNorm (fun _ => 1) (-1) A
local notation "logU" => (fun W : Matˣ => LogM (W : Mat))

/-- The cubic part on the selected rows. -/
def retainedTripleSetCubicRemainder (Z : Set Torus) (V : Cfg) (A : Forms) : Rows[Z] :=
  retainedTripleSetRemainder Z V A - retainedTripleSetQuadratic Z V A A

/-- The fine trace transpose on the selected layer rows. -/
abbrev retainedTripleSetConstraintTranspose (Z : Set Torus) (F : Forms →ₗ[ℂ] Rows[Z]) :
    Rows[Z] →ₗ[ℂ] Forms :=
  retainedConstraintTransposeOn (retainedTripleSetRows Z) F

private theorem tripleSet_row_derivative_apply {Z : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedTripleSetRemainder Z U) A) (B : Forms) (c : retainedTripleSetRows Z) :
    fderiv ℂ (retainedTripleSetRemainder Z U) A B c = fderiv ℂ (constraintRemainderRow U c.val) A B :=
  (congrArg (fun D : Forms →L[ℂ] Mat => D B) (fderiv_apply h.differentiableAt c)).symm

private theorem tripleSet_row_cubic_derivative_apply {Z : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedTripleSetRemainder Z U) A) (B : Forms) (c : retainedTripleSetRows Z) :
    fderiv ℂ (retainedTripleSetCubicRemainder Z U) A B c =
      fderiv ℂ (fun X => constraintRemainderRow U c.val X - C2 S (fun _ => True) logU U X X c.val) A B := by
  have hQ : DifferentiableAt ℂ (fun X => retainedTripleSetQuadratic Z U X X) A :=
    differentiableAt_pi.2 fun c => constraintQuadraticRow_differentiableAt U c.val A
  exact (congrArg (fun D : Forms →L[ℂ] Mat => D B) (fderiv_apply (h.differentiableAt.sub hQ) c)).symm

/-- The weighted first and cubic trace transposes of the actual retained remainder. -/
theorem retainedTripleSet_remainder_transposes (Z : Set Torus) {U : Cfg}
    {δ ε η C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds U b.val ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A : Forms) (hA : t[A] ≤ η / 2)
    (μ : Rows[Z]) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ c : retainedTripleSetRows Z, retainedAverageLayerWeight S w (-3) c.val * ‖μ c‖ ≤ M) :
    landauValueNorm w (-3) (retainedTripleSetConstraintTranspose Z
      (fderiv ℂ (retainedTripleSetRemainder Z U) A).toLinearMap μ) ≤
        16 * (N : ℝ) * (retainedAverageWeightLoss S δ * (C_K * t[A])) * M ∧
    landauValueNorm w (-3) (retainedTripleSetConstraintTranspose Z
      (fderiv ℂ (retainedTripleSetCubicRemainder Z U) A).toLinearMap μ) ≤
        16 * (N : ℝ) * (retainedAverageWeightLoss S δ * (2 * C_K * t[A]^2 / η)) * M := by
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM, Nat.cast_nonneg (α := ℝ) S.L]
  have ht : 0 ≤ t[A] := constraintSize_nonneg A
  have htε : t[A] ≤ ε := (hA.trans (half_le_self hη.le)).trans hηε
  have hAn : AnalyticAt ℂ (retainedTripleSetRemainder Z U) A :=
    analyticAt_pi_iff.2 fun c => (hChart c).analytic A _ ht htε (constraintSize_le_on_support hRM₂ A c.val)
  let E := retainedAverageWeightLoss S δ
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  constructor
  · refine retainedConstraintTransposeOn_of_weighted_kernel (retainedTripleSetRows Z) _ hRM₂ w w hw.1
      (fun y => (hw.1 y).le) (mul_nonneg hE (mul_nonneg hCK ht)) ?_ μ hM hμ
    intro i x T c
    change landauSiteWeight w x * ‖fderiv ℂ (retainedTripleSetRemainder Z U) A (sgl S i x T) c‖ ≤ _
    rw [tripleSet_row_derivative_apply hAn]
    have h := (hChart c).derivative_single A _ ht htε (constraintSize_le_on_support hRM₂ A c.val) i x T
    by_cases hb : (x,i) ∈ layerAverageSupport S c.val
    · rw [ite_eq_left hb] at h ⊢
      have hW := triple_weight_on_support hδ hRM hw c.val (x,i) hb
      exact (mul_le_mul hW h (norm_nonneg _) (by positivity [hw.1 (layerInitialCenter c.val)])).trans_eq (by ring)
    · rw [ite_eq_right hb] at h ⊢
      simp only [zero_mul] at h
      exact (mul_le_mul_of_nonneg_left h (show 0 ≤ landauSiteWeight w x from (hw.1 _).le)).trans_eq (mul_zero _)
  · have hK : 0 ≤ E * (2 * C_K * t[A]^2 / η) := mul_nonneg hE (by positivity)
    refine retainedConstraintTransposeOn_of_weighted_kernel (retainedTripleSetRows Z) _ hRM₂ w w hw.1
      (fun y => (hw.1 y).le) hK ?_ μ hM hμ
    intro i x T c
    let K := if (x,i) ∈ layerAverageSupport S c.val then C_K * ((a0 S)^4 / c.val.ac^4) * ‖T‖ else 0
    have hK₀ : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
    have h := constraintRemainderRow_chart_bounds U c.val A (sgl S i x T) ((hChart c).analytic_zero)
      hη ht hK₀ (constraintSize_le_on_support hRM₂ A c.val)
      (fun Y u hu huη hY => ⟨(hChart c).analytic Y u hu (huη.trans hηε) hY,
        (hChart c).derivative_single Y u hu (huη.trans hηε) hY i x T⟩)
    change landauSiteWeight w x * ‖fderiv ℂ (retainedTripleSetCubicRemainder Z U) A (sgl S i x T) c‖ ≤ _
    rw [tripleSet_row_cubic_derivative_apply hAn]
    have h' := h.2 hA
    by_cases hb : (x,i) ∈ layerAverageSupport S c.val
    · rw [ite_eq_left hb]
      have hW := triple_weight_on_support hδ hRM hw c.val (x,i) hb
      refine (mul_le_mul hW h' (norm_nonneg _) (by positivity [hw.1 (layerInitialCenter c.val)])).trans_eq ?_
      dsimp only [K]
      rw [ite_eq_left hb]
      ring
    · rw [ite_eq_right hb]
      have hzero : K = 0 := ite_eq_right hb
      exact (mul_le_mul_of_nonneg_left h' (show 0 ≤ landauSiteWeight w x from (hw.1 _).le)).trans_eq
        (by rw [hzero]; ring)

/-- The quadratic transpose with the weight on the background direction. -/
theorem retainedTripleSet_quadratic_transpose_on_form (Z : Set Torus) {U : Cfg}
    {δ ε C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds U b.val ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A : Forms)
    (μ : Rows[Z]) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ c : retainedTripleSetRows Z, retainedAverageLayerWeight S (fun _ => 1) (-3) c.val * ‖μ c‖ ≤ M) :
    landauValueNorm w (-3) (retainedTripleSetConstraintTranspose Z
      ((2 : ℂ) • LinearMap.pi fun c : retainedTripleSetRows Z =>
        (LinearMap.proj c.val).comp (C2 S (fun _ => True) logU U A)) μ) ≤
        16 * (N : ℝ) * (2 * C_Q * (retainedAverageWeightLoss S δ)^2 * landauValueNorm w (-1) A) * M := by
  let E := retainedAverageWeightLoss S δ
  let n := landauValueNorm w (-1) A
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  have hn : 0 ≤ n := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM, Nat.cast_nonneg (α := ℝ) S.L]
  refine retainedConstraintTransposeOn_of_weighted_kernel (retainedTripleSetRows Z) _ hRM₂ w (fun _ => 1) hw.1
    (fun _ => zero_le_one) (show 0 ≤ 2 * C_Q * E^2 * n by positivity) ?_ μ hM hμ
  intro i x T c
  let wc := w (layerInitialCenter c.val)
  let u := E * n / wc
  have hwc : 0 < wc := hw.1 _
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hE hn) hwc.le
  have h := (hChart c).quadratic_single A u hu (fun b hb => triple_weighted_value_on_support hδ hRM hw A c.val b hb) i x T
  change landauSiteWeight w x * ‖(2 : ℂ) • C2 S (fun _ => True) logU U A (sgl S i x T) c.val‖ ≤ _
  rw [RemainderLink.C2_symm S (fun _ => True) logU U c.val ((hChart c).analytic_zero).contDiffAt A (sgl S i x T),
    norm_smul, Complex.norm_two]
  by_cases hb : (x,i) ∈ layerAverageSupport S c.val
  · rw [ite_eq_left hb] at h ⊢
    have hW := triple_weight_on_support hδ hRM hw c.val (x,i) hb
    have hN : 0 ≤ E * wc := mul_nonneg hE hwc.le
    refine (mul_le_mul hW (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity) hN).trans_eq ?_
    dsimp only [u]
    field_simp [hwc.ne']
    dsimp only [E, wc]
    ring
  · rw [ite_eq_right hb] at h ⊢
    have h0 : ‖C2 S (fun _ => True) logU U (sgl S i x T) A c.val‖ ≤ 0 := h
    rw [norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), norm_zero, mul_zero, mul_zero]

/-- The weighted transposes of the second derivatives, with the weight on
the differentiated fine form and the order-minus-three layer source unweighted. -/
theorem retainedTripleSet_remainder_second_transposes (Z : Set Torus) {U : Cfg}
    {δ ε η C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ∀ b : retainedTripleSetRows Z, RetainedTripleSetRemainderRowBounds U b.val ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A B : Forms) (hA : t[A] ≤ η / 8)
    (μ : Rows[Z]) {M : ℝ} (hM : 0 ≤ M) (hμ : ∀ c : retainedTripleSetRows Z, retainedAverageLayerWeight S (fun _ => 1) (-3) c.val * ‖μ c‖ ≤ M) :
    let E := retainedAverageWeightLoss S δ
    let n := landauValueNorm w (-1) B
    landauValueNorm w (-3) (retainedTripleSetConstraintTranspose Z
      (fderiv ℂ (fderiv ℂ (retainedTripleSetRemainder Z U)) A B).toLinearMap μ) ≤
        16 * (N : ℝ) * (2 * C_K * E^2 * n) * M ∧
    landauValueNorm w (-3) (retainedTripleSetConstraintTranspose Z
      (fderiv ℂ (fderiv ℂ (retainedTripleSetCubicRemainder Z U)) A B).toLinearMap μ) ≤
        16 * (N : ℝ) * ((8 / η) * C_K * E^2 * t[A] * n) * M := by
  intro E n
  have hE : 0 < E := by dsimp only [E, retainedAverageWeightLoss]; positivity [S.Lpos]
  have hn : 0 ≤ n := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)
  have ht : 0 ≤ t[A] := constraintSize_nonneg A
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM, Nat.cast_nonneg (α := ℝ) S.L]
  let R := retainedTripleSetRemainder Z U
  let C := retainedTripleSetCubicRemainder Z U
  have htε : t[A] ≤ ε := hA.trans ((by linarith only [hη] : η / 8 ≤ η).trans hηε)
  have hR : AnalyticAt ℂ R A := analyticAt_pi_iff.2 fun c =>
    (hChart c).analytic A _ ht htε (constraintSize_le_on_support hRM₂ A c.val)
  have hC : AnalyticAt ℂ C A := by
    apply hR.sub
    exact analyticAt_pi_iff.2 fun c => by
      let Q := ((C2 S (fun _ => True) logU U).compr₂ (LinearMap.proj c.val)).toContinuousBilinearMap
      have hDiag : AnalyticAt ℂ (fun X : Forms => (X,X)) A := analyticAt_id.prod analyticAt_id
      exact (Q.analyticAt_bilinear (A,A)).comp (f := fun X : Forms => (X,X)) hDiag
  let K₂ := 2 * C_K * E^2 * n
  let K₃ := (8 / η) * C_K * E^2 * t[A] * n
  have hK₂ : 0 ≤ K₂ := by dsimp only [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp only [K₃]; positivity
  have hKernel (i : Fin 4) (x : Fine) (T : Mat) (c : retainedTripleSetRows Z) :
      (landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ R) A B (sgl S i x T) c‖ ≤
        if (x,i) ∈ layerAverageSupport S c.val then K₂ * ((a0 S)^4 / c.val.ac^4) * ‖T‖ else 0) ∧
      (landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ C) A B (sgl S i x T) c‖ ≤
        if (x,i) ∈ layerAverageSupport S c.val then K₃ * ((a0 S)^4 / c.val.ac^4) * ‖T‖ else 0) := by
    by_cases hzero : n = 0
    · have hB : B = 0 := by
        funext ν z
        have h := landauValue_sample_le w (-1) B ν z
        change landauSiteWeight w z * vectorBlockSpacing S z ^ (-(-1 : ℝ)) * ‖B ν z‖ ≤ n at h
        rw [hzero, neg_neg, Real.rpow_one] at h
        have hp := mul_pos (show 0 < landauSiteWeight w z from hw.1 _) (vectorBlockSpacing_pos S z)
        exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hp) (norm_nonneg _))
      simp only [hB, map_zero, zero_apply, Pi.zero_apply, norm_zero, mul_zero, zero_mul, K₂, K₃, hzero,
        ite_self, le_refl, and_self]
    have hnp : 0 < n := lt_of_le_of_ne hn (Ne.symm hzero)
    let wc := w (layerInitialCenter c.val)
    let u := E * n / wc
    have hwc : 0 < wc := hw.1 _
    have hu : 0 < u := div_pos (mul_pos hE hnp) hwc
    have h := triple_row_second_at_nonnegative_of_row_bounds U c.val hη hηε hCK
      (hChart c).analytic_zero (hChart c).analytic (hChart c).derivative_single A B ht hu hA
      (constraintSize_le_on_support hRM₂ A c.val)
      (fun b hb => triple_weighted_value_on_support hδ hRM hw B c.val b hb) i x T
    rw [triple_second_derivative_coordinate_for hR, triple_second_derivative_coordinate_for hC]
    by_cases hb : (x,i) ∈ layerAverageSupport S c.val
    · have hW := triple_weight_on_support hδ hRM hw c.val (x,i) hb
      have hp : 0 ≤ E * wc := mul_nonneg hE.le hwc.le
      simp only [ite_eq_left hb] at h ⊢
      constructor
      · refine (mul_le_mul hW h.1 (norm_nonneg _) hp).trans_eq ?_
        dsimp only [u, K₂, E, wc]
        field_simp [(hw.1 (layerInitialCenter c.val)).ne'] <;> ring
      · refine (mul_le_mul hW h.2 (norm_nonneg _) hp).trans_eq ?_
        dsimp only [u, K₃, E, wc]
        field_simp [(hw.1 (layerInitialCenter c.val)).ne', hη.ne'] <;> ring
    · simp only [ite_eq_right hb, mul_zero, zero_mul] at h ⊢
      have hW : 0 ≤ landauSiteWeight w x := (hw.1 _).le
      exact ⟨(mul_le_mul_of_nonneg_left h.1 hW).trans_eq (mul_zero _),
        (mul_le_mul_of_nonneg_left h.2 hW).trans_eq (mul_zero _)⟩
  have hFine : ∀ y, 0 < w y := hw.1
  refine ⟨retainedConstraintTransposeOn_of_weighted_kernel (retainedTripleSetRows Z) _ hRM₂ w (fun _ => 1) hFine
    (fun _ => zero_le_one) hK₂ ?_ μ hM hμ,
    retainedConstraintTransposeOn_of_weighted_kernel (retainedTripleSetRows Z) _ hRM₂ w (fun _ => 1) hFine
      (fun _ => zero_le_one) hK₃ ?_ μ hM hμ⟩
  · intro i x T c
    change landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ R) A B (sgl S i x T) c‖ ≤ _
    simpa only [one_mul] using (hKernel i x T c).1
  · intro i x T c
    change landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ C) A B (sgl S i x T) c‖ ≤ _
    simpa only [one_mul] using (hKernel i x T c).2

end

end CoreLean.WalkLocal
