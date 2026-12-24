module

public import CoreLean.RetainedConstraintRemainderBounds

@[expose] public section

/-! Weighted trace estimates of the retained constraint derivatives for the triple. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet BlockFormDirichlet.LayerBump SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator
open Metric Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "t[" A "]" => (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) A
local notation "logU" => (fun W : Matˣ => LogM (W : Mat))

theorem triple_weight_on_support {δ : ℝ} (hδ : 0 ≤ δ) (hRM : 4 * (S.L : ℝ) ≤ RM)
    {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w) (c : LBond S) (b : Fine × Fin 4)
    (hb : b ∈ layerAverageSupport S c) :
    landauSiteWeight w b.1 ≤ retainedAverageWeightLoss S δ * w (layerInitialCenter c) := by
  have h := (retainedAverage_weight_comparison (S := S) hδ hRM hw
    (σ := 0) (by norm_num) c b hb).1
  simpa only [retainedAverageFineWeight, retainedAverageLayerWeight, landauSiteWeight,
    neg_zero, Real.rpow_zero, mul_one] using h

theorem triple_weighted_value_on_support {δ : ℝ} (hδ : 0 ≤ δ)
    (hRM : 4 * (S.L : ℝ) ≤ RM) {w : Bp S → ℝ} (hw : RetainedAverageWeight S δ w)
    (B : Forms) (c : LBond S) (b : Fine × Fin 4) (hb : b ∈ layerAverageSupport S c) :
    c.ac * ‖B b.2 b.1‖ ≤ retainedAverageWeightLoss S δ * landauValueNorm w (-1) B / w (layerInitialCenter c) := by
  apply (le_div_iff₀ (hw.1 _)).2
  have h := (retainedAverage_weight_comparison (S := S) hδ hRM hw (σ := -1) (by norm_num) c b hb).2
  have hSample := landauValue_sample_le w (-1) B b.2 b.1
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one] at h
  have hE : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  calc
    _ = (w (layerInitialCenter c) * c.ac) * ‖B b.2 b.1‖ := by ring
    _ ≤ (retainedAverageWeightLoss S δ * retainedAverageFineWeight S w (-1) b.1) * ‖B b.2 b.1‖ :=
      mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSample hE

omit [NeZero N] in
private theorem triple_row_derivative_apply {ΩD : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A) (B : Forms) (c : retainedLayerBonds S ΩD) :
    fderiv ℂ (retainedConstraintRemainder ΩD U) A B c = fderiv ℂ (constraintRemainderRow U c.val) A B :=
  (congrArg (fun D : Forms →L[ℂ] Mat => D B) (fderiv_apply h.differentiableAt c)).symm

private theorem triple_row_cubic_derivative_apply {ΩD : Set Torus} {U : Cfg} {A : Forms}
    (h : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A) (B : Forms) (c : retainedLayerBonds S ΩD) :
    fderiv ℂ (retainedConstraintCubic ΩD U) A B c =
      fderiv ℂ (fun X => constraintRemainderRow U c.val X - C2 S (fun _ => True) logU U X X c.val) A B := by
  have hQ : DifferentiableAt ℂ (fun X => retainedConstraintQuadratic ΩD U X X) A :=
    differentiableAt_pi.2 fun c => constraintQuadraticRow_differentiableAt U c.val A
  exact (congrArg (fun D : Forms →L[ℂ] Mat => D B) (fderiv_apply (h.differentiableAt.sub hQ) c)).symm

/-- The weighted first and cubic trace transposes of the actual retained remainder. -/
theorem retained_triple_remainder_transposes (ΩD : Set Torus) {U : Cfg}
    {δ ε η C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A : Forms) (hA : t[A] ≤ η / 2)
    (μ : Rows[ΩD]) {M : ℝ} (hM : 0 ≤ M) (hμ : RetainedPairLayerBound ΩD w (-3) μ M) :
    landauValueNorm w (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (retainedConstraintRemainder ΩD U) A).toLinearMap μ) ≤
        16 * (N : ℝ) * (retainedAverageWeightLoss S δ * (C_K * t[A])) * M ∧
    landauValueNorm w (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (retainedConstraintCubic ΩD U) A).toLinearMap μ) ≤
        16 * (N : ℝ) * (retainedAverageWeightLoss S δ * (2 * C_K * t[A]^2 / η)) * M := by
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM, Nat.cast_nonneg (α := ℝ) S.L]
  have ht : 0 ≤ t[A] := constraintSize_nonneg A
  have htε : t[A] ≤ ε := (hA.trans (half_le_self hη.le)).trans hηε
  have hAn : AnalyticAt ℂ (retainedConstraintRemainder ΩD U) A :=
    analyticAt_pi_iff.2 fun c => hChart.analytic c.val A _ ht htε (constraintSize_le_on_support hRM₂ A c.val)
  let E := retainedAverageWeightLoss S δ
  have hE : 0 ≤ E := by dsimp only [E, retainedAverageWeightLoss]; positivity
  constructor
  · refine retainedConstraintTranspose_of_weighted_kernel ΩD _ hRM₂ w w hw.1
      (fun y => (hw.1 y).le) (mul_nonneg hE (mul_nonneg hCK ht)) ?_ μ hM hμ
    intro i x Z c
    change landauSiteWeight w x * ‖fderiv ℂ (retainedConstraintRemainder ΩD U) A (sgl S i x Z) c‖ ≤ _
    rw [triple_row_derivative_apply hAn]
    have h := hChart.derivative_single c.val A _ ht htε (constraintSize_le_on_support hRM₂ A c.val) i x Z
    by_cases hb : (x,i) ∈ layerAverageSupport S c.val
    · rw [ite_eq_left hb] at h ⊢
      have hW := triple_weight_on_support hδ hRM hw c.val (x,i) hb
      exact (mul_le_mul hW h (norm_nonneg _) (by positivity [hw.1 (layerInitialCenter c.val)])).trans_eq (by ring)
    · rw [ite_eq_right hb] at h ⊢
      simp only [zero_mul] at h
      exact (mul_le_mul_of_nonneg_left h (show 0 ≤ landauSiteWeight w x from (hw.1 _).le)).trans_eq (mul_zero _)
  · have hK : 0 ≤ E * (2 * C_K * t[A]^2 / η) := mul_nonneg hE (by positivity)
    refine retainedConstraintTranspose_of_weighted_kernel ΩD _ hRM₂ w w hw.1
      (fun y => (hw.1 y).le) hK ?_ μ hM hμ
    intro i x Z c
    let K := if (x,i) ∈ layerAverageSupport S c.val then C_K * ((a0 S)^4 / c.val.ac^4) * ‖Z‖ else 0
    have hK₀ : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
    have h := constraintRemainderRow_chart_bounds U c.val A (sgl S i x Z) (hChart.analytic_zero c.val)
      hη ht hK₀ (constraintSize_le_on_support hRM₂ A c.val)
      (fun Y u hu huη hY => ⟨hChart.analytic c.val Y u hu (huη.trans hηε) hY,
        hChart.derivative_single c.val Y u hu (huη.trans hηε) hY i x Z⟩)
    change landauSiteWeight w x * ‖fderiv ℂ (retainedConstraintCubic ΩD U) A (sgl S i x Z) c‖ ≤ _
    rw [triple_row_cubic_derivative_apply hAn]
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
theorem retained_triple_quadratic_transpose_on_form (ΩD : Set Torus) {U : Cfg}
    {δ ε C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A : Forms)
    (μ : Rows[ΩD]) {M : ℝ} (hM : 0 ≤ M) (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ M) :
    landauValueNorm w (-3) (retainedConstraintTranspose ΩD
      ((2 : ℂ) • LinearMap.pi fun c : retainedLayerBonds S ΩD =>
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
  refine retainedConstraintTranspose_of_weighted_kernel ΩD _ hRM₂ w (fun _ => 1) hw.1
    (fun _ => zero_le_one) (show 0 ≤ 2 * C_Q * E^2 * n by positivity) ?_ μ hM hμ
  intro i x Z c
  let wc := w (layerInitialCenter c.val)
  let u := E * n / wc
  have hwc : 0 < wc := hw.1 _
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hE hn) hwc.le
  have h := hChart.quadratic_single c.val A u hu (fun b hb => triple_weighted_value_on_support hδ hRM hw A c.val b hb) i x Z
  change landauSiteWeight w x * ‖(2 : ℂ) • C2 S (fun _ => True) logU U A (sgl S i x Z) c.val‖ ≤ _
  rw [RemainderLink.C2_symm S (fun _ => True) logU U c.val (hChart.analytic_zero c.val).contDiffAt A (sgl S i x Z),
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
    have h0 : ‖C2 S (fun _ => True) logU U (sgl S i x Z) A c.val‖ ≤ 0 := h
    rw [norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)), norm_zero, mul_zero, mul_zero]

omit [NeZero N] in
private theorem triple_row_ray_size (c : LBond S) (A B : Forms) (z : ℂ) {t u : ℝ}
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hB : ∀ b ∈ layerAverageSupport S c, c.ac * ‖B b.2 b.1‖ ≤ u) :
    ∀ b ∈ layerAverageSupport S c, c.ac * ‖(A + z • B) b.2 b.1‖ ≤ t + ‖z‖ * u := by
  intro b hb
  simp only [Pi.add_apply, Pi.smul_apply]
  calc
    _ ≤ c.ac * (‖A b.2 b.1‖ + ‖z • B b.2 b.1‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) c.ac_pos.le
    _ = c.ac * ‖A b.2 b.1‖ + ‖z‖ * (c.ac * ‖B b.2 b.1‖) := by rw [norm_smul]; ring
    _ ≤ _ := add_le_add (hA b hb) (mul_le_mul_of_nonneg_left (hB b hb) (norm_nonneg _))

omit [NeZero N] in
private theorem triple_row_cauchy_second (F : Forms → Mat) (A B Z : Forms) {r K : ℝ}
    (hr : 0 < r) (hChart : ∀ z ∈ ball (0 : ℂ) r,
      AnalyticAt ℂ F (A + z • B) ∧ ‖fderiv ℂ F (A + z • B) Z‖ ≤ K) :
    ‖fderiv ℂ (fderiv ℂ F) A B Z‖ ≤ K / r := by
  let g (z : ℂ) := fderiv ℂ F (A + z • B) Z
  let ev := ContinuousLinearMap.apply ℂ Mat Z
  have hRay (z : ℂ) : AnalyticAt ℂ (fun u : ℂ => A + u • B) z :=
    analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have hg (z : ℂ) (hz : z ∈ ball 0 r) : AnalyticAt ℂ g z :=
    (ev.analyticAt _).comp (f := fun u => fderiv ℂ F (A + u • B))
      ((hChart z hz).1.fderiv.comp (f := fun u : ℂ => A + u • B) (hRay z))
  have hg' : DifferentiableOn ℂ g (ball 0 r) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have h := CauchyBanach.norm_deriv_le_of_ball hr hg' (fun z hz => (hChart z hz).2)
  have hF : AnalyticAt ℂ F A := by simpa only [zero_smul, add_zero] using (hChart 0 (mem_ball_self hr)).1
  have hLine : HasDerivAt (fun u : ℂ => A + u • B) B 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  have hfd := hF.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine
    (by rw [zero_smul, add_zero])
  have hd := ev.hasFDerivAt.comp_hasDerivAt 0 hfd
  have he : deriv g 0 = fderiv ℂ (fderiv ℂ F) A B Z := hd.deriv
  rwa [he] at h

/-- Cauchy's estimate for the physical second-derivative kernels, retaining
the exact volume factor and the zero values off the row support. -/
theorem retained_triple_remainder_second_row_of_row_bounds (U : Cfg) (c : LBond S)
    {ε η C_K : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hZero : AnalyticAt ℂ (remMap S (fun _ => True) logU U c) 0)
    (hAnalytic : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      AnalyticAt ℂ (constraintRemainderRow U c) A)
    (hKernel : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      ∀ i x (Z : Mat), ‖fderiv ℂ (constraintRemainderRow U c) A (sgl S i x Z)‖ ≤
        (if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0) * t)
    (A B : Forms) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (htη : t ≤ η / 4)
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hB : ∀ b ∈ layerAverageSupport S c, c.ac * ‖B b.2 b.1‖ ≤ u)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    let K := if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0
    ‖fderiv ℂ (fderiv ℂ (constraintRemainderRow U c)) A B (sgl S i x Z)‖ ≤ 2 * K * u ∧
    ‖fderiv ℂ (fderiv ℂ (fun W => constraintRemainderRow U c W - C2 S (fun _ => True) logU U W W c))
        A B (sgl S i x Z)‖ ≤ (8 / η) * K * t * u := by
  intro K
  let G (W : Forms) := constraintRemainderRow U c W - C2 S (fun _ => True) logU U W W c
  have hK : 0 ≤ K := by dsimp only [K]; split_ifs <;> positivity
  have hData (W : Forms) (z : ℝ) (hz : 0 ≤ z) (hzη : z ≤ η)
      (hW : ∀ b ∈ layerAverageSupport S c, c.ac * ‖W b.2 b.1‖ ≤ z) :
      AnalyticAt ℂ (constraintRemainderRow U c) W ∧
        ‖fderiv ℂ (constraintRemainderRow U c) W (sgl S i x Z)‖ ≤ K * z :=
    ⟨hAnalytic W z hz (hzη.trans hηε) hW,
      hKernel W z hz (hzη.trans hηε) hW i x Z⟩
  constructor
  · let r := η / (4 * u)
    have hr : 0 < r := div_pos hη (by positivity)
    have h := triple_row_cauchy_second (constraintRemainderRow U c) A B (sgl S i x Z) hr (K := K * (η / 2)) ?_
    · refine h.trans_eq ?_
      dsimp only [r]
      field_simp [hη.ne']
      ring
    intro z hz
    have hzu : ‖z‖ * u ≤ η / 4 := by
      have hzn := (mem_ball_zero_iff.1 hz).le
      have h := (le_div_iff₀ (show 0 < 4 * u from by positivity)).mp hzn
      linarith only [h]
    have ht' : t + ‖z‖ * u ≤ η / 2 := by linarith only [htη, hzu]
    obtain ⟨ha, hD⟩ := hData (A + z • B) _ (by positivity) (ht'.trans (half_le_self hη.le))
      (triple_row_ray_size c A B z hA hB)
    exact ⟨ha, hD.trans (mul_le_mul_of_nonneg_left ht' hK)⟩
  · let r := t / u
    have hr : 0 < r := div_pos ht hu
    have h := triple_row_cauchy_second G A B (sgl S i x Z) hr (K := 2 * K * (2 * t)^2 / η) ?_
    · refine h.trans_eq ?_
      dsimp only [r]
      field_simp [ht.ne', hη.ne']
      ring
    intro z hz
    let s := t + ‖z‖ * u
    have hs : 0 ≤ s := by dsimp only [s]; positivity
    have hs₂ : s ≤ 2 * t := by
      have he := (le_div_iff₀ hu).mp (mem_ball_zero_iff.1 hz).le
      dsimp only [s]
      linarith only [he]
    have hsη : s ≤ η / 2 := hs₂.trans (by linarith only [htη])
    have hW := triple_row_ray_size c A B z hA hB
    have hA₁ := (hData (A + z • B) s hs (hsη.trans (half_le_self hη.le)) hW).1
    let Q := ((C2 S (fun _ => True) logU U).compr₂ (LinearMap.proj c)).toContinuousBilinearMap
    have hDiag : AnalyticAt ℂ (fun W : Forms => (W,W)) (A + z • B) := analyticAt_id.prod analyticAt_id
    have hQ : AnalyticAt ℂ (fun W => C2 S (fun _ => True) logU U W W c) (A + z • B) :=
      (Q.analyticAt_bilinear (A + z • B, A + z • B)).comp (f := fun W : Forms => (W,W)) hDiag
    refine ⟨hA₁.sub hQ, ?_⟩
    have hBound := (constraintRemainderRow_chart_bounds U c (A + z • B) (sgl S i x Z)
      hZero hη hs hK hW hData).2 hsη
    exact hBound.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hs₂ 2) (by positivity)) hη.le)

/-- Cauchy's estimate for the physical second-derivative kernels, retaining
the exact volume factor and the zero values off the row support. -/
theorem retained_triple_remainder_second_row (U : Cfg) (c : LBond S)
    {ε η C₂ C₃ C_Q C_K : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (A B : Forms) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (htη : t ≤ η / 4)
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hB : ∀ b ∈ layerAverageSupport S c, c.ac * ‖B b.2 b.1‖ ≤ u)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    let K := if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0
    ‖fderiv ℂ (fderiv ℂ (constraintRemainderRow U c)) A B (sgl S i x Z)‖ ≤ 2 * K * u ∧
    ‖fderiv ℂ (fderiv ℂ (fun W => constraintRemainderRow U c W - C2 S (fun _ => True) logU U W W c))
        A B (sgl S i x Z)‖ ≤ (8 / η) * K * t * u :=
  retained_triple_remainder_second_row_of_row_bounds U c hη hηε hCK (hChart.analytic_zero c)
    (hChart.analytic c) (hChart.derivative_single c) A B ht hu htη hA hB i x Z

theorem triple_row_second_at_nonnegative_of_row_bounds (U : Cfg) (c : LBond S)
    {ε η C_K : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hZero : AnalyticAt ℂ (remMap S (fun _ => True) logU U c) 0)
    (hAnalytic : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      AnalyticAt ℂ (constraintRemainderRow U c) A)
    (hKernel : ∀ (A : Forms) t, 0 ≤ t → t ≤ ε →
      (∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t) →
      ∀ i x (Z : Mat), ‖fderiv ℂ (constraintRemainderRow U c) A (sgl S i x Z)‖ ≤
        (if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0) * t)
    (A B : Forms) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (htη : t ≤ η / 8)
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hB : ∀ b ∈ layerAverageSupport S c, c.ac * ‖B b.2 b.1‖ ≤ u)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    let K := if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0
    ‖fderiv ℂ (fderiv ℂ (constraintRemainderRow U c)) A B (sgl S i x Z)‖ ≤ 2 * K * u ∧
    ‖fderiv ℂ (fderiv ℂ (fun W => constraintRemainderRow U c W - C2 S (fun _ => True) logU U W W c))
        A B (sgl S i x Z)‖ ≤ (8 / η) * K * t * u := by
  intro K
  have hmargin : t < η / 4 := htη.trans_lt (by linarith only [hη])
  have hBound (s : ℝ) (hs₁ : t < s) (hs₂ : s ≤ η / 4) :=
    retained_triple_remainder_second_row_of_row_bounds U c hη hηε hCK hZero hAnalytic hKernel A B (ht.trans_lt hs₁) hu hs₂
      (fun b hb => (hA b hb).trans hs₁.le) hB i x Z
  refine ⟨(hBound (η / 4) hmargin le_rfl).1, ?_⟩
  have hLimit : Tendsto (fun s : ℝ => (8 / η) * K * s * u) (𝓝[>] t) (𝓝 ((8 / η) * K * t * u)) :=
    ((continuousAt_const.mul continuousAt_id).mul_const u).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hLimit ?_
  have hRight : ∀ᶠ s : ℝ in 𝓝[>] t, t < s := self_mem_nhdsWithin
  have hLeft : ∀ᶠ s : ℝ in 𝓝[>] t, s < η / 4 :=
    (show ∀ᶠ s : ℝ in 𝓝 t, s < η / 4 from Iio_mem_nhds hmargin).filter_mono nhdsWithin_le_nhds
  filter_upwards [hRight, hLeft] with s hs₁ hs₂
  exact (hBound s hs₁ hs₂.le).2

private theorem triple_row_second_at_nonnegative (U : Cfg) (c : LBond S)
    {ε η C₂ C₃ C_Q C_K : ℝ} (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (A B : Forms) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) (htη : t ≤ η / 8)
    (hA : ∀ b ∈ layerAverageSupport S c, c.ac * ‖A b.2 b.1‖ ≤ t)
    (hB : ∀ b ∈ layerAverageSupport S c, c.ac * ‖B b.2 b.1‖ ≤ u)
    (i : Fin 4) (x : Fine) (Z : Mat) :
    let K := if (x,i) ∈ layerAverageSupport S c then C_K * ((a0 S)^4 / c.ac^4) * ‖Z‖ else 0
    ‖fderiv ℂ (fderiv ℂ (constraintRemainderRow U c)) A B (sgl S i x Z)‖ ≤ 2 * K * u ∧
    ‖fderiv ℂ (fderiv ℂ (fun W => constraintRemainderRow U c W - C2 S (fun _ => True) logU U W W c))
        A B (sgl S i x Z)‖ ≤ (8 / η) * K * t * u :=
  triple_row_second_at_nonnegative_of_row_bounds U c hη hηε hCK (hChart.analytic_zero c)
    (hChart.analytic c) (hChart.derivative_single c) A B ht hu htη hA hB i x Z

omit [NeZero N] in
theorem triple_second_derivative_coordinate_for {ι : Type*} [Fintype ι] {F : Forms → ι → Mat}
    {A : Forms} (hF : AnalyticAt ℂ F A) (B Z : Forms) (c : ι) :
    fderiv ℂ (fderiv ℂ F) A B Z c = fderiv ℂ (fderiv ℂ (fun X => F X c)) A B Z := by
  let ev := ContinuousLinearMap.apply ℂ (ι → Mat) Z
  let p : (ι → Mat) →L[ℂ] Mat := ContinuousLinearMap.proj c
  have hLeft := p.hasFDerivAt.comp A (ev.hasFDerivAt.comp A hF.fderiv.differentiableAt.hasFDerivAt)
  have hRightA : AnalyticAt ℂ (fun X => F X c) A := (p.analyticAt _).comp hF
  have hRight := (ContinuousLinearMap.apply ℂ Mat Z).hasFDerivAt.comp A
    hRightA.fderiv.differentiableAt.hasFDerivAt
  have he : (fun X => fderiv ℂ F X Z c) =ᶠ[𝓝 A] fun X => fderiv ℂ (fun Y => F Y c) X Z := by
    filter_upwards [hF.eventually_analyticAt] with X hX
    exact (congrArg (fun D : Forms →L[ℂ] Mat => D Z) (fderiv_apply hX.differentiableAt c)).symm
  exact congrArg (fun D : Forms →L[ℂ] Mat => D B) ((hLeft.congr_of_eventuallyEq he.symm).unique hRight)

omit [NeZero N] in
private theorem triple_second_derivative_coordinate {ΩD : Set Torus} {F : Forms → Rows[ΩD]}
    {A : Forms} (hF : AnalyticAt ℂ F A) (B Z : Forms) (c : retainedLayerBonds S ΩD) :
    fderiv ℂ (fderiv ℂ F) A B Z c = fderiv ℂ (fderiv ℂ (fun X => F X c)) A B Z :=
  triple_second_derivative_coordinate_for hF B Z c

/-- The weighted transposes of the second derivatives, with the weight on
the differentiated fine form and the order-minus-three layer source unweighted. -/
theorem retained_triple_remainder_second_transposes (ΩD : Set Torus) {U : Cfg}
    {δ ε η C₂ C₃ C_Q C_K : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hηε : η ≤ ε) (hCK : 0 ≤ C_K)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hChart : ConstraintRemainderRowBounds U ε C₂ C₃ C_Q C_K)
    (w : Bp S → ℝ) (hw : RetainedAverageWeight S δ w) (A B : Forms) (hA : t[A] ≤ η / 8)
    (μ : Rows[ΩD]) {M : ℝ} (hM : 0 ≤ M) (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ M) :
    let E := retainedAverageWeightLoss S δ
    let n := landauValueNorm w (-1) B
    landauValueNorm w (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (fderiv ℂ (retainedConstraintRemainder ΩD U)) A B).toLinearMap μ) ≤
        16 * (N : ℝ) * (2 * C_K * E^2 * n) * M ∧
    landauValueNorm w (-3) (retainedConstraintTranspose ΩD
      (fderiv ℂ (fderiv ℂ (retainedConstraintCubic ΩD U)) A B).toLinearMap μ) ≤
        16 * (N : ℝ) * ((8 / η) * C_K * E^2 * t[A] * n) * M := by
  intro E n
  have hE : 0 < E := by dsimp only [E, retainedAverageWeightLoss]; positivity [S.Lpos]
  have hn : 0 ≤ n := by
    apply Real.sSup_nonneg
    rintro _ ⟨i, x, rfl⟩
    exact mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)
  have ht : 0 ≤ t[A] := constraintSize_nonneg A
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM, Nat.cast_nonneg (α := ℝ) S.L]
  let R := retainedConstraintRemainder ΩD U
  let C := retainedConstraintCubic ΩD U
  have htε : t[A] ≤ ε := hA.trans ((by linarith only [hη] : η / 8 ≤ η).trans hηε)
  have hR : AnalyticAt ℂ R A := analyticAt_pi_iff.2 fun c =>
    hChart.analytic c.val A _ ht htε (constraintSize_le_on_support hRM₂ A c.val)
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
  have hKernel (i : Fin 4) (x : Fine) (Z : Mat) (c : retainedLayerBonds S ΩD) :
      (landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ R) A B (sgl S i x Z) c‖ ≤
        if (x,i) ∈ layerAverageSupport S c.val then K₂ * ((a0 S)^4 / c.val.ac^4) * ‖Z‖ else 0) ∧
      (landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ C) A B (sgl S i x Z) c‖ ≤
        if (x,i) ∈ layerAverageSupport S c.val then K₃ * ((a0 S)^4 / c.val.ac^4) * ‖Z‖ else 0) := by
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
    have h := triple_row_second_at_nonnegative U c.val hη hηε hCK hChart A B ht hu hA
      (constraintSize_le_on_support hRM₂ A c.val)
      (fun b hb => triple_weighted_value_on_support hδ hRM hw B c.val b hb) i x Z
    rw [triple_second_derivative_coordinate hR, triple_second_derivative_coordinate hC]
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
  refine ⟨retainedConstraintTranspose_of_weighted_kernel ΩD _ hRM₂ w (fun _ => 1) hFine
    (fun _ => zero_le_one) hK₂ ?_ μ hM hμ,
    retainedConstraintTranspose_of_weighted_kernel ΩD _ hRM₂ w (fun _ => 1) hFine
      (fun _ => zero_le_one) hK₃ ?_ μ hM hμ⟩
  · intro i x Z c
    change landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ R) A B (sgl S i x Z) c‖ ≤ _
    simpa only [one_mul] using (hKernel i x Z c).1
  · intro i x Z c
    change landauSiteWeight w x * ‖fderiv ℂ (fderiv ℂ C) A B (sgl S i x Z) c‖ ≤ _
    simpa only [one_mul] using (hKernel i x Z c).2

end

end CoreLean.WalkLocal
