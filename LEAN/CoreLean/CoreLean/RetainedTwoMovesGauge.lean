module

public import CoreLean.RetainedTwoMoves
public import CoreLean.RetainedAdmissiblePrincipalHolomorphy
public import CoreLean.CauchyBanach

@[expose] public section

/-! Local control of the connecting gauge using the holomorphic block chart. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge RetainedAdmissiblePair
  RelativeAverage LatticeKappa WalkLocal Metric MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

theorem twoMoves_mask_norm (S : SeqDom) (p : BPt S) (K : Forms[S]) {η : ℝ} (hη : 0 ≤ η)
    (hK : ∀ i x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ i) ∈ S.Δy p.val →
      sp S.L S.k p.val.1 * ‖K i x‖ ≤ η) :
    ‖determiningBlockForm S p K‖ ≤ η / sp S.L S.k p.val.1 := by
  classical
  have ha : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  have he : 0 ≤ η / sp S.L S.k p.val.1 := div_nonneg hη ha.le
  refine (pi_norm_le_iff_of_nonneg he).2 fun i => (pi_norm_le_iff_of_nonneg he).2 fun x => ?_
  unfold determiningBlockForm
  split_ifs with h
  · exact (le_div_iff₀ ha).2 (by rw [mul_comm]; exact hK i x h.1 h.2)
  · simpa only [norm_zero] using he

theorem twoMoves_mask_sub (S : SeqDom) (p : BPt S) (K₁ K₂ : Forms[S]) :
    determiningBlockForm S p K₂ - determiningBlockForm S p K₁ = determiningBlockForm S p (K₂ - K₁) := by
  classical
  funext i x
  simp only [Pi.sub_apply, determiningBlockForm]
  split_ifs <;> simp only [Pi.sub_apply, sub_zero]

private theorem twoMoves_gauge_norm (u v : Matˣ) (hu : ‖(u : Mat) - 1‖ ≤ 1 / 4) :
    ‖((v * u⁻¹ : Matˣ) : Mat) - 1‖ ≤ 2 * ‖(v : Mat) - (u : Mat)‖ := by
  have hInv : ‖((u⁻¹ : Matˣ) : Mat)‖ ≤ 2 := by
    have h := (CubeGaugeArith.norm_inv_sub_one_le (u : Mat) (hu.trans (by norm_num))).2.1
    rwa [Ring.inverse_unit] at h
  rw [show ((v * u⁻¹ : Matˣ) : Mat) - 1 = ((v : Mat) - (u : Mat)) * (↑(u⁻¹) : Mat) by
    rw [sub_mul, Units.val_mul, Units.mul_inv]]
  exact (norm_mul_le _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hInv (norm_nonneg _))

private theorem twoMoves_adjoint_norm (u : Matˣ) (hu : ‖(u : Mat) - 1‖ ≤ 1 / 4) (X : Mat) :
    ‖Ad u X‖ ≤ 2 * ‖X‖ := by
  have hu₁ : ‖(u : Mat)‖ ≤ 5 / 4 := by
    have h := norm_add_le ((u : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel] at h
    linarith [norm_one_mat_le (N := N)]
  have hu₂ : ‖((u⁻¹ : Matˣ) : Mat)‖ ≤ 3 / 2 := by
    have hInv := (CubeGaugeArith.norm_inv_sub_one_le (u : Mat) (hu.trans (by norm_num))).2.2
    rw [Ring.inverse_unit] at hInv
    have h := norm_add_le ((↑(u⁻¹) : Mat) - 1) (1 : Mat)
    rw [sub_add_cancel] at h
    linarith [norm_one_mat_le (N := N)]
  unfold Ad
  calc
    _ ≤ ‖(u : Mat)‖ * ‖X‖ * ‖(↑(u⁻¹) : Mat)‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (5 / 4) * ‖X‖ * (3 / 2) := by gcongr
    _ ≤ 2 * ‖X‖ := by linarith [norm_nonneg X]

theorem twoMoves_mask_analytic (S : SeqDom) (p : BPt S) (A : Forms[S]) :
    AnalyticAt ℂ (fun B : Forms[S] => ((0 : Forms[S]), determiningBlockForm S p B)) A := by
  refine analyticAt_const.prod ?_
  refine analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun z => ?_
  classical
  unfold determiningBlockForm
  split_ifs
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fine[S] => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Fine[S] → Mat) i)).analyticAt A
  · exact analyticAt_const

/-- Changing the fluctuation inside a determining block changes its principal
gauge by at most a fixed multiple of the scaled supremum of the change. -/
theorem retained_two_moves_principal_gauge_bound (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (S : SeqDom), hS S = h → ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ 2 * r →
      IsGField G U → (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ (p : BPt S) (K₁ K₂ : Forms[S]) (η : ℝ), 0 ≤ η →
        (∀ i x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ i) ∈ S.Δy p.val →
          let a := sp S.L S.k p.val.1
          a * ‖K₁ i x‖ ≤ r / 2 ∧ a * ‖K₂ i x‖ ≤ r / 2 ∧ a * ‖(K₂ - K₁) i x‖ ≤ η) →
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
          let w₁ := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K₁))
          let w₂ := principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K₂))
          ‖(retainedTwoMovesGauge (S := S) w₁ w₂ x : Mat) - 1‖ ≤ C * η ∧
          ∀ X : Mat, ‖Ad (w₁ x) X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨c₄, _, cSmall, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1 / 4) (by norm_num)
  let r := cSmall / 2
  have hr : 0 < r := half_pos hc
  refine ⟨r, r⁻¹, hr, inv_pos.mpr hr, ?_⟩
  intro S hSh U α hα hSmall hU hPla p K₁ K₂ η hη hK x hx w₁ w₂
  have hScale : (S.L : ℝ)^2 * α ≤ cSmall := hSmall.trans_eq (by dsimp [r]; ring)
  let a := sp S.L S.k p.val.1
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hBall : 0 < r / a := div_pos hr ha
  let F (A : Forms[S]) : Mat := (pairTransformation S U 0 (determiningBlockForm S p A) x : Mat) - 1
  have hInstance (A : Forms[S]) (hA : ‖A‖ ≤ r / a) :
      AdmissiblePairAt G S U 0 (determiningBlockForm S p A) c₄ C₁ C₂ ∧ ‖F A‖ ≤ 1 / 4 := by
    have hB := hPair S hSh U 0 (determiningBlockForm S p A) α hα hScale hU hPla
    have hPoint (i : Fin 4) (z : Fine[S]) : vectorBlockSpacing S z * ‖determiningBlockForm S p A i z‖ ≤ r := by
      classical
      unfold determiningBlockForm
      split_ifs with hz
      · rw [determiningBlock_local_spacing S p z hz.1]
        have hLocal : ‖A i z‖ ≤ r / a :=
          ((norm_le_pi_norm (A i) z).trans (norm_le_pi_norm A i)).trans hA
        exact (mul_comm a _).trans_le ((le_div_iff₀ ha).mp hLocal)
      · rw [norm_zero, mul_zero]
        exact hr.le
    obtain ⟨hPairAt, hNear⟩ := hB fun i z =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using hr.le, hPoint i z⟩
    exact ⟨hPairAt, hNear x⟩
  let M₁ := determiningBlockForm S p K₁
  let M₂ := determiningBlockForm S p K₂
  have hHalf₁ : ‖M₁‖ ≤ (r / a) / 2 :=
    (twoMoves_mask_norm S p K₁ (div_nonneg hr.le (by norm_num)) (fun i x h₁ h₂ => (hK i x h₁ h₂).1)).trans_eq (by ring)
  have hHalf₂ : ‖M₂‖ ≤ (r / a) / 2 :=
    (twoMoves_mask_norm S p K₂ (div_nonneg hr.le (by norm_num)) (fun i x h₁ h₂ => (hK i x h₁ h₂).2.1)).trans_eq (by ring)
  have hDiff : ‖M₂ - M₁‖ ≤ η / a := by
    rw [show M₂ - M₁ = determiningBlockForm S p (K₂ - K₁) from twoMoves_mask_sub S p K₁ K₂]
    exact twoMoves_mask_norm S p (K₂ - K₁) hη fun i x h₁ h₂ => (hK i x h₁ h₂).2.2
  have hAnalytic (A : Forms[S]) (hA : ‖A‖ ≤ r / a) : AnalyticAt ℂ F A := by
    have hPairA := (hInstance A hA).1.holomorphic x
    have hComp := hPairA.comp_of_eq (twoMoves_mask_analytic S p A) rfl
    exact hComp.sub analyticAt_const
  have hIdem (A : Forms[S]) : determiningBlockForm S p (determiningBlockForm S p A) = determiningBlockForm S p A := by
    classical
    funext i z
    simp only [determiningBlockForm]
    split_ifs <;> rfl
  have hW (K : Forms[S]) (hNorm : ‖determiningBlockForm S p K‖ ≤ (r / a) / 2) :
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • K)) x : Mat) - 1 =
        F (determiningBlockForm S p K) := by
    have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
      (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
        (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
    have hAgree : ∀ i z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ i) ∈ S.Δy p.val →
        K i z = determiningBlockForm S p K i z := by
      classical
      intro i z h₁ h₂
      rw [determiningBlockForm, if_pos ⟨h₁, h₂⟩]
    have hLocal := principalAdmissibleTransformation_move_congr_on_determining_block S .mean p hSize
      (U₀ := U) (U₀' := U) (fun _ _ _ _ => rfl) hAgree x hx
    have hPrincipal := (hInstance (determiningBlockForm S p K) (hNorm.trans (by linarith))).1.principal x
    simp only [hIdem, smul_zero, moveC_zero] at hPrincipal
    unfold F
    rw [hLocal, hPrincipal, hIdem]
  have hF₁ : (w₁ x : Mat) - 1 = F M₁ := hW K₁ hHalf₁
  have hF₂ : (w₂ x : Mat) - 1 = F M₂ := hW K₂ hHalf₂
  have hCauchy := CauchyBanach.norm_sub_le_of_ball (F := F) (M := 1 / 4) hBall
    (fun A hA => (hAnalytic A (mem_ball_zero_iff.mp hA).le).differentiableAt.differentiableWithinAt)
    (fun A hA => (hInstance A (mem_ball_zero_iff.mp hA).le).2) hHalf₁ hHalf₂
  rw [← hF₁, ← hF₂, sub_sub_sub_cancel_right] at hCauchy
  have hNear : ‖(w₁ x : Mat) - 1‖ ≤ 1 / 4 := by
    rw [hF₁]
    exact (hInstance M₁ (hHalf₁.trans (by linarith))).2
  refine ⟨?_, twoMoves_adjoint_norm (w₁ x) hNear⟩
  change ‖((w₂ x * (w₁ x)⁻¹ : Matˣ) : Mat) - 1‖ ≤ r⁻¹ * η
  refine (twoMoves_gauge_norm (w₁ x) (w₂ x) hNear).trans ?_
  calc
    2 * ‖(w₂ x : Mat) - (w₁ x : Mat)‖ ≤ 2 * (2 * (1 / 4) / (r / a) * ‖M₂ - M₁‖) :=
      mul_le_mul_of_nonneg_left hCauchy (by norm_num)
    _ ≤ 2 * (2 * (1 / 4) / (r / a) * (η / a)) := by gcongr
    _ = r⁻¹ * η := by field_simp; ring

/-- The relative field and gauge satisfy the same local estimate for any
two small fluctuations in the principal block chart. -/
theorem retained_two_moves_block_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r Ctm : ℝ, 0 < r ∧ 0 < Ctm ∧
    ∀ S : SeqDom, hS S = h → ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ 2 * r →
      IsGField G U → (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    ∀ (p : BPt S) (K₁ K₂ : Forms[S]) (η : ℝ), 0 ≤ η →
      (∀ i x, ‖aC S • K₁ i x‖ ≤ 1 / 256) → (∀ i x, ‖aC S • K₂ i x‖ ≤ 1 / 256) →
      (∀ i x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ i) ∈ S.Δy p.val →
        sp S.L S.k p.val.1 * ‖K₁ i x‖ ≤ r / 2 ∧ sp S.L S.k p.val.1 * ‖K₂ i x‖ ≤ r / 2) →
      (∀ x : Fine[S], S.ef x ∈ S.Δy p.val → sp S.L S.k p.val.1 * ‖fun i => (K₂ - K₁) i x‖ ≤ η) →
      let Z₁ := AverageHolo.moveC U (aC S • K₁)
      let Z₂ := AverageHolo.moveC U (aC S • K₂)
      let w₁ := principalAdmissibleTransformation S .mean U Z₁
      let w₂ := principalAdmissibleTransformation S .mean U Z₂
      let A := gaugeForm S w₁ (retainedTwoMovesRelativeForm S K₁ K₂)
      let w := retainedTwoMovesGauge (S := S) w₁ w₂
      Z₂.gauge w₂ = (AverageHolo.moveC (Z₁.gauge w₁) (aC S • A)).gauge w ∧
        ∀ x : Fine[S], S.ef x ∈ S.Δy p.val →
          sp S.L S.k p.val.1 * ‖fun i => A i x‖ + ‖(w x : Mat) - 1‖ ≤ Ctm * η := by
  obtain ⟨r, C, hr, hC, hGauge⟩ := retained_two_moves_principal_gauge_bound G hGc h hh
  refine ⟨r, 4 + C, hr, by positivity, ?_⟩
  intro S hS U α hα hα' hU hPla p K₁ K₂ η hη h₁ h₂ hScaled hValue Z₁ Z₂ w₁ w₂ A w
  obtain ⟨hMove, hRelative⟩ := retained_two_moves_relative U K₁ K₂ w₁ w₂ h₁ h₂
  refine ⟨hMove, ?_⟩
  let a := sp S.L S.k p.val.1
  have ha : 0 ≤ a := (show 0 < a from Lattices.sp_pos S.Lpos _).le
  have hGaugeLocal := hGauge S hS U α hα hα' hU hPla p K₁ K₂ η hη
    (fun i x hx hx' => ⟨(hScaled i x hx hx').1, (hScaled i x hx hx').2,
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => (K₂ - K₁) i x) i) ha).trans (hValue x hx)⟩)
  intro x hx
  obtain ⟨hGaugeX, hAd⟩ := hGaugeLocal x hx
  have hForm : ‖fun i => A i x‖ ≤ 4 * ‖fun i => (K₂ - K₁) i x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    calc
      ‖A i x‖ ≤ 2 * ‖retainedTwoMovesRelativeForm S K₁ K₂ i x‖ := hAd _
      _ ≤ 2 * (2 * ‖(K₂ - K₁) i x‖) := mul_le_mul_of_nonneg_left (hRelative i x) (by norm_num)
      _ ≤ 4 * ‖fun i => (K₂ - K₁) i x‖ := by
        nlinarith only [norm_le_pi_norm (fun i => (K₂ - K₁) i x) i]
  have hForm' : a * ‖fun i => A i x‖ ≤ 4 * η := calc
    _ ≤ a * (4 * ‖fun i => (K₂ - K₁) i x‖) := mul_le_mul_of_nonneg_left hForm ha
    _ = 4 * (a * ‖fun i => (K₂ - K₁) i x‖) := by ring
    _ ≤ 4 * η := mul_le_mul_of_nonneg_left (hValue x hx) (by norm_num)
  exact (add_le_add hForm' hGaugeX).trans_eq (by ring)

end

end CoreLean.RetainedVariational
