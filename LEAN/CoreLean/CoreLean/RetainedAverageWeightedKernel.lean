import CoreLean.RetainedAverageWeightedBounds

/-! From the weighted response of the fine Green operator to the
scaled physical layer kernel. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SmallFieldBlocks SFBounds
  BlockFormDirichlet BlockFormDirichlet.LayerBump
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qstar[" U "]" => QseqStar S (fun _ => True) logM U
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

set_option maxHeartbeats 2200000 in
/-- The scaled entry estimate at the manuscript rate and coefficient. -/
theorem retainedAverage_scaled_entry_of_layer_response (U : Config N (SequenceAverages.N0 S))
    {δ₀ C_Q : ℝ} (hδ : 0 ≤ δ₀) (F : Module.End ℂ Forms) (B : ℝ)
    (hLayer : ∀ w : Bp S → ℝ, RetainedAverageWeight S δ₀ w →
      ∀ (ν : Layer → Mat) (M : ℝ), 0 ≤ M →
        (∀ p, retainedAverageLayerWeight S w (-3) p * ‖ν p‖ ≤ M) →
        ∀ c, retainedAverageLayerWeight S w (-1) c * ‖Q[U] (F (Qstar[U] ν)) c‖ ≤
          retainedAverageEntryConstant (N := N) S δ₀ C_Q * B * M)
    (c p : Layer) (Z : Mat) :
    ‖scaledLayerAverageGreenEntry S U F c p Z‖ ≤
      retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
        Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖ := by
  let w (y : Bp S) := Real.exp (δ₀ / 8 * dB S y (layerInitialCenter p))
  have hw : RetainedAverageWeight S δ₀ w := by
    refine ⟨fun _ => Real.exp_pos _, fun y z => ?_⟩
    dsimp only [w]
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (S.dF_triangle _ _ _) (by positivity))
  let ν : Layer → Mat := Pi.single p Z
  let M := p.ac ^ 3 * ‖Z‖
  let V := F (Qstar[U] ν)
  have hM : 0 ≤ M := mul_nonneg (pow_nonneg p.ac_pos.le _) (norm_nonneg _)
  have hν (b : Layer) : retainedAverageLayerWeight S w (-3) b * ‖ν b‖ ≤ M := by
    by_cases he : b = p
    · subst b
      simp [ν, retainedAverageLayerWeight, w, dB, S.dF_self, M]
    · simpa [ν, Pi.single_eq_of_ne he] using hM
  have hOutput := hLayer w hw ν M hM hν c
  let e := w (layerInitialCenter c)
  have he : 0 < e := Real.exp_pos _
  have hp : 0 < p.ac ^ 3 := pow_pos p.ac_pos _
  have hOutput' : (e * c.ac) * ‖Q[U] V c‖ ≤ retainedAverageEntryConstant (N := N) S δ₀ C_Q * B * M := by
    simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, e] using hOutput
  have hfactor : 0 ≤ e⁻¹ * (p.ac ^ 3)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr he.le) (inv_nonneg.mpr hp.le)
  calc
    _ = (e⁻¹ * (p.ac ^ 3)⁻¹) * ((e * c.ac) * ‖Q[U] V c‖) := by
      rw [scaledLayerAverageGreenEntry, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg c.ac_pos.le (inv_nonneg.mpr hp.le))]
      change (c.ac * (p.ac ^ 3)⁻¹) * ‖Q[U] V c‖ = _
      field_simp [he.ne']
    _ ≤ (e⁻¹ * (p.ac ^ 3)⁻¹) * (retainedAverageEntryConstant (N := N) S δ₀ C_Q * B * M) :=
      mul_le_mul_of_nonneg_left hOutput' hfactor
    _ = _ := by
      rw [Real.exp_neg]
      dsimp only [M, e, w]
      field_simp [p.ac_pos.ne']

set_option maxHeartbeats 1800000 in
/-- The scaled entry bound for an ambient-matrix Green response. -/
theorem retainedAverage_scaled_entry (U : Config N (SequenceAverages.N0 S))
    {δ₀ C_Q : ℝ} (hδ : 0 ≤ δ₀) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (F : Module.End ℂ Forms) (B : ℝ) (hF : RetainedAverageGreenBound S δ₀ F B)
    (c p : Layer) (Z : Mat) :
    ‖scaledLayerAverageGreenEntry S U F c p Z‖ ≤
      retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
        Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖ := by
  apply retainedAverage_scaled_entry_of_layer_response U hδ F B _ c p Z
  intro w hw ν M hM hν c
  let E := retainedAverageWeightLoss S δ₀
  let T := 16 * (N : ℝ) * C_Q * E * M
  have hT : 0 ≤ T := by dsimp only [T, E, retainedAverageWeightLoss]; positivity [hLocal.nonneg]
  have hInput := (retainedAverage_weighted_bounds U hδ hRM hLocal hw
    (by norm_num : |(-3 : ℝ)| ≤ 3)).2 ν M hM hν
  have hV := hF.2 w hw (Qstar[U] ν) T hT hInput
  have hOutput := (retainedAverage_weighted_bounds U hδ hRM hLocal hw
    (by norm_num : |(-1 : ℝ)| ≤ 3)).1 (F (Qstar[U] ν)) (B * T)
      (mul_nonneg hF.1 hT) hV c
  exact hOutput.trans_eq (by dsimp only [retainedAverageEntryConstant, T, E]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 650000 in
/-- The conjugated Hilbert-space operator bound follows from Schur's
test and the determining-center sum. -/
theorem retainedAverage_conjugated_norm_of_entries {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {δ₀ C_Q : ℝ} (hδ : 0 < δ₀)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ RM)
    (hCQ : 0 ≤ C_Q) (F : Module.End ℂ Forms) (B : ℝ) (hB : 0 ≤ B)
    (hScaled : ∀ (c p : Layer) (Z : Mat), ‖scaledLayerAverageGreenEntry S U F c p Z‖ ≤
      retainedAverageEntryConstant (N := N) S δ₀ C_Q * B *
        Real.exp (-(δ₀ / 8 * dB S (layerInitialCenter c) (layerInitialCenter p))) * ‖Z‖)
    (ΩD : Set (Tor (ellT S.L S.mT))) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ δ₀ / 16) (y : Bp S) :
    OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c : retainedLayerBonds S ΩD =>
      dB S (layerInitialCenter c.val) y) (retainedLayerGreenKernel hG (ΩD := ΩD) U F))
      (4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ C_Q *
        S.toContSeq.c1 (1 / 2) (δ₀ / 8) * B) := by
  classical
  let ι := retainedLayerBonds S ΩD
  let q (c : ι) := layerInitialCenter c.val
  let A := retainedAverageEntryConstant (N := N) S δ₀ C_Q * B
  let C := S.toContSeq.c1 (1 / 2) (δ₀ / 8)
  have hA : 0 ≤ A := by dsimp only [A, retainedAverageEntryConstant]; positivity [hB, hCQ]
  have hC : 1 ≤ C := S.toContSeq.one_le_c1 (by norm_num) (by positivity)
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hRML : S.L ≤ S.R * S.L ^ S.mM := by
    exact_mod_cast (show (S.L : ℝ) ≤ RM by linarith)
  have hFibre (c : ι) : (∑ p : ι, Real.exp (-(δ₀ / 16 * dB S (q c) (q p)))) ≤ 4 * C := by
    let f (z : Bp S) := Real.exp (-(δ₀ / 16 * dB S (q c) z))
    have hRate : δ₀ / 4 / 4 = δ₀ / 16 := by ring
    have hRate' : δ₀ / 4 / 2 = δ₀ / 8 := by ring
    have hCenters := retainedKernel_sum_centers_half (S := S) (δ := δ₀ / 4) (by positivity)
      (by rwa [hRate']) (q c)
    rw [hRate, hRate'] at hCenters
    calc
      _ ≤ 8 * ∑ z : Bp S, f z := retainedKernel_sum_layer_first_end hRML f (fun z => (Real.exp_pos _).le)
      _ ≤ 8 * (C / 2) := mul_le_mul_of_nonneg_left hCenters (by norm_num)
      _ = _ := by ring
  let k (c p : ι) := Real.sqrt N * A * Real.exp (-(δ₀ / 16 * dB S (q c) (q p)))
  let K := conjKer (V := lieCE hG) θ (fun c : ι => dB S (q c) y) (retainedLayerGreenKernel hG U F)
  have hEntry (c p : ι) : ‖K c p‖ ≤ k c p := by
    have h := retainedLayerGreenKernel_norm_le hG U F c p
      (B := A * Real.exp (-(δ₀ / 8 * dB S (q c) (q p)))) (by positivity)
      (hScaled c.val p.val)
    have hD := S.dF_triangle (q c).val (q p).val y.val
    have hdist : dB S (q c) y - dB S (q p) y ≤ dB S (q c) (q p) := by
      exact sub_le_iff_le_add.2 (by simpa [dB] using hD)
    have hθd := mul_le_mul_of_nonneg_left hdist hθ
    have hθd' := mul_le_mul_of_nonneg_right hθ' (dB_nonneg S (q c) (q p))
    let a := Real.exp (θ * (dB S (q c) y - dB S (q p) y))
    have hSmul : ‖K c p‖ ≤ ‖(a : ℂ)‖ * ‖retainedLayerGreenKernel hG U F c p‖ :=
      ContinuousLinearMap.opNorm_smul_le (a : ℂ) (retainedLayerGreenKernel hG U F c p)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hSmul
    refine hSmul.trans ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_)
    calc
      _ = Real.sqrt N * A * Real.exp
          (θ * (dB S (q c) y - dB S (q p) y) - δ₀ / 8 * dB S (q c) (q p)) := by
        rw [sub_eq_add_neg (θ * _) (δ₀ / 8 * _), Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [hθd, hθd']))
        (mul_nonneg (Real.sqrt_nonneg _) hA)
  let M := 4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ C_Q * C * B
  have hRow (c : ι) : ∑ p : ι, k c p ≤ M := by
    dsimp only [k]
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hFibre c)
      (mul_nonneg (Real.sqrt_nonneg _) hA)).trans_eq (by dsimp only [M, A]; ring)
  have hCol (p : ι) : ∑ c : ι, k c p ≤ M := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ => ?_)) (hRow p)
    dsimp only [k, dB]
    rw [S.dF_comm (q c).val (q p).val]
  have hSchur := opBound_of_entry K k hEntry hRow hCol
  rwa [max_self] at hSchur

/-- The Schur bound for an ambient-matrix Green response. -/
theorem retainedAverage_conjugated_norm {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {δ₀ C_Q : ℝ} (hδ : 0 < δ₀)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (δ₀ / 8) ≤ RM)
    (hLocal : RetainedAverageLocalBounds S U C_Q)
    (F : Module.End ℂ Forms) (B : ℝ) (hF : RetainedAverageGreenBound S δ₀ F B)
    (ΩD : Set (Tor (ellT S.L S.mT))) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ δ₀ / 16) (y : Bp S) :
    OpBound (V := lieCE hG) (conjKer (V := lieCE hG) θ (fun c : retainedLayerBonds S ΩD =>
      dB S (layerInitialCenter c.val) y) (retainedLayerGreenKernel hG (ΩD := ΩD) U F))
      (4 * Real.sqrt N * retainedAverageEntryConstant (N := N) S δ₀ C_Q *
        S.toContSeq.c1 (1 / 2) (δ₀ / 8) * B) :=
  retainedAverage_conjugated_norm_of_entries hG U hδ hRM hSum hLocal.nonneg F B hF.1
    (retainedAverage_scaled_entry U hδ.le hRM hLocal F B hF) ΩD θ hθ hθ' y

/-- The weighted estimates for the physical layer averages, with all
three clauses and the quantified arbitrary Green response. -/
theorem retained_average_weighted_of_local {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {δ₀ C_Q : ℝ} (hδ : 0 < δ₀)
    (hRM : 4 * (S.L : ℝ) ≤ RM) (hLocal : RetainedAverageLocalBounds S U C_Q) :
    RetainedAverageWeighted S hG U δ₀ C_Q where
  support_comparison _ hw _ hσ := retainedAverage_weight_comparison hδ.le hRM hw hσ
  weighted_bounds _ hw _ hσ := retainedAverage_weighted_bounds U hδ.le hRM hLocal hw hσ
  scaled_entry := retainedAverage_scaled_entry U hδ.le hRM hLocal
  conjugated_norm F B hF hSum :=
    retainedAverage_conjugated_norm hG U hδ hRM hSum hLocal F B hF

end

end CoreLean.WalkLocal