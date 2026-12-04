import CoreLean.RetainedPairOperatorsStatement
import CoreLean.RetainedLandauDivergenceInverse

/-! Minimisers and their transposed currents in the same weighted norms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U

omit [NeZero N] in
/-- A weight of a smaller nonnegative rate is admissible at the larger rate. -/
theorem retained_pair_weight_mono {w : Bp S → ℝ} {r t : ℝ} (h : r ≤ t)
    (hw : landauWeightOfRate r w) : landauWeightOfRate t w :=
  ⟨hw.1, fun y z => (hw.2 y z).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (dB_nonneg S y z))) (hw.1 z).le)⟩

omit [NeZero N] in
private theorem retainedPairExtend_bound {ΩD : Set Torus} {w : Bp S → ℝ} {σ M : ℝ}
    (ν : Layer[ΩD] → Mat) (hM : 0 ≤ M) (hν : RetainedPairLayerBound ΩD w σ ν M) :
    ∀ p, retainedAverageLayerWeight S w σ p * ‖extendLayerData S ν p‖ ≤ M := by
  intro p
  by_cases hp : p ∈ retainedLayerBonds S ΩD
  · simpa only [extendLayerData, dif_pos hp] using hν ⟨p, hp⟩
  · rw [extendLayerData_zero S ν hp, norm_zero, mul_zero]
    exact hM

/-- The adjoint average applied to the retained layer response, before
the final fine Green operator in the minimiser. -/
theorem retained_pair_adjoint_average_inverse_bound (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (F : Module.End ℂ Forms) {δ₀ CQ θ BInv : ℝ}
    (hθ : θ / 2 ≤ δ₀ / 8) (hInv₀ : 0 ≤ BInv)
    (hA : RetainedAverageWeighted S hG V δ₀ CQ)
    (hInv : RetainedPairBlockInverse hG ΩD V F θ BInv)
    (w : Bp S → ℝ) (r : ℝ) (hr : 0 ≤ r) (hrθ : r ≤ θ / 2)
    (hw : landauWeightOfRate r w) (ν : Layer[ΩD] → Mat) (M : ℝ)
    (hM : 0 ≤ M) (hν : RetainedPairLayerBound ΩD w (-1) ν M) :
    landauValueNorm w (-3) (Qs[V] (retainedLayerInverseL hG ΩD V F (extendLayerData S ν))) ≤
      16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ₀ * BInv * M := by
  let η := retainedLayerGreenSolve hG V F ν
  have hw' := retained_pair_weight_mono (hrθ.trans hθ) hw
  have hη := hInv.weighted w r hr hrθ hw ν M hM hν
  have hExt (p : LBond S) :
      retainedLayerInverseL hG ΩD V F (extendLayerData S ν) p = extendLayerData S η p := by
    rw [retainedLayerInverseL_apply]
    have he : (fun c : Layer[ΩD] => extendLayerData S ν c.val) = ν := by
      funext c
      simp only [extendLayerData, dif_pos c.property]
    rw [he]
  have hnorm : landauValueNorm w (-3) (Qs[V] (extendLayerData S η)) ≤
      16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ₀ * (BInv * M) := by
    apply landauValueNorm_le
    exact (hA.weighted_bounds w hw' (-3) (by norm_num)).2 _ _ (mul_nonneg hInv₀ hM)
      (retainedPairExtend_bound η (mul_nonneg hInv₀ hM) hη)
  rw [funext hExt]
  exact hnorm.trans_eq (by ring)

/-- A retained block inverse, the adjoint average, and the physical Green
bound give the minimiser estimate of part (iii). -/
theorem retained_pair_minimiser_of_inverse (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (F : Module.End ℂ Forms) {δ₀ CQ θ BInv B : ℝ}
    (hθ : θ / 2 ≤ δ₀ / 8) (hInv₀ : 0 ≤ BInv) (hCQ : 0 ≤ CQ) (hB : 0 ≤ B)
    (hA : RetainedAverageWeighted S hG V δ₀ CQ)
    (hInv : RetainedPairBlockInverse hG ΩD V F θ BInv)
    (hF : ∀ w : Bp S → ℝ, landauWeightOfRate (δ₀ / 8) w → ∀ f : Forms,
      landauFieldNorm V w (F f) ≤ B * landauValueNorm w (-3) f) :
    RetainedPairMinimiserBound ΩD V (F ∘ₗ Qs[V] ∘ₗ retainedLayerInverseL hG ΩD V F) θ
      (16 * (N : ℝ) * CQ * retainedAverageWeightLoss S δ₀ * BInv * B) := by
  intro w r hr hrθ hw ν M hM hν
  have hw' := retained_pair_weight_mono (hrθ.trans hθ) hw
  have h := retained_pair_adjoint_average_inverse_bound hG V F hθ hInv₀ hA hInv
    w r hr hrθ hw ν M hM hν
  change landauFieldNorm V w
    (F (Qs[V] (retainedLayerInverseL hG ΩD V F (extendLayerData S ν)))) ≤ _
  exact (hF w hw' _).trans ((mul_le_mul_of_nonneg_left h hB).trans_eq (by ring))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Apply the same block inverse to the average of the Green response to
the current. This is the transposed minimiser on every retained bond. -/
theorem retained_pair_transpose_current_bound (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (F : Module.End ℂ Forms) (J : Forms) {δ₀ CQ θ BInv B γ : ℝ}
    (hδ₀ : 0 ≤ δ₀) (hθ : 0 ≤ θ) (hInv₀ : 0 ≤ BInv) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hA : RetainedAverageWeighted S hG V δ₀ CQ)
    (hInv : RetainedPairBlockInverse hG ΩD V F θ BInv)
    (hF : landauFieldNorm V (fun _ => 1) (F J) ≤ B * γ) :
    let μ := retainedLayerInverseL hG ΩD V F (Q[V] (F J))
    let C := 2 * retainedAverageWeightLoss S δ₀ * B * BInv
    (∀ c : Layer[ΩD], c.val.ac^3 * ‖μ c.val‖ ≤ C * γ) ∧
    (∀ c : LBond S, c ∉ retainedLayerBonds S ΩD → μ c = 0) ∧
    retainedPairLayerCurrentNorm ΩD μ ≤ C * γ := by
  intro μ C
  let w : Bp S → ℝ := fun _ => 1
  have hOne : landauWeightOfRate (S := S) 0 w := by
    refine ⟨fun _ => zero_lt_one, fun y z => ?_⟩
    simp [w]
  have hw := retained_pair_weight_mono (show 0 ≤ δ₀ / 8 by positivity) hOne
  have hSource : ∀ i x, retainedAverageFineWeight S w (-1) x * ‖F J i x‖ ≤ B * γ :=
    fun i x => (landauValue_sample_le w (-1) (F J) i x).trans
      ((le_max_left _ _).trans hF)
  let ν (p : Layer[ΩD]) := Q[V] (F J) p.val
  let E := retainedAverageWeightLoss S δ₀
  let M := 2 * E * (B * γ)
  have hM : 0 ≤ M := by dsimp only [M, E, retainedAverageWeightLoss]; positivity
  have hν : RetainedPairLayerBound ΩD w (-1) ν M := fun p =>
    (hA.weighted_bounds w hw (-1) (by norm_num)).1 _ _ (mul_nonneg hB hγ) hSource p.val
  have hη := hInv.weighted w 0 le_rfl (by positivity) hOne ν M hM hν
  have hExt (p : LBond S) : μ p = extendLayerData S (retainedLayerGreenSolve hG V F ν) p :=
    retainedLayerInverseL_apply hG ΩD V F _ p
  have hBound (p : Layer[ΩD]) : p.val.ac^3 * ‖μ p.val‖ ≤ C * γ := by
    rw [hExt p.val, extendLayerData, dif_pos p.property]
    exact (by simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_ofNat, w, one_mul] using hη p :
      p.val.ac^3 * ‖retainedLayerGreenSolve hG V F ν p‖ ≤ BInv * M).trans_eq (by dsimp only [C, M, E]; ring)
  refine ⟨hBound, fun p hp => (hExt p).trans (extendLayerData_zero S _ hp), ?_⟩
  unfold retainedPairLayerCurrentNorm
  by_cases hempty : (Set.range fun p : Layer[ΩD] => p.val.ac^3 * ‖μ p.val‖).Nonempty
  · exact csSup_le hempty (by rintro _ ⟨p, rfl⟩; exact hBound p)
  · rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty]
    dsimp only [C, retainedAverageWeightLoss]
    positivity

end

end CoreLean.WalkLocal
