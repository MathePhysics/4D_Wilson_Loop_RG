import CoreLean.RetainedPairOperatorsStatement
import CoreLean.PairDirichletLayerSolve

/-! Physical entries and weighted bounds for the four layer inverses. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
/-- The paper's stronger pair separation supplies every slower-row summation
threshold used at a larger exponent. -/
theorem retained_pair_r1_le_of_le {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    S.toContSeq.r1 (1 / 2) t ≤ S.toContSeq.r1 (1 / 2) r := by
  have hLog := Real.log_nonneg (show (1 : ℝ) ≤ S.L by
    exact_mod_cast (show 1 ≤ S.L from by have := S.Lpos; omega))
  unfold Summation.ContSeq.r1
  apply max_le_max le_rfl
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hrt (by norm_num))

omit [NeZero N] in
/-- Sum the inverse columns in the remaining half of the layer decay. -/
theorem retained_pair_layer_sum {ΩD : Set Torus} {θ : ℝ} (hθ : 0 < θ)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hSep : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM)
    (c : Layer[ΩD]) :
    (∑ p : Layer[ΩD], Real.exp (-(θ / 2) * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) ≤
      4 * S.toContSeq.c1 (1 / 2) θ := by
  let k (p : Bp S) := Real.exp (-(θ / 2) * dB S (layerInitialCenter c.val) p)
  have hθ₁ : (2 * θ) / 2 = θ := by ring
  have hRows := retainedKernel_sum_centers_half (S := S) (δ := 2 * θ) (by positivity)
    (by rw [hθ₁]; exact (retained_pair_r1_le_of_le (by positivity) (by linarith)).trans hSep)
    (layerInitialCenter c.val)
  rw [hθ₁, show (2 * θ) / 4 = θ / 2 by ring] at hRows
  calc
    _ ≤ 8 * ∑ p : Bp S, k p := retainedKernel_sum_layer_first_end hRM k (fun _ => (Real.exp_pos _).le)
    _ ≤ 8 * (S.toContSeq.c1 (1 / 2) θ / 2) :=
      mul_le_mul_of_nonneg_left (by simpa only [k, neg_mul] using hRows) (by norm_num)
    _ = _ := by ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1300000 in
private theorem retainedPairScale_single (hG : G.LieInput) {ΩD : Set Torus}
    (p : Layer[ΩD]) (Z : Mat) :
    let μ := retainedLayerScale hG (Pi.single p Z)
    μ = single p (μ.ofLp p) := by
  intro μ
  apply PiLp.ext
  intro q
  by_cases hqp : q = p
  · subst q
    simp [single]
  · have hz : (Pi.single p Z : Layer[ΩD] → Mat) q = 0 := Pi.single_eq_of_ne hqp _
    have hμ : μ.ofLp q = 0 := by
      dsimp only [μ, retainedLayerScale, WithLp.ofLp_toLp]
      rw [hz, smul_zero, map_zero]
    simp [hμ, single, hqp]

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2400000 in
/-- Convert the scaled inverse estimate to the physical two spacings and
sum the entries for the weighted order minus one to minus three bound. -/
theorem retained_pair_block_inverse_of_scaled (hG : G.LieInput) {ΩD : Set Torus} (V : Cfg)
    (F : Module.End ℂ Forms) {θ C B : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C)
    (hRM : S.L ≤ S.R * S.L ^ S.mM) (hSep : S.toContSeq.r1 (1 / 2) (θ / 2) ≤ RM)
    (hB : (4 * S.toContSeq.c1 (1 / 2) θ) * (C * Real.sqrt N) ≤ B)
    (hUnit : IsUnit (kerLin (ι := Layer[ΩD]) (V := lieCE hG) (retainedLayerGreenKernel hG V F)))
    (hEntry : ∀ (c p : Layer[ΩD]) (Z : lieCE hG),
      ‖(Ring.inverse (kerLin (retainedLayerGreenKernel hG V F)) (single p Z)).ofLp c‖ ≤
        C * Real.exp (-(θ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val))) * ‖Z‖) :
    RetainedPairBlockInverse hG ΩD V F θ B := by
  let K := kerLin (ι := Layer[ΩD]) (V := lieCE hG) (retainedLayerGreenKernel hG V F)
  have hc₁ := S.toContSeq.one_le_c1 (show 0 < (1 / 2 : ℝ) by norm_num) hθ
  have hB₀ : C * Real.sqrt N ≤ B := (le_mul_of_one_le_left (by positivity)
    (show 1 ≤ 4 * S.toContSeq.c1 (1 / 2) θ by linarith)).trans hB
  refine ⟨hUnit, ?_, ?_⟩
  · intro c p Z _
    let ν : Layer[ΩD] → Mat := Pi.single p Z
    let μ := retainedLayerScale hG ν
    let x := Ring.inverse K μ
    let e := Real.exp (-(θ * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)))
    have hμ : μ = single p (μ.ofLp p) := retainedPairScale_single hG p Z
    have hμp : ‖μ.ofLp p‖ ≤ Real.sqrt N * (p.val.ac * ‖Z‖) := by
      simpa only [ν, Pi.single_eq_same] using retainedLayerScale_norm_le hG ν p
    have hx : ‖x.ofLp c‖ ≤ C * e * (Real.sqrt N * (p.val.ac * ‖Z‖)) := by
      have h := hEntry c p (μ.ofLp p)
      rw [← hμ] at h
      exact h.trans (mul_le_mul_of_nonneg_left hμp (by positivity))
    have hy := (retainedLayerUnscale_norm_le hG x c).trans hx
    change c.val.ac ^ 3 * ‖retainedLayerGreenSolve hG V F ν c‖ ≤ _ at hy
    calc
      _ ≤ (C * e * (Real.sqrt N * (p.val.ac * ‖Z‖))) / c.val.ac ^ 3 :=
        (le_div_iff₀ (pow_pos c.val.ac_pos _)).mpr (by simpa only [mul_comm] using hy)
      _ = (C * Real.sqrt N) * c.val.ac⁻¹ ^ 3 * p.val.ac * e * ‖Z‖ := by
        rw [div_eq_mul_inv, inv_pow]
        ring
      _ ≤ _ := by
        have ha := c.val.ac_pos
        have hb := p.val.ac_pos
        gcongr
  · intro w r hr hrθ hw ν M hM hν c
    have hWeight (c p : Layer[ΩD]) :
        w (layerInitialCenter c.val) ≤
          Real.exp (θ / 2 * dB S (layerInitialCenter c.val) (layerInitialCenter p.val)) *
            w (layerInitialCenter p.val) :=
      (hw.2 _ _).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrθ (dB_nonneg S _ _))) (hw.1 _).le)
    have hν' (p : Layer[ΩD]) : w (layerInitialCenter p.val) * p.val.ac * ‖ν p‖ ≤ M := by
      simpa only [retainedAverageLayerWeight, neg_neg, Real.rpow_one] using hν p
    have h := (retainedLayerGreenInverse_weighted hG V F hC (fun p => w (layerInitialCenter p.val))
      (fun _ => hw.1 _) hWeight (retained_pair_layer_sum hθ hRM hSep) ν hν' hUnit
      (by simpa only [neg_mul] using hEntry)).2 c
    change retainedAverageLayerWeight S w (-3) c.val * ‖retainedLayerGreenSolve hG V F ν c‖ ≤ B * M
    simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_ofNat]
    exact h.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hB hM))

end

end CoreLean.WalkLocal
