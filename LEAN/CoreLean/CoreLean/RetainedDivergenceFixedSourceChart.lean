module

public import CoreLean.RetainedDivergenceFixedActual

@[expose] public section

/-! The analytic value source completing a retained divergence source. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The ambient value source is obtained by subtracting the analytic
divergence and gauge-gradient pieces from the projected gradient. -/
def retainedDivergenceCompleteValue (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (Nf : Forms) (K : Tensors) (ψ : Scalars) : Forms :=
  piF1 hG (S.ef ⁻¹' ΩD) (Nf - landauDivergenceCurrent V K ψ 0)

private theorem retainedDivergence_current_split_value (V : Cfg) (K : Tensors) (ψ : Scalars) (p : Forms) :
    landauDivergenceCurrent V K ψ p = landauDivergenceCurrent V K ψ 0 + p := by
  simp only [landauDivergenceCurrent,add_zero]

theorem retainedDivergenceCompleteValue_equation (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (Nf : Forms) (K : Tensors) (ψ : Scalars) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    P (landauDivergenceCurrent V K ψ (retainedDivergenceCompleteValue hG ΩD V Nf K ψ)) = P Nf := by
  intro P
  rw [retainedDivergence_current_split_value,map_add]
  change P (landauDivergenceCurrent V K ψ 0) + P (P (Nf - landauDivergenceCurrent V K ψ 0)) = P Nf
  rw [piF1_idem,map_sub]
  change P (landauDivergenceCurrent V K ψ 0) +
    (P Nf - P (landauDivergenceCurrent V K ψ 0)) = P Nf
  abel

theorem retainedDivergenceCompleteValue_agrees (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (Nf : Forms) (K : Tensors) (ψ : Scalars) (p : Forms)
    (h : piF1 hG (S.ef ⁻¹' ΩD) (landauDivergenceCurrent V K ψ p) = piF1 hG (S.ef ⁻¹' ΩD) Nf) :
    retainedDivergenceCompleteValue hG ΩD V Nf K ψ = piF1 hG (S.ef ⁻¹' ΩD) p := by
  unfold retainedDivergenceCompleteValue
  rw [map_sub,← h,retainedDivergence_current_split_value,map_add,add_sub_cancel_left]

theorem retainedDivergenceCompleteValue_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (q₀ : E)
    (X Nf : E → Forms) (K : E → Tensors) (ψ : E → Scalars)
    (hX : AnalyticAt ℂ X q₀) (hN : AnalyticAt ℂ Nf q₀) (hK : AnalyticAt ℂ K q₀) (hψ : AnalyticAt ℂ ψ q₀) :
    AnalyticAt ℂ (fun q => retainedDivergenceCompleteValue hG ΩD
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (X q))) (Nf q) (K q) (ψ q)) q₀ := by
  let W := S.ef ⁻¹' ΩD
  let V (q : E) := AverageHolo.moveC U (truncD S W (X q))
  let T (q : E) : Forms × Tensors × Scalars × Forms := (X q,K q,ψ q,0)
  have hT : AnalyticAt ℂ T q₀ := hX.prod (hK.prod (hψ.prod analyticAt_const))
  have hC : AnalyticAt ℂ (fun q => landauDivergenceCurrent (V q) (K q) (ψ q) 0) q₀ :=
    (retained_divergence_operator_current_analytic U W (X q₀) (K q₀) (ψ q₀) 0).comp (f := T) hT
  let P : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (piF1 hG W : Forms →ₗ[ℂ] Forms)
  exact (P.analyticAt _).comp (f := fun q => Nf q - landauDivergenceCurrent (V q) (K q) (ψ q) 0) (hN.sub hC)

theorem retainedDivergence_compress_value_bound (hG : G.LieInput) (W : Set Fine) (p : Forms) :
    landauValueNorm (fun _ => 1) (-3) (piF1 hG W p) ≤
      Real.sqrt N * landauValueNorm (fun _ => 1) (-3) p := by
  apply landauValueNorm_le
  intro i x
  let c := landauSiteWeight (fun _ : Bp S => 1) x * vectorBlockSpacing S x ^ (-(-3 : ℝ))
  have h0 : 0 ≤ c := mul_nonneg (by simp [landauSiteWeight]) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  have hP : ‖piF1 hG W p i x‖ ≤ Real.sqrt N * ‖p i x‖ := by
    change ‖(bondsOf W i).indicator (fun x => piProj hG (p i x)) x‖ ≤ _
    by_cases hx : x ∈ bondsOf W i
    · rw [Set.indicator_of_mem hx]
      exact opNorm_proj_le hG _
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  change c * ‖piF1 hG W p i x‖ ≤ _
  exact (mul_le_mul_of_nonneg_left hP h0).trans
    ((le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (landauValue_sample_le (fun _ => 1) (-3) p i x) (Real.sqrt_nonneg _)))

theorem retainedDivergence_compress_source_bound (hG : G.LieInput) (W : Set Fine) (V : Cfg)
    (K : Tensors) (ψ : Scalars) (p : Forms) (β : ℝ) :
    retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K ψ (piF1 hG W p) ≤
      Real.sqrt N * retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K ψ p := by
  let a := landauLocalHolderNorm V (fun _ => 1) β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2)
  let b := landauLocalHolderNorm V (fun _ => 1) β (-2) (fun _ : Unit => ψ)
  have hs : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
  let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hab : 0 ≤ a + b :=
    add_nonneg (solution_holder_local_norm_nonneg V _ (fun _ => zero_lt_one) β (-2) _ y)
      (solution_holder_local_norm_nonneg V _ (fun _ => zero_lt_one) β (-2) _ y)
  change a + b + landauValueNorm (fun _ => 1) (-3) (piF1 hG W p) ≤
    Real.sqrt N * (a + b + landauValueNorm (fun _ => 1) (-3) p)
  calc
    _ ≤ Real.sqrt N * (a + b) + Real.sqrt N * landauValueNorm (fun _ => 1) (-3) p :=
      add_le_add ((le_of_eq (one_mul _).symm).trans (mul_le_mul_of_nonneg_right hs hab))
        (retainedDivergence_compress_value_bound hG W p)
    _ = _ := (mul_add ..).symm

end

end CoreLean.WalkLocal
