module

public import CoreLean.RetainedTripleGradientSources

@[expose] public section

/-! The weighted response of the triple to the actual quadratic correction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete BlockFormDirichlet SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- Fine compression in a weighted value norm. -/
theorem retainedTripleCompression_value_bound (hG : G.LieInput) (D : Set Fine) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (σ : ℝ) (A : Forms) :
    landauValueNorm w σ (piF1 hG D A) ≤ Real.sqrt N * landauValueNorm w σ A := by
  apply landauValueNorm_le
  intro i x
  let W := landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ)
  have hW : 0 ≤ W := mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  change W * ‖piF1 hG D A i x‖ ≤ _
  have hP : ‖piF1 hG D A i x‖ ≤ Real.sqrt N * ‖A i x‖ := by
    change ‖(bondsOf D i).indicator (fun y => piProj hG (A i y)) x‖ ≤ _
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx]
      exact opNorm_proj_le hG _
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  calc
    _ ≤ W * (Real.sqrt N * ‖A i x‖) := mul_le_mul_of_nonneg_left hP hW
    _ = Real.sqrt N * (W * ‖A i x‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (landauValue_sample_le w σ A i x) (Real.sqrt_nonneg _)

/-- Condition (T3) applied to a physical value source. -/
theorem retainedTripleGreen_value_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ : ℝ} (hB : 0 ≤ B)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (F : Forms) :
    retainedTripleResponseNorm V w β (op.green (retainedTripleCompress hG ΩD F)).val ≤
      B * Real.sqrt N * landauValueNorm w (-3) F := by
  let p := piF1 hG Set.univ F
  have hp : RetainedTripleLieSource G ((0 : Tensors), (0 : Scalars), p) := by
    refine ⟨fun _ _ _ => (G.lieCSubmodule hG).zero_mem, ?_, fun _ => (G.lieCSubmodule hG).zero_mem,
      QLieC.piF1_mem hG Set.univ F⟩
    intro i j x
    simp only [Pi.zero_apply, neg_zero]
  have hSource : retainedTripleSource V ((0 : Tensors), (0 : Scalars), p) = p := by
    funext i x
    simp [retainedTripleSource, landauDivergenceCurrent, Ds2, D0, Dbw, Dfw, Ad]
  have hNorm : retainedDivergenceOperatorSourceNorm V w β 0 0 p = landauValueNorm w (-3) p := by
    unfold retainedDivergenceOperatorSourceNorm
    have hK : (fun i : Fin 4 × Fin 4 => (0 : Tensors) i.1 i.2) = 0 := rfl
    have hψ : (fun _ : Unit => (0 : Scalars)) = 0 := rfl
    rw [hK, hψ, retained_divergence_local_norm_zero V w hw.1 β (-2),
      retained_divergence_local_norm_zero V w hw.1 β (-2), zero_add, zero_add]
  have he := h.response w hw (0,0,p) hp
  rw [hSource, hNorm, show retainedTripleCompress hG ΩD p = retainedTripleCompress hG ΩD F from
    retainedTripleCompress_lie_projection hG ΩD F] at he
  exact (he.trans (mul_le_mul_of_nonneg_left
    (retainedTripleCompression_value_bound hG Set.univ w (fun y => (hw.1 y).le) (-3) F) hB)).trans_eq
    (by rw [mul_assoc])

/-- The quadratic response in the forced fixed-point equation, with the
weight on its form argument and the transposed current measured unweighted. -/
theorem retainedTriple_quadratic_response_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (op : RetainedTripleOperators hG ΩD) {β B θ δ ε C₂ C₃ C_Q C_K : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hCQ : 0 ≤ C_Q) (hRM : 4 * (S.L : ℝ) ≤ RM)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hChart : ConstraintRemainderRowBounds V ε C₂ C₃ C_Q C_K)
    (hSym : ∀ A B, retainedConstraintQuadratic ΩD V A B = retainedConstraintQuadratic ΩD V B A)
    {M : ℝ} (hM : 0 ≤ M) (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3)
      (retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op) J) M)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (hwδ : RetainedAverageWeight S δ w) (A : Forms) :
    retainedTripleResponseNorm V w β
      (op.green (retainedTripleCompress hG ΩD (retainedTripleQuadraticOperator hG ΩD V J op A))).val ≤
      (B * Real.sqrt N) * (16 * (N : ℝ) *
        (2 * C_Q * (retainedAverageWeightLoss S δ)^2 * landauValueNorm w (-1) A) * M) := by
  have hQ := retained_triple_quadratic_transpose_on_form ΩD hδ hCQ hRM hChart w hwδ A _ hM hμ
  rw [← retainedTripleQuadraticOperator_apply hG ΩD V J op hSym A] at hQ
  exact (retainedTripleGreen_value_bound hG ΩD V op hB h w hw _).trans
    (mul_le_mul_of_nonneg_left hQ (mul_nonneg hB (Real.sqrt_nonneg _)))

end

end CoreLean.WalkLocal
