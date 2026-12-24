module

public import CoreLean.RetainedDivergenceFixedCubicTranspose

@[expose] public section

/-! Input compression and the undifferentiated-source norm of the actual transpose. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet CompressedInverse
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)
local notation "p[" A "]" => landauValueNorm (fun _ => 1) (-3) A

/-- The physical lift takes values in the retained fine space. -/
theorem retainedDivergence_Hpi_supported (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (ν : Rows[ΩD]) :
    piF1 hG (S.ef ⁻¹' ΩD) (retainedLinearisingHpi hG ΩD V J ν) =
      retainedLinearisingHpi hG ΩD V J ν := by
  unfold retainedLinearisingHpi dirichletHpi
  simp only [LinearMap.comp_apply,dirichletGpi]
  exact P_cinv (piF1_idem hG _) _

/-- The trace transpose of the retained lift reads only the supported
fine component, including for an ambient source. -/
theorem retainedDivergence_Hpi_transpose_support (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J W : Forms) :
    retainedLinearisingHpiTranspose hG ΩD V J (piF1 hG (S.ef ⁻¹' ΩD) W) =
      retainedLinearisingHpiTranspose hG ΩD V J W := by
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let H := dirichletHpi hG ΩD V J
  let Q := pairLB S N
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Ht := transpose Q B (pairLB_nondegenerate S N) H
  have hP (ν : LBond S → Mat) : P (H ν) = H ν := by
    unfold H dirichletHpi
    simp only [LinearMap.comp_apply,dirichletGpi]
    exact P_cinv (piF1_idem hG _) _
  have hEq : Ht (P W) = Ht W := by
    apply sub_eq_zero.1
    apply (pairLB_nondegenerate S N).1
    intro ν
    change Q (Ht (P W) - Ht W) ν = 0
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    have h₁ : Q (Ht (P W)) ν = B (P W) (H ν) := transpose_spec Q B _ H _ _
    have h₂ : Q (Ht W) ν = B W (H ν) := transpose_spec Q B _ H _ _
    rw [h₁,h₂]
    change pairForm1 (aC S) (P W) (H ν) = pairForm1 (aC S) W (H ν)
    rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' ΩD),hP]
  exact congrArg (retainedLayerRestrictL ΩD) hEq

/-- The unit-weight transpose estimate specialized to an ordinary
value source of order minus three. -/
theorem retainedDivergence_Hpi_transpose_value (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    {B θ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ)
    (W : Forms) :
    retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J W) ≤
      (4 * (N : ℝ) * B * Csum) * p[W] := by
  let M := p[W]
  have hM : 0 ≤ M := solution_holder_norm_nonneg _ (fun _ => zero_le_one) _ _
  have hp (i : Fin 4) (x : Fine) : vectorBlockSpacing S x^3 * ‖W i x‖ ≤ M := by
    simpa only [M,landauSiteWeight,one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
      using landauValue_sample_le (fun _ => 1) (-3) W i x
  have h := retained_divergence_Hpi_transpose hG ΩD V J hV hTrans hRM hB hθ hCsum hSum hH
    0 0 W (by intro i j x; exact neg_zero.symm) (le_refl 0) (le_refl 0) hM
    (by intro i j x; simp) (by intro x; simp) hp
  have hSource : landauDivergenceCurrent V 0 0 W = W := by
    funext i x
    simp [landauDivergenceCurrent,Ds2,Dbw,D0,Dfw,Ad]
  rw [hSource] at h
  have hCoeff : (N : ℝ) * (B * Csum * (32 * 0 + (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * 0 + 4 * M)) =
      (4 * (N : ℝ) * B * Csum) * M := by ring
  rw [hCoeff] at h
  exact (retainedLayerOrderThreeNorm_le ΩD _ (by positivity)).2 h

end

end CoreLean.WalkLocal
