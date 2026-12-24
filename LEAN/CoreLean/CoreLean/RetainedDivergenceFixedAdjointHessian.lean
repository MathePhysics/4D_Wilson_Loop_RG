module

public import CoreLean.RetainedDivergenceFixedAdjointInput
public import CoreLean.RetainedDivergenceFixedHessian

@[expose] public section

/-! The uncorrected Hessian as input to the actual lift transpose. -/

namespace CoreLean.WalkLocal

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)
local notation "spc[" x "]" => vectorBlockSpacing S x

/-- The uncorrected Hessian contributes only linearly to the
order-minus-three transposed input. The curvature term is read on the
retained bonds with regional plaquette control. -/
theorem retainedDivergence_Hpi_transpose_hessian (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hAd : ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM' : 1 ≤ S.toDomSeq.RM)
    {ε B θ Csum : ℝ} (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2))
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hH : RetainedLinearisingHBound ΩD V (retainedLinearisingHpi hG ΩD V J) B θ) (A : Forms) :
    let CΔ := 252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε
    retainedLayerOrderThreeNorm ΩD (retainedLinearisingHpiTranspose hG ΩD V J (hessOp (aC S) hG V A)) ≤
      ((N : ℝ) * B * Csum * (64 + 4 * CΔ)) * landauFieldNorm V (fun _ => 1) A := by
  intro CΔ
  let n := landauFieldNorm V (fun _ => 1) A
  let K := D1 (aC S) V A
  let a := aC S
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let Ht := retainedLinearisingHpiTranspose hG ΩD V J
  let p := P (hessOp' a hG V A)
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun _ => zero_le_one) A
  have hKAnti (i j : Fin 4) (x : Fine) : K i j x = -K j i x := congrFun (D1_antisymm a V A j i) x
  have hGrad (i j : Fin 4) (x : Fine) : spc[x]^2 * ‖Dfw a V i (A j) x‖ ≤ n := by
    have h : landauSiteWeight (fun _ => 1) x * spc[x]^(-(-2 : ℝ)) * ‖Dfw a V i (A j) x‖ ≤ n :=
      (landauValue_sample_le (fun _ : Bp S => 1) (-2)
        (fun q : Fin 4 × Fin 4 => Dfw a V q.1 (A q.2)) (i,j) x).trans (le_max_right _ _)
    simpa only [n,landauSiteWeight,one_mul,neg_neg,show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using h
  have hK (i j : Fin 4) (x : Fine) : spc[x]^2 * ‖K i j x‖ ≤ 2 * n := by
    change spc[x]^2 * ‖Dfw a V i (A j) x - Dfw a V j (A i) x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add,two_mul]
    exact add_le_add (hGrad i j x) (hGrad j i x)
  have hp₀ : landauValueNorm (fun _ => 1) (-3) p ≤ CΔ * n :=
    retainedDivergence_regional_hessian_value hG (S.ef ⁻¹' ΩD) V hRM' hε hεh hP hAd A
  have hp (i : Fin 4) (x : Fine) : spc[x]^3 * ‖p i x‖ ≤ CΔ * n := by
    have h := (landauValue_sample_le (fun _ : Bp S => 1) (-3) p i x).trans hp₀
    simpa only [landauSiteWeight,one_mul,neg_neg,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] using h
  have h := retained_divergence_Hpi_transpose hG ΩD V J hV hTrans hRM hB hθ hCsum hSum hH K 0 p
    hKAnti (by positivity) le_rfl (mul_nonneg hCΔ hn) hK (by intro x; simp) hp
  have hSrc : Ht (landauDivergenceCurrent V K 0 p) = Ht (hessOp a hG V A) := by
    have hZero : D0 a V (0 : Form0 N (SequenceAverages.N0 S)) = 0 := map_zero (D0L a V)
    change Ht (Ds2 a V K + D0 a V 0 + p) = Ht (Ds2 a V K + hessOp' a hG V A)
    rw [hZero,add_zero,map_add,map_add]
    change Ht (Ds2 a V K) + Ht (P (hessOp' a hG V A)) = _
    rw [retainedDivergence_Hpi_transpose_support]
  let M := ((N : ℝ) * B * Csum * (64 + 4 * CΔ)) * n
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hEq : (N : ℝ) * (B * Csum * (32 * (2 * n) +
      (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * 0 + 4 * (CΔ * n))) = M := by
    dsimp only [M]
    ring
  change RetainedPairLayerBound ΩD (fun _ => 1) (-3) (Ht (landauDivergenceCurrent V K 0 p)) _ at h
  rw [hSrc,hEq] at h
  exact (retainedLayerOrderThreeNorm_le ΩD _ hM).2 h

end

end CoreLean.WalkLocal
