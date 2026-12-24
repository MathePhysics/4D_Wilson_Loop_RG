module

public import CoreLean.RetainedTripleQuadraticResponse
public import CoreLean.RetainedTripleCurvature
public import CoreLean.RetainedLandauDivergenceMtilde

@[expose] public section

/-! The layer transposes of the physical value, current and Hessian inputs. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  BlockFormDirichlet LatticePaths SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Ht[" hG "," ΩD "," op "]" => retainedDivergenceLiftTranspose ΩD (retainedTripleLift hG ΩD op)
local notation "spc[" x "]" => vectorBlockSpacing S x
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- A transpose of the supported lift only sees the bonds of the domain. -/
theorem retainedTripleLiftTranspose_support (hG : G.LieInput) (ΩD : Set Torus)
    (op : RetainedTripleOperators hG ΩD) (W : Forms) :
    Ht[hG,ΩD,op] (piF1 hG (S.ef ⁻¹' ΩD) W) = Ht[hG,ΩD,op] W := by
  let H := retainedTripleLift hG ΩD op
  let Ht := Ht[hG,ΩD,op]
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let Q := wpair (N := N) (fun c : retainedLayerBonds S ΩD => c.val.ac^4)
  have hQ : Q.Nondegenerate := by
    simpa only [Q, Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun c : retainedLayerBonds S ΩD => c.val.ac^4) fun c => pow_pos c.val.ac_pos 4)
  apply sub_eq_zero.1
  apply hQ.1
  intro ν
  change Q (Ht (P W) - Ht W) ν = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hP : P (H ν) = H ν := congrArg Subtype.val
    (retainedTripleCompress_self hG ΩD (op.H (piFun hG (retainedLayerBonds S ΩD) ν)))
  calc
    _ = Q ν (Ht (P W)) := wpair_symm _ _ _
    _ = pairForm1 (aC S) (H ν) (P W) := (retainedDivergence_liftTranspose_pair ΩD H (P W) ν).trans
      (pairForm1_apply _ _ _).symm
    _ = pairForm1 (aC S) (P (H ν)) W := (CriticalSequence.piF1_symm hG _ _ _ _).symm
    _ = pairForm1 (aC S) (H ν) W := by rw [hP]
    _ = _ := (pairForm1_apply _ _ _).trans
      ((retainedDivergence_liftTranspose_pair ΩD H W ν).symm.trans (wpair_symm _ _ _))

/-- A physical weighted value source on the layer transpose of the lift. -/
theorem retainedTripleLiftTranspose_value_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ σ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hCsum : 0 ≤ Csum) (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ - σ) * dB S y c))) ≤ Csum)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) (W : Forms) :
    retainedTripleLayerOrderThreeNorm ΩD w (Ht[hG,ΩD,op] W) ≤
      (4 * (N : ℝ) * B * Real.sqrt N * Csum) * landauValueNorm w (-3) W := by
  let M := landauValueNorm w (-3) W
  have hM : 0 ≤ M := solution_holder_norm_nonneg _ (fun y => (hw.1 y).le) _ _
  have hp (i : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^3 * ‖W i x‖ ≤ M := by
    simpa only [M, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      landauValue_sample_le w (-3) W i x
  have hWt := retainedTripleLift_transpose_bound hG ΩD V op hB hθ h hV hTrans hRM hCsum hSum w hw
    (0 : Tensors) (0 : Scalars) W (by simp) le_rfl le_rfl hM (by simp) (by simp) hp
  have he : landauDivergenceCurrent V (0 : Tensors) (0 : Scalars) W = W := by
    funext i x
    simp [landauDivergenceCurrent, Ds2, D0, Dbw, Dfw, Ad]
  have hConst : (N : ℝ) * (B * Real.sqrt N * Csum *
      (32 * 0 + (8 * (S.L : ℝ)^2 * Real.exp (6 * θ)) * 0 + 4 * M)) =
        (4 * (N : ℝ) * B * Real.sqrt N * Csum) * M := by ring
  rw [he, hConst] at hWt
  exact (retainedTripleLayerOrderThreeNorm_le ΩD w (fun y => (hw.1 y).le) _ (by positivity)).2 hWt

/-- The actual current transposed by the lift of the triple. -/
theorem retainedTriple_current_transpose_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ Csum γ : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hγ : 0 ≤ γ) (hCsum : 0 ≤ Csum)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hV : ∀ i x, V i x ∈ G.complexified)
    (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (K : Tensors) (ψ : Scalars) (p : Forms) :
    let J := landauDivergenceCurrent V K ψ p
    RetainedPairDivergenceWitness G V J β γ K ψ p →
    retainedTripleLayerOrderThreeNorm ΩD (fun _ => 1) (Ht[hG,ΩD,op] J) ≤
      ((N : ℝ) * (B * Real.sqrt N) * Csum * (36 + 8 * (S.L : ℝ)^2 * Real.exp (6 * θ))) * γ := by
  intro J hWitness
  obtain ⟨hK, hψ, hp⟩ := retained_divergence_operator_current_components V J β γ K ψ p hWitness
  have hK' (i j : Fin 4) (x : Fine) : landauSiteWeight (fun _ => 1) x * spc[x]^2 * ‖K i j x‖ ≤ γ := by
    change 1 * spc[x]^2 * ‖K i j x‖ ≤ γ
    rw [one_mul, mul_comm]
    exact (le_div_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 2)).1
      (landauLocalHolder_unit_site_value V (fun i : Fin 4 × Fin 4 => K i.1 i.2) hK (i,j) x)
  have hψ' (x : Fine) : landauSiteWeight (fun _ => 1) x * spc[x]^2 * ‖ψ x‖ ≤ γ := by
    change 1 * spc[x]^2 * ‖ψ x‖ ≤ γ
    rw [one_mul, mul_comm]
    exact (le_div_iff₀ (pow_pos (vectorBlockSpacing_pos S x) 2)).1
      (landauLocalHolder_unit_site_value V (fun _ : Unit => ψ) hψ () x)
  have hp' (i : Fin 4) (x : Fine) : landauSiteWeight (fun _ => 1) x * spc[x]^3 * ‖p i x‖ ≤ γ := by
    simpa only [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (landauValue_sample_le (fun _ => 1) (-3) p i x).trans hp
  have hBound := retainedTripleLift_transpose_bound hG ΩD V op hB hθ h hV hTrans hRM hCsum
    (σ := 0) (fun c => by simpa only [sub_zero] using hSum c) (fun _ => 1) (retainedLinearisingWeight_one 0 le_rfl)
    K ψ p hWitness.2.1 hγ hγ hγ hK' hψ' hp'
  refine ((retainedTripleLayerOrderThreeNorm_le ΩD _ (fun _ => zero_le_one) _ (by positivity)).2 hBound).trans_eq ?_
  ring

/-- The weighted layer transpose of the Hessian, using its covariant curl
and the curvature correction on the supported bonds. -/
theorem retainedTriple_hessian_transpose_bound (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (op : RetainedTripleOperators hG ΩD) {β B θ σ Csum ε : ℝ}
    (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hσ : 0 ≤ σ) (hCsum : 0 ≤ Csum) (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (h : RetainedTripleOperatorBounds hG ΩD V op β B θ)
    (hV : ∀ i x, V i x ∈ G.complexified) (hTrans : ∀ y : Bp S, VectorBlockTransports S V y 2)
    (hTr : ∀ i x (Z : Mat), ‖Ad (V i x) Z‖ ≤ 2 * ‖Z‖)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hRM₁ : 1 ≤ S.R * S.L ^ S.mM)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' ΩD))
      (ε * (a0 S / sp S.L S.k j)^2))
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-((θ - σ) * dB S y c))) ≤ Csum)
    (w : Bp S → ℝ) (hw : landauWeightOfRate σ w) (A : Forms) :
    let CΔ := (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) * Real.exp (σ * (4 + 3 * (S.L : ℝ)))
    retainedTripleLayerOrderThreeNorm ΩD w (Ht[hG,ΩD,op] (hessOp (aC S) hG V A)) ≤
      ((N : ℝ) * (B * Real.sqrt N) * Csum * (64 + 4 * CΔ)) * landauFieldNorm V w A := by
  intro CΔ
  let n := landauFieldNorm V w A
  let K := D1 (aC S) V A
  let Ht := Ht[hG,ΩD,op]
  let p := piF1 hG (S.ef ⁻¹' ΩD) (hessOp' (aC S) hG V A)
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hn : 0 ≤ n := landauFieldNorm_nonneg V _ (fun y => (hw.1 y).le) A
  have hAnti (i j : Fin 4) (x : Fine) : K i j x = -K j i x := congrFun (D1_antisymm (aC S) V A j i) x
  have hGrad (i j : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^2 * ‖Dfw (aC S) V i (A j) x‖ ≤ n := by
    let d (z : Fin 4 × Fin 4) := Dfw (aC S) V z.1 (A z.2)
    have hNorm : landauValueNorm w (-2) d ≤ n := le_max_right _ _
    simpa only [d, neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (landauValue_sample_le w (-2) d (i,j) x).trans hNorm
  have hK (i j : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^2 * ‖K i j x‖ ≤ 2 * n := by
    change landauSiteWeight w x * spc[x]^2 * ‖Dfw (aC S) V i (A j) x - Dfw (aC S) V j (A i) x‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (mul_nonneg (hw.1 _).le (sq_nonneg _))).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add (hGrad i j x) (hGrad j i x)
  have hpNorm : landauValueNorm w (-3) p ≤ CΔ * n :=
    retained_triple_weighted_hessian_value hG (S.ef ⁻¹' ΩD) V hRM₁ hε hεh hσ hP hTr A w hw
  have hp (i : Fin 4) (x : Fine) : landauSiteWeight w x * spc[x]^3 * ‖p i x‖ ≤ CΔ * n := by
    simpa only [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
      (landauValue_sample_le w (-3) p i x).trans hpNorm
  have hBd := retainedTripleLift_transpose_bound hG ΩD V op hB hθ h hV hTrans hRM hCsum hSum w hw
    K (0 : Scalars) p hAnti (mul_nonneg (by norm_num) hn) le_rfl (mul_nonneg hCΔ hn) hK (by simp) hp
  have hSrc : Ht (landauDivergenceCurrent V K 0 p) = Ht (hessOp (aC S) hG V A) := by
    have hZero : D0 (aC S) V (0 : Scalars) = 0 := map_zero (D0L (aC S) V)
    change Ht (Ds2 (aC S) V K + D0 (aC S) V 0 + p) = Ht (Ds2 (aC S) V K + hessOp' (aC S) hG V A)
    rw [hZero, add_zero, map_add, map_add]
    change Ht (Ds2 (aC S) V K) + Ht (piF1 hG (S.ef ⁻¹' ΩD) (hessOp' (aC S) hG V A)) = _
    rw [retainedTripleLiftTranspose_support]
  rw [hSrc] at hBd
  exact ((retainedTripleLayerOrderThreeNorm_le ΩD w (fun y => (hw.1 y).le) _ (by positivity)).2 hBd).trans_eq
    (by ring)

end

end CoreLean.WalkLocal
