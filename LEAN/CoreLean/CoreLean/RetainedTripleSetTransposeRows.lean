module

public import CoreLean.RetainedTripleSetLinearisingJoint
public import CoreLean.RetainedDivergenceFixedTranspose

@[expose] public section

/-! The weighted transpose on the rows with first endpoint in the support. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SFBounds BlockFormDirichlet
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)

/-- The order-minus-three norm uses exactly the rows read by the lift. -/
def retainedTripleSetLayerOrderThreeNorm (Z : Set Torus) (w : Bp S → ℝ) (ν : Rows[Z]) : ℝ :=
  sSup {t | ∃ c : retainedTripleSetRows Z, t = retainedAverageLayerWeight S w (-3) c.val * ‖ν c‖}

theorem retainedTripleSetLayerOrderThreeNorm_nonneg (Z : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ν : Rows[Z]) :
    0 ≤ retainedTripleSetLayerOrderThreeNorm Z w ν := by
  apply Real.sSup_nonneg
  rintro t ⟨c,rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)

theorem retainedTripleSetLayerOrderThreeNorm_le (Z : Set Torus) (w : Bp S → ℝ) (ν : Rows[Z])
    {M : ℝ} (hM : 0 ≤ M) :
    retainedTripleSetLayerOrderThreeNorm Z w ν ≤ M ↔
      ∀ c : retainedTripleSetRows Z, retainedAverageLayerWeight S w (-3) c.val * ‖ν c‖ ≤ M := by
  constructor
  · intro h c
    let f (b : retainedTripleSetRows Z) := retainedAverageLayerWeight S w (-3) b.val * ‖ν b‖
    have hRange : {t | ∃ b : retainedTripleSetRows Z, t = f b} = Set.range f := by
      ext t
      exact exists_congr fun _ => eq_comm
    have hs : f c ≤ sSup {t | ∃ b : retainedTripleSetRows Z, t = f b} := by
      rw [hRange]
      exact le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self c)
    exact hs.trans h
  · intro h
    exact Real.sSup_le (fun _ ⟨c,hc⟩ => hc ▸ h c) hM

theorem retainedTripleSetLayerNorm_le (Z : Set Torus) (w : Bp S → ℝ) (ν : Rows[Z])
    {M : ℝ} (hM : 0 ≤ M) :
    retainedTripleSetLayerNorm Z w ν ≤ M ↔
      ∀ c : retainedTripleSetRows Z, retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖ ≤ M := by
  constructor
  · intro h c
    let f (b : retainedTripleSetRows Z) := retainedAverageLayerWeight S w (-1) b.val * ‖ν b‖
    have hRange : {t | ∃ b : retainedTripleSetRows Z, t = f b} = Set.range f := by
      ext t
      exact exists_congr fun _ => eq_comm
    have hs : f c ≤ sSup {t | ∃ b : retainedTripleSetRows Z, t = f b} := by
      rw [hRange]
      exact le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self c)
    exact hs.trans h
  · intro h
    exact Real.sSup_le (fun _ ⟨c,hc⟩ => hc ▸ h c) hM

theorem retainedTripleSetLayerNorm_nonneg (Z : Set Torus) (w : Bp S → ℝ)
    (hw : ∀ y, 0 ≤ w y) (ν : Rows[Z]) :
    0 ≤ retainedTripleSetLayerNorm Z w ν := by
  apply Real.sSup_nonneg
  rintro t ⟨c,rfl⟩
  exact mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)

/-- The trace transpose of the actual lift uses the physical layer volumes. -/
def retainedTripleSetLiftTranspose (hG : G.LieInput) (Z : Set Torus)
    (op : RetainedTripleSetOperators hG Z) : Forms →ₗ[ℂ] Rows[Z] :=
  transpose (wpair fun c : retainedTripleSetRows Z => (c.val.ac : ℂ)^4) (pairForm1 (aC S))
    (by simpa only [Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun c : retainedTripleSetRows Z => c.val.ac^4)
        fun c => pow_pos c.val.ac_pos 4)) (retainedTripleSetLift hG Z op)

theorem retainedTripleSetLiftTranspose_pair (hG : G.LieInput) (Z : Set Torus)
    (op : RetainedTripleSetOperators hG Z) (W : Forms) (ν : Rows[Z]) :
    wpair (fun c : retainedTripleSetRows Z => c.val.ac^4) ν (retainedTripleSetLiftTranspose hG Z op W) =
      pair1 (aC S) (retainedTripleSetLift hG Z op ν) W := by
  rw [wpair_symm]
  change wpair (fun c : retainedTripleSetRows Z => (c.val.ac : ℂ)^4)
    (retainedTripleSetLiftTranspose hG Z op W) ν =
      pairForm1 (aC S) (retainedTripleSetLift hG Z op ν) W
  rw [pairForm1_symm]
  exact transpose_spec _ _ _ _ _ _

/-- The lift of the triple is supported on the fine bonds on which it
acts, so its transpose depends only on the compressed source. -/
theorem retainedTripleSetLiftTranspose_compress_congr (hG : G.LieInput) (Z : Set Torus)
    (op : RetainedTripleSetOperators hG Z) {W W' : Forms}
    (hEq : retainedTripleCompress hG Z W = retainedTripleCompress hG Z W') :
    retainedTripleSetLiftTranspose hG Z op W = retainedTripleSetLiftTranspose hG Z op W' := by
  let B := wpair (N := N) (fun b : retainedTripleSetRows Z => (b.val.ac : ℂ)^4)
  have hB : B.Nondegenerate := by
    simpa only [B,Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun b : retainedTripleSetRows Z => b.val.ac^4)
        fun b => pow_pos b.val.ac_pos 4)
  let Ht := retainedTripleSetLiftTranspose hG Z op
  let P := piF1 hG (S.ef ⁻¹' Z)
  let H := retainedTripleSetLift hG Z op
  have hPW : P W = P W' := congrArg Subtype.val hEq
  apply sub_eq_zero.1
  apply hB.1
  intro ν
  change B (Ht W - Ht W') ν = 0
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have hH : P (H ν) = H ν :=
    congrArg Subtype.val (retainedTripleCompress_self hG Z (op.H (piFun hG (retainedTripleSetRows Z) ν)))
  have he (U : Forms) : B (Ht U) ν = pairForm1 (aC S) (H ν) U := by
    rw [show B (Ht U) ν = B ν (Ht U) from wpair_symm _ _ _]
    exact (retainedTripleSetLiftTranspose_pair hG Z op U ν).trans (pairForm1_apply _ _ _).symm
  rw [he W,he W',← hH]
  rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z),CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z)]
  rwa [hPW]

/-- A delta source on one row costs its own layer spacing in (T1). -/
theorem retainedTripleSet_single_layer_norm (Z : Set Torus) (c : retainedTripleSetRows Z)
    (θ : ℝ) (A : Mat) :
    retainedTripleSetLayerNorm Z (fun y => Real.exp (θ * dB S y (layerInitialCenter c.val)))
      (Pi.single c A) ≤ c.val.ac * ‖A‖ := by
  apply (retainedTripleSetLayerNorm_le Z _ _ (mul_nonneg c.val.ac_pos.le (norm_nonneg _))).2
  intro b
  by_cases hb : b = c
  · subst b
    simp only [retainedAverageLayerWeight,dB,S.dF_self,mul_zero,Real.exp_zero,neg_neg,
      Real.rpow_one,one_mul,Pi.single_eq_same]
    exact le_rfl
  · simp only [Pi.single_eq_of_ne hb,norm_zero,mul_zero]
    exact mul_nonneg c.val.ac_pos.le (norm_nonneg _)

/-- Lie projection in the selected weighted layer norm. -/
theorem retainedTripleSetLayerNorm_pi_le (hG : G.LieInput) (Z : Set Torus)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (ν : Rows[Z]) :
    retainedTripleSetLayerNorm Z w (piFun hG (retainedTripleSetRows Z) ν) ≤
      Real.sqrt N*retainedTripleSetLayerNorm Z w ν := by
  let π := piFun hG (retainedTripleSetRows Z)
  let n := retainedTripleSetLayerNorm Z w ν
  have hn : 0 ≤ n := retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw y).le) ν
  apply (retainedTripleSetLayerNorm_le Z _ _ (mul_nonneg (Real.sqrt_nonneg _) hn)).2
  intro b
  let a := retainedAverageLayerWeight S w (-1) b.val
  have ha : 0 ≤ a := mul_nonneg (hw _).le (Real.rpow_nonneg b.val.ac_pos.le _)
  have hb : a * ‖ν b‖ ≤ n := (retainedTripleSetLayerNorm_le Z w ν hn).1 le_rfl b
  change a * ‖piProj hG (ν b)‖ ≤ Real.sqrt N*n
  calc
    _ ≤ a * (Real.sqrt N * ‖ν b‖) := mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) ha
    _ = Real.sqrt N * (a * ‖ν b‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

/-- The weighted first-order lift bound, including the layer Lie projection. -/
theorem retainedTripleSetLift_weighted_bound (hG : G.LieInput) (Z : Set Torus) (V : Cfg)
    (op : RetainedTripleSetOperators hG Z) {β B θ : ℝ} (hB : 0 ≤ B)
    (hOp : RetainedTripleSetOperatorBounds hG Z V op β B θ)
    (w : Bp S → ℝ) (hw : landauWeightOfRate θ w) (ν : Rows[Z]) :
    landauFieldNorm V w (retainedTripleSetLift hG Z op ν) ≤
      B * Real.sqrt N * retainedTripleSetLayerNorm Z w ν := by
  let π := piFun hG (retainedTripleSetRows Z)
  have hp := retainedTripleSetLayerNorm_pi_le hG Z w hw.1 ν
  exact ((retainedTripleResponseNorm_field_le V w hw.1 β _).trans
    (hOp.lift w hw (π ν) (fun b => proj_mem hG _)).1).trans
    ((mul_le_mul_of_nonneg_left hp hB).trans_eq (by rw [mul_assoc]))

end

end CoreLean.WalkLocal
