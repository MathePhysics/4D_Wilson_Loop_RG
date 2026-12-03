import CoreLean.WalkScalarDirichletMixedChain

/-! Signed pointwise first derivatives of the retained scalar factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay
  SFBounds SFBox CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ (Fine → Mat)
set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

lemma scalar_walk_first_sup_coeff_nonneg (S : SeqDom) (N j : ℕ) {δ α C : ℝ}
    (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hC : 0 ≤ C) : 0 ≤ Cuw1 S S N δ α C j := by
  have hC₃ : 0 ≤ max C 3 := le_max_of_le_left hC
  have hCv : 0 ≤ Cv S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
    positivity
  have hCg : 0 ≤ Cg S δ (Csc S N) (4 * N * (S.L : ℝ) ^ 4) α := by
    have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
    have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
    positivity
  unfold Cuw1
  positivity

set_option maxHeartbeats 4100000 in
-- The source and output stencils are evaluated in the same clipped frame.
/-- Both placements of a first difference on the clipped scalar
factor, with a source supported in a single block. -/
theorem scalar_dirichlet_factor_first_sup (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {q : Cube} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {α δ C : ℝ} (hC : 0 ≤ C) (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (F : ClippedScalarFrame (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U α δ)
    (hbond : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ μ z, z ∈ nearD T D → U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4)
    {y y' x : Fine} (hy : y ∈ ptsQ hM hR (q := q)) (hy' : y' ∈ ptsQ hM hR (q := q))
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (f : Fine → Mat) (hf : ∀ z, z ∉ Blk S.toDomSeq (S.toDomSeq.sc y') y' → f z = 0)
    {B : ℝ} (hB : 0 ≤ B) (hfB : ∀ z, ‖f z‖ ≤ B) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let M := Real.sqrt N * Cuw1 S S N δ α C (S.toDomSeq.sc y) *
      Real.exp (-(7 / 8 * δ * S.dF y y')) * B
    ‖Dd b U κ ((H * K * H) f) x‖ ≤ M ∧ ‖(H * K * H) (Dd b U κ f) x‖ ≤ M := by
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D : Set Fine := scalarCubeDir (S := S) hM hR hme heM hD q
  let h := hWDir S hM hR hD q
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD D) (scalarCubeOp hM hR hme heM hD U q)
  let V := cfgX (truncD T D F.field)
  let u := F.gauge
  let v := SFCov.AdL0 T (fun z => (u z)⁻¹) f
  let m := mh1 hM hR (q := q) C
  have hTL : T.L = S.L := rfl
  have hK : K = Gp' T.toDomSeq U (Wf T U) D := by
    simp only [K, scalarCubeOp, dite_eq_left hq]
    rfl
  have hG : H * K * H = FL T U (Wf T U) D h := by rw [hK]; rfl
  have hh (z : Fine) : |h z| ≤ 1 := by
    obtain ⟨h₀, h₁⟩ := (toDomainsDirichlet S hM hR hD).pu_mem q (lift S z)
    exact (abs_of_nonneg h₀).trans_le h₁
  obtain ⟨hyT, hsy⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy
  obtain ⟨hy'T, hsy'⟩ := ptsQ_T hM hR hqt hme heM hM₃ hy'
  change T.toDomSeq.sc y = _ at hsy
  change T.toDomSeq.sc y' = _ at hsy'
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y := by rw [hsy]; exact hx
  have hvs (z : Fine) (hz : z ∉ Blk T.toDomSeq (T.toDomSeq.sc y') y') : v z = 0 := by
    rw [hsy'] at hz
    change Ad (u z)⁻¹ (f z) = 0
    simp [hf z hz, Ad]
  have hv (z : Fine) : hs (v z) ≤ B := by
    change hs (Ad (u z)⁻¹ (f z)) ≤ B
    rw [hs_Ad_unitary (SupportCont.unitary_inv (F.unitary z))]
    exact (hs_le_opNorm (NeZero.pos N) _).trans (hfB z)
  have hb := units_i_one (T := T) F.estimate h hh (m1 := m)
    (fun i z => dir_cutoff_first hM hR hD hC hLip q z i) hyT hy'T hxT hB hvs hv κ
  let k := Cu1 T N δ α m (T.toDomSeq.sc y) * Real.exp (-(7 / 8 * δ * T.dF y y')) * B
  have hdf : hs (Dd b V κ (FL T V (Wf T V) D h v) x) ≤ k := by
    cases b
    · exact hb.2.1
    · exact hb.1
  have hfd : hs (FL T V (Wf T V) D h (Dd b V κ v) x) ≤ k := by
    cases b
    · exact hb.2.2.2
    · exact hb.2.2.1
  have hdfG := clipped_scalar_factor_Dd_gauge (T := T) D U F hbond h b κ f x
  have hfdG : FL T U (Wf T U) D h (Dd b U κ f) =
      SFCov.AdL0 T u (FL T V (Wf T V) D h (Dd b V κ v)) := by
    refine (FL_gauge (T := T) D U V u F.inverse_cov h (Dd b U κ f)).trans ?_
    exact congrArg (fun w => SFCov.AdL0 T u (hmul h w))
      (clipped_scalar_source_in_frame (T := T) D U F hbond h b κ f)
  have hδ := F.estimate.hδ0.le
  obtain ⟨hCv, hCg⟩ := consts_nonneg (N := N) F.estimate
  have hCu : Cu1 T N δ α m (T.toDomSeq.sc y) ≤ Cuw1 S S N δ α C (S.toDomSeq.sc y) := by
    rw [hsy]
    have hh := Cu1_le hM hR T hTL q δ α C hδ hCv (ptsQ_scale hM hR hqt hM₃ hy).2
    exact hh
  have hCu₀ : 0 ≤ Cu1 T N δ α m (T.toDomSeq.sc y) := by
    have hm : 0 ≤ m := (abs_nonneg _).trans (dir_cutoff_first hM hR hD hC hLip q y 0).1
    unfold Cu1
    positivity
  have hd := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) y y'
  have he := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 7 / 8 * δ by positivity)))
  have hbound (Z Z' : Mat) (hZ : Z = Ad (u x) Z') (hZ' : hs Z' ≤ k) :
      ‖Z‖ ≤ Real.sqrt N * Cuw1 S S N δ α C (S.toDomSeq.sc y) *
        Real.exp (-(7 / 8 * δ * S.dF y y')) * B := by
    rw [hZ, SupportCont.opNorm_Ad_unitary (F.unitary x)]
    refine (opNorm_le_sqrt_mul_hs _).trans ?_
    refine (mul_le_mul_of_nonneg_left (hZ'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hCu he (Real.exp_pos _).le (hCu₀.trans hCu)) hB))
      (Real.sqrt_nonneg _)).trans_eq ?_
    ring
  change ‖Dd b U κ ((H * K * H) f) x‖ ≤ _ ∧ ‖(H * K * H) (Dd b U κ f) x‖ ≤ _
  rw [hG]
  exact ⟨hbound _ _ hdfG hdf, hbound _ _ (congrFun hfdG x) hfd⟩

set_option maxHeartbeats 3600000 in
-- The finite sum splits the input into the actual source blocks of the cube.
/-- The differentiated first factor on all blocks in the scalar
sup norms. -/
theorem scalar_dirichlet_first_Dd_sup_blocks (U : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) {α δ C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ a b, |prof a - prof b| ≤ C * |a - b|)
    (hframe : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      ∃ F : ClippedScalarFrame T D U α δ, ∀ μ z, z ∈ nearD T D →
        U μ z = (cfgX (truncD T D F.field)).gauge F.gauge μ z)
    (b : Bool) (κ : Fin 4) (q : Cube) (f : Fine → Mat) (y : Bp S)
    (hc : 0 ≤ Cuw1 S S N δ α C (S.toDomSeq.sc y.1)) :
    let H := hCDir (N := N) S hM hR hD q
    let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    nrmB S (Dd b U κ ((H * K * H) f)) y ≤
      Real.sqrt N * Cuw1 S S N δ α C (S.toDomSeq.sc y.1) *
        ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z := by
  classical
  dsimp only
  let H := hCDir (N := N) S hM hR hD q
  let K := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
    (scalarCubeOp hM hR hme heM hD U q)
  let A : Op := DdL b U κ * (H * K * H)
  let c := Real.sqrt N * Cuw1 S S N δ α C (S.toDomSeq.sc y.1)
  let I := ptsB hM hR q
  have hrhs : 0 ≤ c * ∑ z ∈ I, Real.exp (-(7 / 8 * δ * S.dF y.1 z.1)) * nrmB S f z :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc)
      (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
  change nrmB S (A f) y ≤ _
  apply nrmB_le_of hrhs
  intro x hx
  by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
  swap
  · have hH : H = 0 := inactive_scalar_cutoff hM hR hD q hq
    have hz : A f = 0 := by simp [A, hH]
    simpa only [hz, Pi.zero_apply, norm_zero] using hrhs
  by_cases hy : y ∈ I
  swap
  · have hz : A f x = 0 := derivative_cutoff_out hM hR hD U b κ q y hy (K (H f)) hx
    simpa only [hz, norm_zero] using hrhs
  obtain ⟨F, hbond⟩ := hframe q hq
  have hA (z : Bp S) (hz : z ∉ I) : A (blkPart S.toDomSeq z.1 f) = 0 := by
    change DdL b U κ (H (K (H (blkPart S.toDomSeq z.1 f)))) = 0
    rw [cutoff_blkPart_zero hM hR hD q z hz f, map_zero, map_zero, map_zero]
  rw [apply_of_supported_blocks A f I hA, Finset.sum_apply, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => ?_)
  have hbd (w : Fine) : ‖blkPart S.toDomSeq z.1 f w‖ ≤ nrmB S f z :=
    (norm_blkPart_le S z f w).trans (blkPart_nrmB_le S z f)
  have h := scalar_dirichlet_factor_first_sup hM hR hme heM hD U hM₃ hq hC hLip F hbond b κ
    ((mem_ptsB hM hR).mp hy) ((mem_ptsB hM hR).mp hz) hx (blkPart S.toDomSeq z.1 f)
    (blkPart_supp S.toDomSeq z.2 f) (nrmB_nonneg _ _) hbd
  exact h.1.trans_eq (by dsimp only [c]; ring)

end CoreLean.WalkLocal
