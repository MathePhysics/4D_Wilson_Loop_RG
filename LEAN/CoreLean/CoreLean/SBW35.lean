module

public import CoreLean.SBW34

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: `Z_□` along the moves

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): the terms are formed "from the
averages and the operator `Δ'_𝖺` of the given sequence at the sites of `□̃⁶` and their blocks …; at the admissible pairs
they are … holomorphic". For `w` analytic along the moves and vanishing outside `Ω_D^□`, `(Z_□w)(x)` is analytic at
every site: the part `Π_DΔ'_{𝖺,□}w` of the local sequence by `scalar_delta_analyticAt_of_Ad`; in `Δ'_𝖺(𝐔)w` of the given
sequence the Laplacian reads the links at `x` and `w`, and the constraint part `Ad_{W(y,x)}^{-1}avg_W(y)w` at the block
centre `y` of `x` vanishes for every configuration unless the block of `y` meets `Ω_D^□`, in which case `y ∈ □̃⁵`
(`cubeD_ball`), where the cone condition holds (`near_facts5`, `qgood_pts_of_cone5`).
* `near_facts5`, `qgood_pts_of_cone5`: as `near_facts`, `qgood_pts_of_cone` for the points of `𝐁` in `□̃⁵`;
* `Ad_apply_analyticAt`: `p ↦ Ad_{W(p)}g(p)` for analytic `g`;
* `Zq_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Geometry

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

/-- **A point of `𝐁` in `□̃⁵`**: its scale is at most `j + 1`, its ball and the blocks of its level-`j(y)` cell and of
the neighbouring cell in the direction `0` lie in `□̃⁹` (as `near_facts`, with `6s_j + 2s_j ≤ 10s_j`). -/
lemma near_facts5 (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hy5 : y ∈ enl q 5) :
    S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 ∧
      (∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ enl q 9) ∧
      RetainedUnit.blockN S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)) ⊆ enl q 9 ∧
      RetainedUnit.blockN S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0) ⊆ enl q 9 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 6 * sM S q.1 := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((5 : ℕ) : ℝ) + 1) * sM S q.1 := hy5
    push_cast at this; linarith
  have hsc : S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hLn : (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hin9 : ∀ z, dist (S.ef z) (S.ef y) ≤ 2 * sM S q.1 → z ∈ enl q 9 := fun z hz => by
    show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have := dist_triangle (S.ef z) (S.ef y) (cubeC hM hR (q := q))
    push_cast; linarith
  obtain ⟨-, hjk, hTL, -⟩ := SFBounds.detB_facts S hy
  have hlp : RetainedGauge.levelPoint S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)) = S.ef y :=
    RetainedGauge.levelPoint_crd S hjk hTL
  have hsp : sp S.L S.k (S.toDomSeq.sc y) = (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S := rfl
  refine ⟨hsc, fun z hz => hin9 z ?_, fun x hx => hin9 x ?_, fun x hx => hin9 x ?_⟩
  · rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT z - emb S.L S.k S.mT y‖ ≤ _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    have : (Blocks.dinf z y : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y := by exact_mod_cast hz
    have h1 : (Blocks.dinf z y : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S :=
      mul_le_mul_of_nonneg_right this (eta_pos S.Lpos).le
    linarith
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y))) ≤
        sp S.L S.k (S.toDomSeq.sc y) / 2 := hx
    rw [hlp, hsp] at h1
    linarith
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S (S.toDomSeq.sc y)
        (crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0)) ≤ sp S.L S.k (S.toDomSeq.sc y) / 2 := hx
    have hofs : crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0 =
        LatticePaths.ofs (crd S (S.toDomSeq.sc y) (S.ef y)) (Pi.single 0 1) := by
      have := LatticePaths.ofs_add_single (crd S (S.toDomSeq.sc y) (S.ef y)) 0 0 1
      rw [zero_add, LatticePaths.ofs_zero, one_smul] at this
      exact this.symm
    rw [hofs, RetainedGauge.levelPoint_ofs S hjk, hlp] at h1
    have h2 : ‖(fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) * sp S.L S.k (S.toDomSeq.sc y) :
        AddCircle (ellT S.L S.mT)))‖ ≤ sp S.L S.k (S.toDomSeq.sc y) := by
      refine (pi_norm_le_iff_of_nonneg (Lattices.sp_pos S.Lpos _).le).2 fun ν => ?_
      refine (Lattices.norm_coe_le _).trans ?_
      have hsp0 : 0 < sp S.L S.k (S.toDomSeq.sc y) := Lattices.sp_pos S.Lpos (S.toDomSeq.sc y)
      by_cases hν : ν = 0
      · subst hν; simp [abs_of_pos hsp0]
      · simp [Pi.single_eq_of_ne hν, hsp0.le]
    have h3 := dist_triangle (S.ef x) (S.ef y + fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
      sp S.L S.k (S.toDomSeq.sc y) : AddCircle (ellT S.L S.mT))) (S.ef y)
    have h4 : dist (S.ef y + fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
        sp S.L S.k (S.toDomSeq.sc y) : AddCircle (ellT S.L S.mT))) (S.ef y) ≤ sp S.L S.k (S.toDomSeq.sc y) := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h2
    rw [hsp] at h1 h3 h4
    linarith

/-- **The cone condition at a point of `𝐁` in `□̃⁵`.** -/
lemma qgood_pts_of_cone5 (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {U : Config N (SequenceAverages.N0 S)} (hQG : ConeHyp q U)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hy5 : y ∈ enl q 5) :
    SFCov.QGood1 (hS S) S.mT S.k U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)) := by
  obtain ⟨hsc, -, hb0, hb1⟩ := near_facts5 hD hq hy hy5
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc y) with h0 | h1
  · exact qgood1_level_zero U 0 _ _ h0
  · exact hQG _ h1 (Blocks.DomSeq.sc_le _ _) hsc 0 _ hb0 hb1

end Geometry

variable [NeZero N]

/-- If `p ↦ Ad_{W(p)}Z` is analytic for every `Z`, so is `p ↦ Ad_{W(p)}g(p)` for an analytic `g`. -/
lemma Ad_apply_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → GLN} {p₀ : E}
    (hW : ∀ Z : Mat, AnalyticAt ℂ (fun p => Ad (W p) Z) p₀) {g : E → Mat} (hg : AnalyticAt ℂ g p₀) :
    AnalyticAt ℂ (fun p => Ad (W p) (g p)) p₀ := by
  have hA : AnalyticAt ℂ (fun p => AdL (W p)) p₀ :=
    WalkLocal.triple_linear_family_analyticAt (F := fun p => (AdL (W p)).toLinearMap) hW
  exact clm_apply_analyticAt hA hg

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

include hme heM in
/-- **`Z_□w` is analytic along the moves** for `w` analytic and vanishing outside `Ω_D^□`, at a quadruple with the cone
conditions near `□`. -/
theorem Zq_analyticAt {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (w : Mv → Fine → Mat) (hw : AnalyticAt ℂ w v)
    (hsupp : ∀ v' x, x ∉ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM → w v' x = 0) :
    AnalyticAt ℂ (fun v' => Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (Quad.move U v').U (w v')) v := by
  classical
  have hn := hn_of_mM (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hmM
  have hPts := cubeT_pts_good hme heM hD hq he _ hQG
  have hU := move_val_analyticAt U v
  -- the part of the local sequence
  have hT : AnalyticAt ℂ (fun v' => eclm (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U))) v :=
    eclm_analyticAt (scalar_delta_analyticAt_of_Ad (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (fun v' => (Quad.move U v').U)
      (fun v' => Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U) v hU
      (fun y hy x hx Z => Ad_Wf_analyticAt (S := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (fun v' => (Quad.move U v').U) hU hn hy hx (hPts (toBP _ y hy)) Z))
  have hT2 : AnalyticAt ℂ (fun v' => piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v').U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U) (w v'))) v :=
    linear_analyticAt _ (clm_apply_analyticAt hT hw)
  refine SFBounds.pi_analyticAt fun x => ?_
  unfold Zq
  refine AnalyticAt.sub ?_ (analyticAt_pi_iff.1 hT2 x)
  -- the part of the given sequence: the Laplacian and the constraint
  have he (v' : Mv) : DeltaS S.toDomSeq (Quad.move U v').U (Wf S (Quad.move U v').U) (w v') x =
      Lap 1 (Quad.move U v').U (w v') x + Ncon S.toDomSeq (Wf S (Quad.move U v').U) (w v') x := by
    rw [DeltaS_eq, Pi.add_apply, ← LapL_apply S (Quad.move U v').U]
    rfl
  simp only [he]
  have hwc : ∀ z, AnalyticAt ℂ (fun v' => w v' z) v := fun z => analyticAt_pi_iff.1 hw z
  refine AnalyticAt.add ?_ ?_
  · have hfw (μ : Fin 4) (z : Fine) :
        AnalyticAt ℂ (fun v' => Dfw 1 (Quad.move U v').U μ (w v') z) v := by
      simp only [Dfw, _root_.inv_one, one_smul]
      exact (SFBounds.Ad_analyticAt (hU μ z) (hwc _)).sub (hwc z)
    unfold Lap
    refine Finset.analyticAt_fun_sum _ fun μ _ => ?_
    have hlink (v' : Mv) : (Quad.move U v').U.val ⟨x, μ, false⟩ = ((Quad.move U v').U μ (x - unit _ μ))⁻¹ := rfl
    simp only [Dbw, hlink, _root_.inv_one, one_smul]
    exact (SFBounds.Ad_analyticAt (inv_analyticAt (hU μ (x - unit _ μ))) (hfw μ _)).sub (hfw μ x)
  · set y := bc S.toDomSeq x with hyd
    have hy : y ∈ detB S.toDomSeq := bc_mem_detB S x
    have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y := mem_blk_bc S x
    have hw' (v' : Mv) := avgW_blk S.toDomSeq (Wf S (Quad.move U v').U) hy (w v')
    change AnalyticAt ℂ (fun v' => _ • Ad (Wf S (Quad.move U v').U y x)⁻¹
      (avgW S.toDomSeq (Wf S (Quad.move U v').U) y (w v'))) v
    by_cases hmeet : ∃ z ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        z ∈ cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    · -- the block of `y` meets `Ω_D^□`: `y ∈ □̃⁵`, where the cone condition holds
      obtain ⟨z, hzB, hzC⟩ := hmeet
      have hbz : bc S.toDomSeq z = y := bc_of_mem_blk S.toDomSeq hy hzB
      have hy5 : y ∈ enl q 5 := by
        have h5 := cubeD_ball hme heM hD (by omega) hq hzC (bc S.toDomSeq z) (by rw [dinf_self'']; exact Nat.zero_le _)
        rwa [hbz] at h5
      have hQ := qgood_pts_of_cone5 hD hq hQG hy hy5
      have hAd : ∀ z' ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
          AnalyticAt ℂ (fun v' => Ad (Wf S (Quad.move U v').U y z') Z) v := fun z' hz' Z =>
        Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) hU hnn hy hz' hQ Z
      have ha : AnalyticAt ℂ (fun v' => avgW S.toDomSeq (Wf S (Quad.move U v').U) y (w v')) v := by
        simp only [hw']
        exact AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun z' hz' =>
          Ad_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U y z') (hAd z' hz') (hwc z'))
      exact (Ad_inv_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U y x) (hAd x hx) ha).fun_const_smul
    · -- the block of `y` does not meet `Ω_D^□`: the constraint part vanishes for every configuration
      push_neg at hmeet
      have h0 : ∀ v', avgW S.toDomSeq (Wf S (Quad.move U v').U) y (w v') = 0 := fun v' => by
        rw [hw' v']
        refine (congrArg _ (Finset.sum_eq_zero fun z hz => ?_)).trans (smul_zero _)
        rw [hsupp v' z (hmeet z hz)]
        simp [Ad]
      simp only [h0]
      have : ∀ v', Ad (Wf S (Quad.move U v').U y x)⁻¹ (0 : Mat) = 0 := fun v' => by simp [Ad]
      simp only [this, smul_zero]
      exact analyticAt_const

end WalkFamilies
end CoreLean

end
