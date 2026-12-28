module

public import CoreLean.SBW4
public import CoreLean.GridSBI2

@[expose] public section

/-! # The terms of one cube of `lem:scalar-block-inverse-walks` under grid maps

`𝓘_□ = h_□C_□h_□E` and `𝒬_□ = Q'^*E h_□C_□h_□E` at a cube with `CubeOK` commute with the transport on `X`
(`WGrid.I_transport`, `WGrid.Q1_transport`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **`h_□` on functions under the transport on `X`.** -/
lemma hC_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (hCDir (N := N) G.T G.hM G.hR G.hD q f) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  exact mul_transport G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz, hs z hz⟩) hs' (fun z hz h1 => G.hmapH hq z hz h1) f

/-- The sites where `h_□` does not vanish lie in the ball and within `R_d` of the centre. -/
lemma hW_ball {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)}
    (hz : hWDir _ G.hM G.hR G.hD q z ≠ 0) :
    z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) ∧ G.NearC q (G.Rd q.1 : ℤ) z := by
  have hzΩ := enl_zero_subset_ballC (r := 0) G.hme G.heM q (G.hjT hq) (hWDir_ne_enl G.hD q hz)
  exact ⟨hzΩ, (G.ball_facts hq hzΩ).2.2.2.1⟩

/-- **`h_□E` on any function under the transport on `X`.** -/
lemma hCE_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q)
        (blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD') (G.τ.transportL G.X g)) =
      G.τ.transportL G.X (hCDir (N := N) G.T G.hM G.hR G.hD q (blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD) g)) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  exact mul_transport' G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz⟩) hs' (fun z hz h1 => G.hmapH hq z hz h1) _ _
    fun z _ hz => G.corner_pt hG hq g (G.hW_ball hq hz).2

/-- **The values of `C_□` lie in the ball.** -/
lemma localInv_supp [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∉ G.cb q ((G.DL q (G.hjT hq)).ρ 0)) :
    blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q w z = 0 := by
  classical
  obtain ⟨h1, -, -, -⟩ := G.dir_op_eq hq
  have e1 : blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q =
      blockSiteInverse hG (G.DL q (G.hjT hq)).toSeqDom
        (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) U := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.1)).trans
      (congrArg (fun Ω => blockSiteInverse hG (G.DL q (G.hjT hq)).toSeqDom Ω U) h1)
  rw [e1]
  have hs := LinearMap.congr_fun (blockSiteInverse_site (G.DL q (G.hjT hq)).toSeqDom hG
    (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) U) w
  refine (congrFun hs z).trans ?_
  refine (congrFun (P_cinv (PBs_idem (G.DL q (G.hjT hq)).toSeqDom hG
    (G.cb q ((G.DL q (G.hjT hq)).ρ 0))) w) z).symm.trans ?_
  refine (PBs_apply' (G.DL q (G.hjT hq)).toSeqDom hG _ _ z).trans ?_
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hz (InBD.mem h))

/-- `Π̃_B` reads its argument on `Ω`. -/
lemma PBs_congr [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (S : SeqDom) (Ω : Set (Site (SequenceAverages.N0 S)))
    {w w' : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (h : ∀ z ∈ Ω, w z = w' z) :
    PBs S hG Ω w = PBs S hG Ω w' := by
  classical
  funext y
  rw [PBs_apply', PBs_apply']
  split_ifs with hy
  · rw [h y (InBD.mem hy)]
  · rfl

/-- The block inverse on the sites reads its argument on `Ω`. -/
lemma blockSiteInverse_congr [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (S : SeqDom)
    (Ω : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    {w w' : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (h : ∀ z ∈ Ω, w z = w' z) :
    blockSiteInverse hG S Ω U w = blockSiteInverse hG S Ω U w' := by
  rw [blockSiteInverse_site, ← cinv_P (PBs_idem S hG Ω) w, PBs_congr hG S Ω h, cinv_P (PBs_idem S hG Ω)]

/-- The block operator on the sites reads its argument on `Ω`. -/
lemma blockSiteOp_congr [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (S : SeqDom)
    (Ω : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    {w w' : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} (h : ∀ z ∈ Ω, w z = w' z) :
    blockSiteOp hG S Ω U w = blockSiteOp hG S Ω U w' := by
  have e : ∀ v, blockSiteOp hG S Ω U v = PBs S hG Ω (Qd S U (SequenceOperators.Gp S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (SequenceOperators.Gp S hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Ω (Qsd S U (PBs S hG Ω v))))) := fun v => rfl
  rw [e w, e w', PBs_congr hG S Ω h]

/-- The transports on `X` and on the Dirichlet set of a cube agree at the image of this set. -/
lemma transportL_cb {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    ∀ y ∈ G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0),
      G.τ.transportL G.X w y = G.τ.transportL (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) w y := fun y hy => by
  obtain ⟨hΩX, -, hΩ'⟩ := G.cb_map hq (G.hjT hq)
  obtain ⟨x, hx, rfl⟩ := hΩ' y hy
  rw [G.τ.transportL_map_mem _ (hΩX hx) (hΩX hx), G.τ.transportL_map_mem _ (hΩX hx) hx]

/-- **`C_□` under the transport on `X`**, on any function: `C_□` reads its argument on its Dirichlet set and has its
values there. -/
lemma localInv_X [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X w) =
      G.τ.transportL G.X (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q w) := by
  obtain ⟨-, -, h3, -⟩ := G.dir_op_eq hq
  have e2 : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
      blockSiteInverse hG (G.DL' q (G.hjT' hq)).toSeqDom (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U' := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans
      (congrArg (fun Ω => blockSiteInverse hG (G.DL' q (G.hjT' hq)).toSeqDom Ω U') h3)
  have e1 : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X w) =
      blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportL (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) w) := by
    rw [e2]
    exact blockSiteInverse_congr hG (G.DL' q (G.hjT' hq)).toSeqDom (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U'
      (G.transportL_cb hq w)
  rw [e1, ← G.localInv_transport hG hq w]
  exact G.τ.transportL_eq_X _ fun z hz => G.localInv_supp hG hq w hz

end WGrid

namespace WGrid

variable (G : WGrid)

/-- `E` keeps the support. -/
lemma corner_supp [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {S : SeqDom}
    {D : Set (Site (SequenceAverages.N0 S))} (f : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) {x : Site (SequenceAverages.N0 S)}
    (hx : blockSiteCorner hG S D f x ≠ 0) : f x ≠ 0 := by
  classical
  intro h0
  apply hx
  rw [blockSiteCorner_apply, h0]
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  rw [hp0, ite_self]

/-- **`𝓘_□ = h_□C_□h_□E` under the transport on `X`.** -/
theorem I_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) *
        blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) *
        hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) * blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD'))
        (G.τ.transportL G.X g) =
      G.τ.transportL G.X ((hCDir (N := N) G.T G.hM G.hR G.hD q *
        blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q *
        hCDir (N := N) G.T G.hM G.hR G.hD q * blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD)) g) := by
  simp only [mul_apply_eq_comp]
  rw [G.hCE_transport hG hq g, G.localInv_X hG hq, G.hC_transport hq]

/-- **`𝒬_□ = Q'^*E h_□C_□h_□E` under the transport on `X`.** -/
theorem Q1_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q) U' (G.τ.transportL G.X g) =
      G.τ.transportL G.X (Q1op hG G.hM G.hR G.hme G.heM G.hD q U g) := by
  have hP0 : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
  have hI := G.I_transport hG hq g
  simp only [mul_apply_eq_comp] at hI
  show Qsd G.T' U' (blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD') (hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q)
      (blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q)
          (blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD') (G.τ.transportL G.X g)))))) =
    G.τ.transportL G.X (Qsd G.T U (blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD) (hCDir (N := N) G.T G.hM G.hR G.hD q
      (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
        (hCDir (N := N) G.T G.hM G.hR G.hD q (blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD) g))))))
  set w := hCDir (N := N) G.T G.hM G.hR G.hD q (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
    (hCDir (N := N) G.T G.hM G.hR G.hD q (blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD) g))) with hwdef
  have hwh : ∀ z, w z ≠ 0 → hWDir _ G.hM G.hR G.hD q z ≠ 0 := fun z hz h0 => hz (by
    show ((hWDir _ G.hM G.hR G.hD q z : ℝ) : ℂ) • _ = (0 : Matrix (Fin N) (Fin N) ℂ)
    rw [h0]; simp)
  rw [hI, G.corner_transport hG hq w fun z hz => (G.hW_ball hq (hwh z hz)).2]
  exact G.Qsd_transport hq _ fun x hx => fun i =>
    (G.enl0_near hq (hWDir_ne_enl G.hD q (hwh x (corner_supp hG w hx))) i)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The values of `X_□` lie in the ball.** -/
lemma localOp_supp [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) {z : Site (SequenceAverages.N0 G.T)}
    (hz : z ∉ G.cb q ((G.DL q (G.hjT hq)).ρ 0)) :
    blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q w z = 0 := by
  classical
  obtain ⟨h1, -, -, -⟩ := G.dir_op_eq hq
  have e1 : blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q =
      blockSiteOp hG (G.DL q (G.hjT hq)).toSeqDom
        (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) U := by
    unfold blockDirichletLocalOp
    exact (dite_eq_left_of_eq_true (eq_true hq.1)).trans
      (congrArg (fun Ω => blockSiteOp hG (G.DL q (G.hjT hq)).toSeqDom Ω U) h1)
  rw [e1]
  refine (PBs_apply' (G.DL q (G.hjT hq)).toSeqDom hG _ _ z).trans ?_
  exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hz (InBD.mem h))

/-- **`X_□` under the transport on `X`**, on any function: `X_□` reads its argument on its Dirichlet set and has its
values there. -/
lemma localOp_X [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (w : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X w) =
      G.τ.transportL G.X (blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q w) := by
  obtain ⟨-, -, h3, -⟩ := G.dir_op_eq hq
  have e2 : blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
      blockSiteOp hG (G.DL' q (G.hjT' hq)).toSeqDom (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U' := by
    unfold blockDirichletLocalOp
    exact (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans
      (congrArg (fun Ω => blockSiteOp hG (G.DL' q (G.hjT' hq)).toSeqDom Ω U') h3)
  have e1 : blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X w) =
      blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportL (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) w) := by
    rw [e2]
    exact blockSiteOp_congr hG (G.DL' q (G.hjT' hq)).toSeqDom (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U'
      (G.transportL_cb hq w)
  rw [e1, ← G.localOp_transport hG hq w]
  exact G.τ.transportL_eq_X _ fun z hz => G.localOp_supp hG hq w hz

/-- **`ℰ_□ = [χ_□X_□, h_□]C_□h_□E` under the transport on `X`.** -/
theorem E_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Ecomm hG G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q) U' (G.τ.transportL G.X g) =
      G.τ.transportL G.X (Ecomm hG G.hM G.hR G.hme G.heM G.hD q U g) := by
  set v := blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
    (hCDir (N := N) G.T G.hM G.hR G.hD q (blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD) g)) with hvdef
  have hv : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
      (hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q)
        (blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD') (G.τ.transportL G.X g))) = G.τ.transportL G.X v := by
    rw [G.hCE_transport hG hq g, G.localInv_X hG hq]
  show (chiq (N := N) G.hM' G.hR' (G.cm q)
        (blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
          (hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) _)) -
      hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) (chiq (N := N) G.hM' G.hR' (G.cm q)
        (blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) _))) = _
  rw [hv, G.hC_transport hq, G.localOp_X hG hq, G.localOp_X hG hq v]
  show chiq (N := N) G.hM' G.hR' (G.cm q) (G.τ.transportL G.X _) -
      hCDir (N := N) G.T' G.hM' G.hR' G.hD' (G.cm q) (chiq (N := N) G.hM' G.hR' (G.cm q) (G.τ.transportL G.X _)) = _
  rw [show chiq (N := N) G.hM' G.hR' (G.cm q) = hmulL (chiC G.hM' G.hR' (q := G.cm q)) from rfl, G.chi_transport hq,
    G.chi_transport hq, G.hC_transport hq, ← map_sub]
  rfl

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`G_{a,□} = a₀²G'_□` of a cube with `CubeOK`**, through the Dirichlet set and the operator of `G'_□`. -/
lemma Gqa_eq [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U =
        (((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2) • cinv (piD (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q))
          (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) ∧
      Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq.2.1 U' =
        (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2) • cinv (piD (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)))
          (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) := by
  constructor
  · unfold Gqaop Gp'
    rw [scalarCubeDir_eq G.hme G.heM G.hD q hq.1 (G.hjT hq), scalarCubeOp_eq G.hme G.heM G.hD U q hq.1 (G.hjT hq)]
    rfl
  · unfold Gqaop Gp'
    rw [scalarCubeDir_eq G.hme G.heM' G.hD' (G.cm q) hq.2.1 (G.hjT' hq),
      scalarCubeOp_eq G.hme G.heM' G.hD' U' (G.cm q) hq.2.1 (G.hjT' hq)]
    rfl

/-- **`G_{a,□}` under the transport on `X`**, on any function; its values lie in the ball. -/
theorem Gqa_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq.2.1 U' (G.τ.transportL G.X v) =
        G.τ.transportL G.X (Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U v) ∧
      ∀ z, Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U v z ≠ 0 →
        z ∈ G.cb q ((G.DL q (G.hjT hq)).ρ 0) := by
  classical
  obtain ⟨g1, g2⟩ := G.Gqa_eq hq
  obtain ⟨h1, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.cb_map hq (G.hjT hq)
  have ha : ((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2 = ((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2 := by rw [G.a0_eq]
  set P := piD (N := N) (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q) with hPdef
  set P' := piD (N := N) (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)) with hP'def
  set Ω := G.cb q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  -- the values of `cinv P _` lie in the Dirichlet set
  have hsupp : ∀ w z, z ∉ Ω → cinv P (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) w z = 0 := fun w z hz => by
    rw [← P_cinv (piD_idem _) w]
    show (scalarCubeDir G.hM G.hR G.hme G.heM G.hD q).indicator _ z = 0
    rw [h1]
    exact Set.indicator_of_notMem hz _
  have hPJ : P' (G.τ.transportL G.X v) = G.τ.transportL Ω v := by
    funext y
    show (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)).indicator (G.τ.transportL G.X v) y = _
    rw [h3]
    by_cases hy : y ∈ G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [Set.indicator_of_mem hy, G.τ.transportL_map_mem _ (hΩX hx) (hΩX hx), G.τ.transportL_map_mem _ (hΩX hx) hx]
    · rw [Set.indicator_of_notMem hy, G.τ.transportL_nmem _ fun ⟨x, ⟨hxΩ, _⟩, hxy⟩ => hy (hxy ▸ hΩmap x hxΩ)]
  refine ⟨?_, fun z hz => ?_⟩
  · rw [g1, g2, ha]
    show ((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2 •
        cinv P' (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) (G.τ.transportL G.X v) =
      G.τ.transportL G.X (((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2 •
        cinv P (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) v)
    rw [← cinv_P (piD_idem _), hPJ, G.G_map hq v, map_smul,
      G.τ.transportL_eq_X _ fun z hz => hsupp v z hz]
  · by_contra hz'
    apply hz
    rw [g1]
    show ((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2 • cinv P (scalarCubeOp G.hM G.hR G.hme G.heM G.hD U q) v z = 0
    rw [hsupp v z hz', smul_zero]

/-- **`𝒵_□ = ZG_{a,□}𝒬_□` under the transport on `X`.** -/
theorem Z1_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' *
        Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq.2.1 U' *
        Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q) U') (G.τ.transportL G.X g) =
      G.τ.transportL G.X ((Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U *
        Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U *
        Q1op hG G.hM G.hR G.hme G.heM G.hD q U) g) := by
  simp only [mul_apply_eq_comp]
  have ha : (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ = (((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [G.a0_eq]
  obtain ⟨hGa, hGs⟩ := G.Gqa_transport hq (Q1op hG G.hM G.hR G.hme G.heM G.hD q U g)
  rw [G.Q1_transport hG hq g, hGa]
  show (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM' G.hR' G.hme G.heM'
      (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X _) =
    G.τ.transportL G.X ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM G.hR G.hme G.heM
      (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U _)
  rw [ha, G.ZqL_transport hq hρd _ fun z hz => (G.ball_facts hq (G.cb_ball (hGs z hz))).2.2.2.1, map_smul]

/-- **`𝒵'_□ = ZG_{a,□}²𝒬_□` under the transport on `X`.** -/
theorem Z2_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    (Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' *
        Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq.2.1 U' *
        Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq.2.1 U' *
        Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q) U') (G.τ.transportL G.X g) =
      G.τ.transportL G.X ((Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U *
        Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U *
        Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U *
        Q1op hG G.hM G.hR G.hme G.heM G.hD q U) g) := by
  simp only [mul_apply_eq_comp]
  have ha : (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ = (((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ := by
    rw [G.a0_eq]
  obtain ⟨hGa, -⟩ := G.Gqa_transport hq (Q1op hG G.hM G.hR G.hme G.heM G.hD q U g)
  obtain ⟨hGa2, hGs2⟩ := G.Gqa_transport hq (Gqaop G.hM G.hR G.hme G.heM G.hD hq.1 U
    (Q1op hG G.hM G.hR G.hme G.heM G.hD q U g))
  rw [G.Q1_transport hG hq g, hGa, hGa2]
  show (((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM' G.hR' G.hme G.heM'
      (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X _) =
    G.τ.transportL G.X ((((SequenceAverages.a0 G.T : ℝ) : ℂ) ^ 2)⁻¹ • ZqL G.hM G.hR G.hme G.heM
      (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U _)
  rw [ha, G.ZqL_transport hq hρd _ fun z hz => (G.ball_facts hq (G.cb_ball (hGs2 z hz))).2.2.2.1, map_smul]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`eq:walk-locality` for a family of one cube given by `oneCubeT`, with walks of the radius `r ≤ 10`**, from the
identity of its operators at the cubes with `CubeOK`. -/
theorem famTransport_oneCubeTr [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW r : ℕ) (hr : r ≤ RW) (hr10 : r ≤ 10)
    (op : ∀ q : Cube G.T G.hM G.hR, (toDomainsDirichlet _ G.hM G.hR G.hD).InD q →
      Config N (SequenceAverages.N0 G.T) → Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ))
    (op' : ∀ q : Cube G.T' G.hM' G.hR', (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q →
      Config N (SequenceAverages.N0 G.T') → Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ))
    (hop : ∀ (q : Cube G.T G.hM G.hR) (hq1 : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q)
      (hq2 : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q)) (U : Config N (SequenceAverages.N0 G.T))
      (U' : Config N (SequenceAverages.N0 G.T')), G.CubeOK U U' q → ∀ f,
        op' (G.cm q) hq2 U' (G.τ.transportL G.X f) = G.τ.transportL G.X (op q hq1 U f)) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW r hr) (fun q => oneCubeT (hD := G.hD) op q.1) (G.ω1r' RW r hr)
      (fun q => oneCubeT (hD := G.hD') op' q.1) :=
  G.famTransport_oner _ _ 𝔔 RW r hr hr10 _ _ fun q q' hq' Φ Φ' hok f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    unfold oneCubeT
    rw [dite_eq_left_of_eq_true (eq_true q.2), dite_eq_left_of_eq_true (eq_true hc')]
    exact hop q.1 q.2 hc' Φ.U Φ'.U hok f

/-- **`eq:walk-locality` for a family of one cube given by `oneCubeT`**, from the identity of its operators at the cubes
with `CubeOK`. -/
theorem famTransport_oneCubeT [NeZero N] (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ)
    (op : ∀ q : Cube G.T G.hM G.hR, (toDomainsDirichlet _ G.hM G.hR G.hD).InD q →
      Config N (SequenceAverages.N0 G.T) → Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ))
    (op' : ∀ q : Cube G.T' G.hM' G.hR', (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD q →
      Config N (SequenceAverages.N0 G.T') → Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ))
    (hop : ∀ (q : Cube G.T G.hM G.hR) (hq1 : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q)
      (hq2 : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q)) (U : Config N (SequenceAverages.N0 G.T))
      (U' : Config N (SequenceAverages.N0 G.T')), G.CubeOK U U' q → ∀ f,
        op' (G.cm q) hq2 U' (G.τ.transportL G.X f) = G.τ.transportL G.X (op q hq1 U f)) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW) (fun q => oneCubeT (hD := G.hD) op q.1) (G.ω1' RW)
      (fun q => oneCubeT (hD := G.hD') op' q.1) :=
  G.famTransport_oneCubeTr 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) op op' hop

/-- **`eq:walk-locality` for `𝓘_□`, `𝒬_□`, `ℰ_□`** (`lem:scalar-block-inverse-walks`). -/
theorem famTransport_sbiIQE [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
        (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
        (fun q => oneCubeT (hD := G.hD) (fun q _ U => (hCDir (N := N) G.T G.hM G.hR G.hD q *
          blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q * hCDir (N := N) G.T G.hM G.hR G.hD q *
          blockSiteCorner hG G.T (G.T.ef ⁻¹' G.ΩD))) q.1) (G.ω1' RW)
        (fun q => oneCubeT (hD := G.hD') (fun q _ U => (hCDir (N := N) G.T' G.hM' G.hR' G.hD' q *
          blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U q * hCDir (N := N) G.T' G.hM' G.hR' G.hD' q *
          blockSiteCorner hG G.T' (G.T'.ef ⁻¹' G.ΩD'))) q.1) ∧
      FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
        (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
        (fun q => oneCubeT (hD := G.hD) (fun q _ U => Q1op hG G.hM G.hR G.hme G.heM G.hD q U) q.1) (G.ω1' RW)
        (fun q => oneCubeT (hD := G.hD') (fun q _ U => Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' q U) q.1) ∧
      FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
        (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
        (fun q => oneCubeT (hD := G.hD) (fun q _ U => Ecomm hG G.hM G.hR G.hme G.heM G.hD q U) q.1) (G.ω1' RW)
        (fun q => oneCubeT (hD := G.hD') (fun q _ U => Ecomm hG G.hM' G.hR' G.hme G.heM' G.hD' q U) q.1) :=
  ⟨G.famTransport_oneCubeT 𝔔 RW _ _ fun _ _ _ _ _ hok f => G.I_transport hG hok f,
    G.famTransport_oneCubeT 𝔔 RW _ _ fun _ _ _ _ _ hok f => G.Q1_transport hG hok f,
    G.famTransport_oneCubeT 𝔔 RW _ _ fun _ _ _ _ _ hok f => G.E_transport hG hok f⟩

/-- **`eq:walk-locality` for `𝒵_□` and `𝒵'_□`** (`lem:scalar-block-inverse-walks`), with their walks `(□, 2)`, for
`R_d + 2P ≤ ρ_B`. -/
theorem famTransport_sbiZ [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) (hRW : 2 ≤ RW) :
    FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
        (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW 2 hRW)
        (fun q => oneCubeT (hD := G.hD) (fun q hq U =>
          Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq) U *
          Gqaop G.hM G.hR G.hme G.heM G.hD hq U *
          Q1op hG G.hM G.hR G.hme G.heM G.hD q U) q.1) (G.ω1r' RW 2 hRW)
        (fun q => oneCubeT (hD := G.hD') (fun q hq U =>
          Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq) U *
          Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq U *
          Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' q U) q.1) ∧
      FamTransport G.τ G.hk (fun f => G.τ.transportL (N := N) G.X f) (fun f => G.τ.transportL (N := N) G.X f) 𝔔
        (fun ω => ω.X) (fun ω => ω.X) (G.ω1r RW 2 hRW)
        (fun q => oneCubeT (hD := G.hD) (fun q hq U =>
          Zop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq) U *
          Gqaop G.hM G.hR G.hme G.heM G.hD hq U *
          Gqaop G.hM G.hR G.hme G.heM G.hD hq U *
          Q1op hG G.hM G.hR G.hme G.heM G.hD q U) q.1) (G.ω1r' RW 2 hRW)
        (fun q => oneCubeT (hD := G.hD') (fun q hq U =>
          Zop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq) U *
          Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq U *
          Gqaop G.hM' G.hR' G.hme G.heM' G.hD' hq U *
          Q1op hG G.hM' G.hR' G.hme G.heM' G.hD' q U) q.1) :=
  ⟨G.famTransport_oneCubeTr 𝔔 RW 2 hRW (by norm_num) _ _ fun _ _ _ _ _ hok f => G.Z1_transport hG hok (hρd _ hok.2.2.1) f,
    G.famTransport_oneCubeTr 𝔔 RW 2 hRW (by norm_num) _ _ fun _ _ _ _ _ hok f => G.Z2_transport hG hok (hρd _ hok.2.2.1) f⟩

end WGrid

end GridMaps
end CoreLean
