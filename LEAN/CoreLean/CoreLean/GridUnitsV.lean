module

public import CoreLean.DW1
public import CoreLean.GridUnits

@[expose] public section

/-! # The unit `𝒱_□` under grid maps (`lem:local-units`(iii))

`𝒱_□𝔰 = [h_□, Δ(𝐔) + DD^* + Q^*𝖺Q]G_□h_□f_𝔰 - h_□D_𝐔P_□D^*_𝐔G_□h_□f_𝔰`. The operator of the walk sequence is
evaluated at the sites of `□̃⁰` on forms supported in the ball (`WGrid.Asop_pt`, the constraint term through the
symmetry of the pairing of the data), and that of the local sequence on the forms within `R_d` of the centre
(`WGrid.AsopL_transport`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- **The pairing of the data on the bonds of the layers is symmetric.** -/
lemma pairLB_comm [NeZero N] (S : SeqDom) (μ ν : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    SequenceIndex.pairLB S N μ ν = SequenceIndex.pairLB S N ν μ := by
  rw [WalkFamilies.pairLB_apply', WalkFamilies.pairLB_apply']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ntr_mul_comm]

namespace WGrid

variable (G : WGrid)

/-- **The constraint operator of the walk sequence at a site of `□̃⁰`** of a cube with `CubeOK`, on any form. -/
theorem constraintOp_pt [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (aa : ℂ)
    (B : Form1 N (SequenceAverages.N0 G.T)) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ enl q 0) (μ : Fin 4) :
    SequenceAverages.constraintOp G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' aa
        (G.τ.transportF1 G.X B) (G.τ.σ μ) (G.τ.map x) =
      SequenceAverages.constraintOp G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U aa B μ x := by
  have hP := G.hρB3 _ hq.2.2.1
  have hxX : x ∈ G.X := G.near2_X hq fun i => (G.enl0_near hq hx i).trans (by
    have : (0 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by positivity
    omega)
  ext a b
  set w : LBond G.T → ℂ := fun c => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ with hwdef
  set w' : LBond G.T' → ℂ := fun c => aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ with hw'def
  show SequenceAverages.QseqStar G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
      (ConcretePairing.mulW w' (SequenceAverages.Qseq G.T' (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.τ.transportF1 G.X B))) (G.τ.σ μ) (G.τ.map x) a b =
    SequenceAverages.QseqStar G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
      (ConcretePairing.mulW w (SequenceAverages.Qseq G.T (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B)) μ x a b
  rw [WalkFamilies.QseqStar_entry, WalkFamilies.QseqStar_entry, ← G.sgl_transport μ hxX]
  have hsg : ∀ ν y, SFBounds.sgl G.T μ x (Matrix.single b a 1) ν y ≠ 0 → y ∈ enl q 0 := fun ν y hy => by
    by_contra hy'
    apply hy
    simp only [SFBounds.sgl]
    have hne : ¬ (ν = μ ∧ y = x) := fun h => hy' (h.2 ▸ hx)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  rw [G.Qseq_transport hq _ hsg, pairLB_comm,
    G.pairLB_transport hq _ _ _ (fun c hc => G.Qseq_supp hq _ hsg c hc) fun c hc hc0 => ?_, pairLB_comm, G.a0_eq]
  show w' (G.lbMap c hc) • SequenceAverages.Qseq G.T' (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' (G.τ.transportF1 G.X B) (G.lbMap c hc) =
    w c • SequenceAverages.Qseq G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U B c
  rw [G.Q_near hq B c hc hc0.1 hc0.2]
  show (aa * ((((G.lbMap c hc).ac : ℝ) : ℂ) ^ 2)⁻¹) • _ = (aa * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) • _
  rw [G.ac_lbMap]

/-- **`Δ(𝐔) + DD^* + Q^*𝖺Q` of the walk sequence at a site of `□̃⁰`** of a cube with `CubeOK`, on any form. -/
theorem Asop_pt [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (B : Form1 N (SequenceAverages.N0 G.T)) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ enl q 0) (μ : Fin 4) :
    Asop G.T' hG U' (G.τ.transportF1 G.X B) (G.τ.σ μ) (G.τ.map x) = Asop G.T hG U B μ x := by
  have hP := G.hρB3 _ hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hxc := G.enl0_near hq hx
  have hbox := G.box_gen hq hxc (r := ((4 : ℕ) : ℤ)) (by omega)
  have hxX : x ∈ G.X := by have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
  have hA := G.τ.agreeP_of_box hxX hbox (by omega) (by omega)
  have hF : FAgreeP G.τ.σ B (G.τ.transportF1 G.X B) x (G.τ.map x) 2 := fun v hv ρ => by
    have hv4 : ∀ i, |v i| ≤ ((4 : ℕ) : ℤ) := fun i => (hv i).trans (by norm_num)
    rw [← G.τ.map_ofs hxX (hbox v hv4).1 (fun i => by have := hv4 i; omega) (fun i => by have := hv4 i; omega),
      GridMap.transportF1_apply]
    exact G.τ.transportL_map_mem (B ρ) (hbox v hv4).1 (hbox v hv4).1
  show hessOp ((SequenceAverages.a0 G.T' : ℝ) : ℂ) hG U' (G.τ.transportF1 G.X B) (G.τ.σ μ) (G.τ.map x) +
      D0 ((SequenceAverages.a0 G.T' : ℝ) : ℂ) U' (Ds1 ((SequenceAverages.a0 G.T' : ℝ) : ℂ) U'
        (G.τ.transportF1 G.X B)) (G.τ.σ μ) (G.τ.map x) +
      SequenceAverages.constraintOp G.T' (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U'
        ((1 : ℝ) : ℂ) (G.τ.transportF1 G.X B) (G.τ.σ μ) (G.τ.map x) =
    hessOp ((SequenceAverages.a0 G.T : ℝ) : ℂ) hG U B μ x +
      D0 ((SequenceAverages.a0 G.T : ℝ) : ℂ) U (Ds1 ((SequenceAverages.a0 G.T : ℝ) : ℂ) U B) μ x +
      SequenceAverages.constraintOp G.T (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
        ((1 : ℝ) : ℂ) B μ x
  rw [G.a0_eq, hessOp_agreeP _ hG hA hF μ (by omega) (by omega), D0Ds1_agreeP _ (hA.mono (by norm_num)) hF μ,
    G.constraintOp_pt hq _ B hx μ]

end WGrid

namespace WGrid

variable (G : WGrid)

lemma transportF1_sub (A B : Form1 N (SequenceAverages.N0 G.T)) :
    G.τ.transportF1 G.X (A - B) = G.τ.transportF1 G.X A - G.τ.transportF1 G.X B := by
  funext μ
  exact map_sub (G.τ.transportL G.X) (A _) (B _)

/-- **`Δ(𝐔) + DD^* + Q^*𝖺Q` of the local sequences commutes with the transport on `X`** on the `1`-forms within
`R_d` of the centre of a cube with `CubeOK`. -/
theorem AsopL_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (B : Form1 N (SequenceAverages.N0 G.T)) (hB : ∀ μ x, B μ x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x) :
    Asop (G.DL' q (G.hjT' hq)).toSeqDom hG U' (G.τ.transportF1 G.X B) =
      G.τ.transportF1 G.X (Asop (G.DL q (G.hjT hq)).toSeqDom hG U B) := by
  have hP12 := G.P_ge_12 q.1
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have ha0 : ((SequenceAverages.a0 (G.DL' q (G.hjT' hq)).toSeqDom : ℝ) : ℂ) =
      ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) := G.a0_eq
  set a : ℂ := ((SequenceAverages.a0 (G.DL q (G.hjT hq)).toSeqDom : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne'
  have e1 := G.hessOp_transport hG a ha hq (G.Rd q.1 : ℤ) hRd0 (by omega) (by omega) (by omega) B
    (fun ρ y hy => hB ρ y hy)
  have e2 := G.D0Ds1_transport a hq (G.Rd q.1 : ℤ) hRd0 (by omega) (by omega) (by omega) B (fun ρ y hy => hB ρ y hy)
  have e3 := G.constraintOpL_transport hq hρd ((1 : ℝ) : ℂ) B hB
  have hsplit : ∀ (S : SeqDom) (U₀ : Config N (SequenceAverages.N0 S)) (B₀ : Form1 N (SequenceAverages.N0 S)),
      Asop S hG U₀ B₀ = hessOp ((SequenceAverages.a0 S : ℝ) : ℂ) hG U₀ B₀ +
        D0 ((SequenceAverages.a0 S : ℝ) : ℂ) U₀ (Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) U₀ B₀) +
        SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U₀
          ((1 : ℝ) : ℂ) B₀ := fun _ _ _ => rfl
  refine (hsplit (G.DL' q (G.hjT' hq)).toSeqDom U' (G.τ.transportF1 G.X B)).trans ?_
  refine Eq.trans ?_ (congrArg (G.τ.transportF1 G.X) (hsplit (G.DL q (G.hjT hq)).toSeqDom U B)).symm
  refine Eq.trans ?_ ((G.transportF1_add _ _).trans
    (congrArg (· + G.τ.transportF1 G.X (SequenceAverages.constraintOp (G.DL q (G.hjT hq)).toSeqDom (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U ((1 : ℝ) : ℂ) B)) (G.transportF1_add _ _))).symm
  rw [ha0]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3

/-- The neighbours of the sites of `□̃⁰` lie in the ball of `G_□`. -/
lemma enl0_step_ball {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0)
    (μ : Fin 4) :
    z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) ∧
      z + unit (SequenceAverages.N0 G.T) μ ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q
        ((G.DL q (G.hjT hq)).ρ 0) := by
  refine ⟨enl_zero_subset_ballC G.hme G.heM q (G.hjT hq) hz, ?_⟩
  have hz' : dist (G.T.ef z) (cubeC G.hM G.hR (q := q)) ≤ (((0 : ℕ) : ℝ) + 1) * sM G.T q.1 := hz
  have h1 := WalkFamilies.dist_ef_add_unit z μ
  have h2 := dist_triangle (G.T.ef (z + unit _ μ)) (G.T.ef z) (cubeC G.hM G.hR (q := q))
  have h12 := WalkFamilies.a0_le_sM (S := G.T) q.1 G.hM
  have ha0 := SequenceAverages.a0_pos G.T
  have hsp : ∀ l, 0 ≤ sp G.T.L G.T.k l := fun l => (sp_pos (k := G.T.k) G.T.Lpos l).le
  have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
  have hsM := sM_pos (S := G.T) q.1
  have h0 : (0 : ℝ) ≤ 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l := by positivity
  show dist (G.T.ef (z + unit _ μ)) (cubeC G.hM G.hR (q := q)) ≤
    (5 + ((0 : ℕ) : ℝ)) * sM G.T q.1 + 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l
  push_cast at hz' h0 ⊢
  linarith

/-- **`D_𝐔P_□D^*_𝐔` of a cube with `CubeOK`** is `Δ(𝐔) + DD^* + Q^*𝖺Q` minus `Δ_{𝖺,D}` of its local sequence. -/
lemma projPart_eq [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) :
    vectorCubeProjectionPart G.hM G.hR G.hme G.heM G.hD hG U q =
        id (α := Module.End ℂ (Form1 N (SequenceAverages.N0 G.T))) (Asop (G.DL q (G.hjT hq)).toSeqDom hG U) -
          vectorCubeOp G.hM G.hR G.hme G.heM G.hD hG U q ∧
      vectorCubeProjectionPart G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
        id (α := Module.End ℂ (Form1 N (SequenceAverages.N0 G.T'))) (Asop (G.DL' q (G.hjT' hq)).toSeqDom hG U') -
          vectorCubeOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) := by
  constructor
  · unfold vectorCubeProjectionPart
    refine (ite_eq_left_of_eq_true _ _ (eq_true hq.1)).trans ?_
    unfold vectorCubeBase
    exact congrArg (fun A : Module.End ℂ (Form1 N (SequenceAverages.N0 G.T)) =>
      A - vectorCubeOp G.hM G.hR G.hme G.heM G.hD hG U q) (dite_eq_left_of_eq_true (eq_true hq.1))
  · unfold vectorCubeProjectionPart
    refine (ite_eq_left_of_eq_true _ _ (eq_true hq.2.1)).trans ?_
    unfold vectorCubeBase
    exact congrArg (fun A : Module.End ℂ (Form1 N (SequenceAverages.N0 G.T')) =>
      A - vectorCubeOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)) (dite_eq_left_of_eq_true (eq_true hq.2.1))

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The values of `G_□`**: supported in the ball, fixed by `π_Ω`, within `R_d` of the centre, and their transports on
the ball and on `X` agree. -/
lemma vcg_props [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Form1 N (SequenceAverages.N0 G.T)) :
    SequenceOperators.piF1 hG (G.cb q ((G.DL q (G.hjT hq)).ρ 0))
        (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g) = vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g ∧
      G.τ.transportF1L (G.cb q ((G.DL q (G.hjT hq)).ρ 0))
          (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g) =
        G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g) ∧
      ∀ ν x, vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g ν x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x := by
  obtain ⟨h1, -, -, -⟩ := G.dir_op_eq hq
  refine ⟨?_, ?_, fun ν x hx => ?_⟩
  · unfold vectorCubeGreen
    rw [h1]
    exact P_cinv (SequenceOperators.piF1_idem hG _) g
  · funext ν
    exact G.τ.transportL_eq_X _ fun z hz => G.vectorCubeGreen_supp hG hq g _ hz
  · by_contra hfar
    apply hx
    refine G.vectorCubeGreen_supp hG hq g ν fun hxΩ => hfar ?_
    exact (G.ball_facts hq (G.cb_ball hxΩ)).2.2.2.1

/-- **`D_𝐔P_□D^*_𝐔` at a bond of `Ω_D` with its first end in `□̃⁰`**, on the values of `G_□`. -/
lemma projPart_pt [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (g : Form1 N (SequenceAverages.N0 G.T)) {z : Site (SequenceAverages.N0 G.T)} (hz : z ∈ enl q 0) (ν : Fin 4)
    (hzD : z ∈ G.T.ef ⁻¹' G.ΩD) (hzeD : z + unit (SequenceAverages.N0 G.T) ν ∈ G.T.ef ⁻¹' G.ΩD) :
    vectorCubeProjectionPart G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g)) (G.τ.σ ν) (G.τ.map z) =
      vectorCubeProjectionPart G.hM G.hR G.hme G.heM G.hD hG U q
        (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g) ν z := by
  obtain ⟨hpi, hJΩ, hnear⟩ := G.vcg_props hG hq g
  obtain ⟨pp, pp'⟩ := G.projPart_eq hG hq
  obtain ⟨o1, o2⟩ := G.vectorCubeOp_eq hG hq
  have hzΩ : z ∈ G.cb q ((G.DL q (G.hjT hq)).ρ 0) := ⟨hzD, (G.enl0_step_ball hq hz ν).1⟩
  have hzeΩ : z + unit (SequenceAverages.N0 G.T) ν ∈ G.cb q ((G.DL q (G.hjT hq)).ρ 0) :=
    ⟨hzeD, (G.enl0_step_ball hq hz ν).2⟩
  obtain ⟨hΩX, -, -⟩ := G.cb_map hq (G.hjT hq)
  have hzX := hΩX hzΩ
  set u := vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q g with hudef
  rw [pp, pp']
  show Asop (G.DL' q (G.hjT' hq)).toSeqDom hG U' (G.τ.transportF1 G.X u) (G.τ.σ ν) (G.τ.map z) -
      vectorCubeOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X u) (G.τ.σ ν) (G.τ.map z) =
    Asop (G.DL q (G.hjT hq)).toSeqDom hG U u ν z - vectorCubeOp G.hM G.hR G.hme G.heM G.hD hG U q u ν z
  have eA : Asop (G.DL' q (G.hjT' hq)).toSeqDom hG U' (G.τ.transportF1 G.X u) (G.τ.σ ν) (G.τ.map z) =
      Asop (G.DL q (G.hjT hq)).toSeqDom hG U u ν z :=
    (congrFun (congrFun (G.AsopL_transport hG hq hρd u hnear) (G.τ.σ ν)) (G.τ.map z)).trans
      ((congrFun (GridMap.transportF1_apply G.τ G.X _ ν) (G.τ.map z)).trans (G.τ.transportL_map_mem _ hzX hzX))
  have eD : vectorCubeOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportF1 G.X u) (G.τ.σ ν) (G.τ.map z) =
      vectorCubeOp G.hM G.hR G.hme G.heM G.hD hG U q u ν z := by
    rw [o1, o2]
    have hJ : G.τ.transportF1 G.X u = G.τ.transportF1L
        (G.cb q ((G.DL q (G.hjT hq)).ρ 0))
        (SequenceOperators.piF1 hG (G.cb q ((G.DL q (G.hjT hq)).ρ 0)) u) := by
      rw [hpi]; exact hJΩ.symm
    refine (congrArg (fun B => SFBounds.DeltaAD (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
      (G.cb' (G.cm q) ((G.DL q (G.hjT hq)).ρ 0))
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL' q (G.hjT' hq)).toSeqDom).ne') B (G.τ.σ ν) (G.τ.map z))
        hJ).trans ((G.deltaAD_pt hG hq hρd hzΩ u ν hzeΩ).trans ?_)
    exact congrArg (fun B => SFBounds.DeltaAD (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      (G.cb q ((G.DL q (G.hjT hq)).ρ 0))
      (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos (G.DL q (G.hjT hq)).toSeqDom).ne') B ν z) hpi
  rw [eA, eD]

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`G_□h_□f_𝔰` under the transports**: the source on `X`, the field on `X`. -/
lemma inner_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (s : Form2 N (SequenceAverages.N0 G.T) × ((Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) ×
      Form1 N (SequenceAverages.N0 G.T))) :
    vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (fSource U' (G.τ.transportSrc G.X s))) =
      G.τ.transportF1 G.X (vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG U q
        (HL (hWDir _ G.hM G.hR G.hD q) (fSource U s))) := by
  obtain ⟨hs, hs'⟩ := G.hsuppX hq
  have hP12 := G.P_ge_12 q.1
  have h3 := G.hρB3 _ hq.2.2.1
  have hin : HL (hWDir _ G.hM' G.hR' G.hD' (G.cm q)) (fSource U' (G.τ.transportSrc G.X s)) =
      G.τ.transportF1 G.X (HL (hWDir _ G.hM G.hR G.hD q) (fSource U s)) := by
    funext ν'
    obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
    rw [GridMap.transportF1_apply]
    refine mul_transport' G.τ _ _ (fun z hz => ⟨hs z hz, hs z hz⟩) hs' (fun z hz h1 => G.hmapH hq z hz h1)
      (fSource U s ν) (fSource U' (G.τ.transportSrc G.X s) (G.τ.σ ν)) fun z hzX hz => ?_
    have hzc := G.enl0_near hq (hWDir_ne_enl G.hD q hz)
    exact G.fSource_pt s hzX (G.box_gen hq hzc (r := ((2 : ℕ) : ℤ)) (by omega)) ν
  set w := HL (hWDir _ G.hM G.hR G.hD q) (fSource U s) with hwdef
  rw [hin, G.vectorCubeGreen_X hG hq hρd w]

/-- The bonds of the Dirichlet domains correspond at the sites of `X`. -/
lemma bondsOf_iff {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) (ν : Fin 4) :
    G.τ.map x ∈ SequenceOperators.bondsOf (G.T'.ef ⁻¹' G.ΩD') (G.τ.σ ν) ↔
      x ∈ SequenceOperators.bondsOf (G.T.ef ⁻¹' G.ΩD) ν :=
  and_congr (G.hDcorr x hx) (G.hDstep x hx ν)

/-- **The restriction to the bonds of the Dirichlet domain under the transport on `X`.** -/
lemma restrictBondsL_transport (A : Form1 N (SequenceAverages.N0 G.T)) :
    restrictBondsL (G.T'.ef ⁻¹' G.ΩD') (G.τ.transportF1 G.X A) =
      G.τ.transportF1 G.X (restrictBondsL (G.T.ef ⁻¹' G.ΩD) A) := by
  funext ν' y
  obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
  rw [GridMap.transportF1_apply]
  show (SequenceOperators.bondsOf (G.T'.ef ⁻¹' G.ΩD') (G.τ.σ ν)).indicator (G.τ.transportF1 G.X A (G.τ.σ ν)) y =
    G.τ.transportL G.X ((SequenceOperators.bondsOf (G.T.ef ⁻¹' G.ΩD) ν).indicator (A ν)) y
  rw [GridMap.transportF1_apply]
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hx, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hx hx]
    by_cases hb : x ∈ SequenceOperators.bondsOf (G.T.ef ⁻¹' G.ΩD) ν
    · rw [Set.indicator_of_mem ((G.bondsOf_iff hx ν).2 hb), Set.indicator_of_mem hb, G.τ.transportL_map_mem _ hx hx]
    · rw [Set.indicator_of_notMem fun h => hb ((G.bondsOf_iff hx ν).1 h), Set.indicator_of_notMem hb]
  · rw [G.τ.transportL_nmem _ hy]
    by_cases hb : y ∈ SequenceOperators.bondsOf (G.T'.ef ⁻¹' G.ΩD') (G.τ.σ ν)
    · rw [Set.indicator_of_mem hb, G.τ.transportL_nmem _ hy]
    · rw [Set.indicator_of_notMem hb]

/-- The restriction to the bonds of a set commutes with the multiplications by functions of the first end. -/
lemma restrictBondsL_HL {S : SeqDom} (D : Set (Site (SequenceAverages.N0 S))) (h : Site (SequenceAverages.N0 S) → ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) : restrictBondsL D (HL h A) = HL h (restrictBondsL D A) := by
  funext ν y
  show (SequenceOperators.bondsOf D ν).indicator (fun z => ((h z : ℝ) : ℂ) • A ν z) y =
    ((h y : ℝ) : ℂ) • (SequenceOperators.bondsOf D ν).indicator (A ν) y
  by_cases hb : y ∈ SequenceOperators.bondsOf D ν
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, smul_zero]

/-- **`eq:walk-locality` for `𝒱_□ = K(h_□)G_□h_□f_𝔰 - h_□D_𝐔P_□D^*_𝐔G_□h_□f_𝔰`** (`lem:local-units`(iii)), for
`R_d + 2P ≤ ρ_B`. -/
theorem famTransport_luV [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) (G.τ.transportF1 (N := N) G.X) 𝔔
      (fun ω => ω.X) (fun ω => ω.X) (G.ω1 RW)
      (fun q Φ => LinearMap.toContinuousLinearMap (unitV (hD := G.hD) G.hme G.heM hG q.1 Φ.U))
      (G.ω1' RW)
      (fun q Φ => LinearMap.toContinuousLinearMap (unitV (hD := G.hD') G.hme G.heM' hG q.1 Φ.U)) :=
  G.famTransport_one _ _ 𝔔 RW _ _ fun q q' hq' Φ Φ' hok s => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    simp only [LinearMap.coe_toContinuousLinearMap']
    obtain ⟨hs, hs'⟩ := G.hsuppX hok
    set u := vectorCubeGreen G.hM G.hR G.hme G.heM G.hD hG Φ.U q.1
      (HL (hWDir _ G.hM G.hR G.hD q.1) (fSource Φ.U s)) with hudef
    have hin := G.inner_transport hG hok (hρd _ hok.2.2.1) s
    set h := hWDir _ G.hM G.hR G.hD q.1 with hhdef
    set h' := hWDir _ G.hM' G.hR' G.hD' (G.cm q.1) with hh'def
    show restrictBondsL (G.T'.ef ⁻¹' G.ΩD')
        ((((HL h' * Asop G.T' hG Φ'.U - Asop G.T' hG Φ'.U * HL h') -
          HL h' * vectorCubeProjectionPart G.hM' G.hR' G.hme G.heM' G.hD' hG Φ'.U (G.cm q.1) :
            Module.End ℂ (Form1 N (SequenceAverages.N0 G.T'))))
          (vectorCubeGreen G.hM' G.hR' G.hme G.heM' G.hD' hG Φ'.U (G.cm q.1)
            (HL h' (fSource Φ'.U (G.τ.transportSrc G.X s))))) =
      G.τ.transportF1 G.X (restrictBondsL (G.T.ef ⁻¹' G.ΩD)
        ((((HL h * Asop G.T hG Φ.U - Asop G.T hG Φ.U * HL h) -
          HL h * vectorCubeProjectionPart G.hM G.hR G.hme G.heM G.hD hG Φ.U q.1 :
            Module.End ℂ (Form1 N (SequenceAverages.N0 G.T)))) u))
    rw [← G.restrictBondsL_transport]
    rw [hin]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp]
    rw [G.transportF1_sub, G.transportF1_sub, map_sub, map_sub, map_sub, map_sub]
    have hsupp : ∀ z, h z ≠ 0 → z ∈ G.X ∧ z ∈ G.X := fun z hz => ⟨hs z hz, hs z hz⟩
    have e1 : HL h' (Asop G.T' hG Φ'.U (G.τ.transportF1 G.X u)) =
        G.τ.transportF1 G.X (HL h (Asop G.T hG Φ.U u)) := by
      funext ν'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      rw [GridMap.transportF1_apply]
      exact mul_transport' G.τ _ _ hsupp hs' (fun z hz h1 => G.hmapH hok z hz h1) _ _
        fun z hzX hz => G.Asop_pt hG hok u (hWDir_ne_enl G.hD q.1 hz) ν
    have e2 : Asop G.T' hG Φ'.U (HL h' (G.τ.transportF1 G.X u)) =
        G.τ.transportF1 G.X (Asop G.T hG Φ.U (HL h u)) := by
      rw [G.HL_transport hok u]
      refine G.Asop_transport hG hok _ fun μ x hx => hWDir_ne_enl G.hD q.1 fun h0 => hx ?_
      show ((h x : ℝ) : ℂ) • u μ x = 0
      rw [show h x = 0 from h0]; simp
    have e3 : restrictBondsL (G.T'.ef ⁻¹' G.ΩD') (HL h' (vectorCubeProjectionPart G.hM' G.hR' G.hme G.heM' G.hD' hG Φ'.U
        (G.cm q.1) (G.τ.transportF1 G.X u))) = restrictBondsL (G.T'.ef ⁻¹' G.ΩD')
        (G.τ.transportF1 G.X (HL h (vectorCubeProjectionPart G.hM G.hR G.hme G.heM G.hD hG Φ.U q.1 u))) := by
      rw [G.restrictBondsL_transport, restrictBondsL_HL, restrictBondsL_HL]
      funext ν'
      obtain ⟨ν, rfl⟩ := G.τ.σ.surjective ν'
      rw [GridMap.transportF1_apply]
      refine mul_transport' G.τ _ _ hsupp hs' (fun z hz h1 => G.hmapH hok z hz h1) _ _ fun z hzX hz => ?_
      show (SequenceOperators.bondsOf (G.T'.ef ⁻¹' G.ΩD') (G.τ.σ ν)).indicator _ (G.τ.map z) =
        (SequenceOperators.bondsOf (G.T.ef ⁻¹' G.ΩD) ν).indicator _ z
      by_cases hb : z ∈ SequenceOperators.bondsOf (G.T.ef ⁻¹' G.ΩD) ν
      · rw [Set.indicator_of_mem ((G.bondsOf_iff hzX ν).2 hb), Set.indicator_of_mem hb]
        exact G.projPart_pt hG hok (hρd _ hok.2.2.1) _ (hWDir_ne_enl G.hD q.1 hz) ν hb.1 hb.2
      · rw [Set.indicator_of_notMem fun h => hb ((G.bondsOf_iff hzX ν).1 h), Set.indicator_of_notMem hb]
    rw [e1, e2, e3]

end WGrid

end GridMaps
end CoreLean
