import CoreLean.GridSBI

/-! # The one-cube operators of `lem:scalar-block-inverse-walks` under grid maps

`E = Π̃_𝐁` of the walk sequence at the sites near a cube with `CubeOK` (`WGrid.corner_pt`, `WGrid.corner_transport`),
the cut-off `χ_□` (`WGrid.chi_transport`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex

variable {N : ℕ}

/-- The points of `𝐁` with their blocks in the torus are the fixed points of `bc`. -/
lemma mem_BD_univ_iff (S : SeqDom) (y : Site (SequenceAverages.N0 S)) :
    y ∈ SFBounds.BD S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) ↔ bc S.toDomSeq y = y := by
  rw [mem_BD_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => trivial⟩⟩

namespace WGrid

variable (G : WGrid)

/-- **`E = Π̃_𝐁` of the walk sequence at the sites within `R_d` of the centre** of a cube with `CubeOK`. -/
lemma corner_pt [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) {x : Site (SequenceAverages.N0 G.T)}
    (hx : G.NearC q (G.Rd q.1 : ℤ) x) :
    blockSiteCorner hG G.T' (G.T'.ef ⁻¹' Set.univ) (G.τ.transportL G.X f) (G.τ.map x) =
      blockSiteCorner hG G.T (G.T.ef ⁻¹' Set.univ) f x := by
  classical
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hqn := hq.2.2.1
  have hρB := G.hρB _ hqn
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hR0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have hR0' : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hbox := G.box_of_near hq hx
  have hxX : x ∈ G.X := by have := (hbox 0 (fun i => by simp)).1; rwa [ofs_zero] at this
  have hsc : G.T'.toDomSeq.sc (G.τ.map x) = G.T.toDomSeq.sc x := G.sc_X hxX
  have hscq : G.T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := G.sc_near_le hq fun i => (hx i).trans (by omega)
  obtain ⟨hbX, hbc, -, -⟩ := G.τ.block_agree G.hk G.hL U U' hxX hsc
    (by show _ ≤ G.mw + G.n + 1; exact hscq.trans (by omega)) (G.R q.1) hbox (G.hRR _ hqn _ hscq) (by omega) (by omega)
  have hiff : bc G.T'.toDomSeq (G.τ.map x) = G.τ.map x ↔ bc G.T.toDomSeq x = x :=
    ⟨fun h => G.τ.injOn hbX hxX (hbc.symm.trans h), fun h => hbc.trans (congrArg G.τ.map h)⟩
  rw [blockSiteCorner_apply, blockSiteCorner_apply, G.τ.transportL_map_mem f hxX hxX]
  by_cases hb : bc G.T.toDomSeq x = x
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_BD_univ_iff G.T x).2 hb)),
      ite_eq_left_of_eq_true _ _ (eq_true ((mem_BD_univ_iff G.T' _).2 (hiff.2 hb)))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hb ((mem_BD_univ_iff G.T x).1 h)),
      ite_eq_right_of_eq_false _ _ (eq_false fun h => hb (hiff.1 ((mem_BD_univ_iff G.T' _).1 h)))]

/-- **`E` of the walk sequence commutes with the transport on `X`** on the functions supported within `R_d` of the centre
of a cube with `CubeOK`. -/
lemma corner_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ x, f x ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) x) :
    blockSiteCorner hG G.T' (G.T'.ef ⁻¹' Set.univ) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (blockSiteCorner hG G.T (G.T.ef ⁻¹' Set.univ) f) := by
  classical
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  funext y
  by_cases hy : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y
  · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy
    rw [G.τ.transportL_map_mem _ hxX hxX]
    by_cases hfx : f x = 0
    · rw [blockSiteCorner_apply, blockSiteCorner_apply, G.τ.transportL_map_mem f hxX hxX, hfx, hp0, ite_self,
        ite_self]
    · exact G.corner_pt hG hq f (hf x hfx)
  · rw [G.τ.transportL_nmem _ hy, blockSiteCorner_apply, G.τ.transportL_nmem f hy, hp0, ite_self]

/-- **The cut-off `χ_□` under the transport on `X`.** -/
lemma chi_transport {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hmulL (chiC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (hmulL (chiC G.hM G.hR (q := q)) f) := by
  obtain ⟨hΩX, -, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hqn := hq.2.2.1
  have href := hq.2.2.2.1
  have hci := hq.2.2.2.2.1
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  -- `2Ma_j` lies inside the ball of the radius `ρ₀`
  have hin : ∀ {d : ℝ}, d ≤ 2 * sM G.T q.1 → d ≤ (G.DL q (G.hjT hq)).ρ 0 := fun {d} hd => by
    have hsp : ∀ l, 0 ≤ sp G.T.L G.T.k l := fun l => (sp_pos (k := G.T.k) G.T.Lpos l).le
    have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
    have hsM := sM_pos (S := G.T) q.1
    have h0 : (0 : ℝ) ≤ 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l := by positivity
    show d ≤ (5 + ((0 : ℕ) : ℝ)) * sM G.T q.1 + 2 * ((G.T.L ^ G.e : ℕ) : ℝ) *
      ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l
    push_cast at h0 ⊢
    linarith
  refine mul_transport G.τ _ _ (fun z hz => ?_) (fun y hy => ?_) (fun z hz h1 => ?_) f
  · have hzΩ : z ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := by
      by_contra hfar
      apply hz
      unfold chiC
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hfar (hin h))
    exact ⟨hΩX hzΩ, hΩX hzΩ, hΩX hzΩ⟩
  · have hyΩ : y ∈ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) := by
      by_contra hfar
      apply hy
      unfold chiC
      refine ite_eq_right_of_eq_false _ _ (eq_false fun h => hfar ?_)
      rw [hsM'] at h
      exact hin h
    obtain ⟨x, hx, rfl⟩ := hΩ' y hyΩ
    exact ⟨x, hΩX hx, rfl⟩
  · have hd := G.τ.dist_cubeC_map (hM' := G.hM') (hR' := G.hR') G.hk G.hL rfl q (by omega) href hci hz
    unfold chiC
    rw [hd, hsM']

end WGrid

/-- **`ΠQG'²Q^*Π` under an intertwining map.** -/
lemma blockK_transport_gen {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (J : V →ₗ[ℂ] V') {PB Gp Qs Q : Module.End ℂ V} {PB' Gp' Qs' Q' : Module.End ℂ V'}
    (hPB : ∀ v, PB (PB v) = PB v) (hJP : ∀ v, J (PB v) = PB' (J v)) (hG : ∀ g, J (Gp g) = Gp' (J g))
    (hQ : ∀ g, J (PB (Q (Gp g))) = PB' (Q' (J (Gp g)))) (hQs : ∀ v, PB v = v → J (Qs v) = Qs' (J v)) (g : V) :
    J (PB (Q (Gp (Gp (Qs (PB g)))))) = PB' (Q' (Gp' (Gp' (Qs' (PB' (J g)))))) := by
  rw [hQ, hG, hG, hQs _ (hPB g), hJP]

namespace WGrid

variable (G : WGrid)

/-- **The local block operator `X_□` of a cube with `CubeOK` under the transport on its ball.** -/
theorem localOp_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0))
        (blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q g) =
      blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
        (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g) := by
  obtain ⟨h1, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  obtain ⟨hfac, hRN, hRN', hGp⟩ := G.loc_ingr hG hq
  have e1 : blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q =
      blockSiteOp hG (G.DL q (G.hjT hq)).toSeqDom
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) U := by
    unfold blockDirichletLocalOp
    exact (dite_eq_left_of_eq_true (eq_true hq.1)).trans
      (congrArg (fun Ω => blockSiteOp hG (G.DL q (G.hjT hq)).toSeqDom Ω U) h1)
  have e2 : blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) =
      blockSiteOp hG (G.DL' q (G.hjT' hq)).toSeqDom
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)) U' := by
    unfold blockDirichletLocalOp
    exact (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans
      (congrArg (fun Ω => blockSiteOp hG (G.DL' q (G.hjT' hq)).toSeqDom Ω U') h3)
  rw [e1, e2]
  exact blockK_transport_gen (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (PB := PBs (G.DL q (G.hjT hq)).toSeqDom hG
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (Gp := SequenceOperators.Gp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (Qs := Qsd (G.DL q (G.hjT hq)).toSeqDom U) (Q := Qd (G.DL q (G.hjT hq)).toSeqDom U)
    (PB' := PBs (G.DL' q (G.hjT' hq)).toSeqDom hG
      (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)))
    (Gp' := SequenceOperators.Gp (G.DL' q (G.hjT' hq)).toSeqDom hG (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U' 1
      (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)))
    (Qs' := Qsd (G.DL' q (G.hjT' hq)).toSeqDom U') (Q' := Qd (G.DL' q (G.hjT' hq)).toSeqDom U')
    (PBs_idem (G.DL q (G.hjT hq)).toSeqDom hG
      (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)))
    (PBs_transport hG G.τ (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) hΩX hΩmap hΩ'
      (fun y hy => G.inBD_iff hq hy)) hGp
    (fun g' => PBQd_transport hG G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' hΩX hΩmap hΩ'
      (fun y hy => G.inBD_iff hq hy) (G.R q.1) hfac hRN hRN' _
      (fun z hz => Gp_supp (G.DL q (G.hjT hq)).toSeqDom hG (fun _ => True)
        (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) g' hz))
    (fun v hv => Qsd_transport_PB hG G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' hΩX hΩmap hΩ'
      (fun y hy => G.inBD_iff hq hy) (G.R q.1) hfac hRN hRN' v hv) g

end WGrid

/-- **The radius of the averages at a level**: `radW_j ≤ 7L^j`, `L = 2h + 1`, `h ≥ 1`. -/
lemma radW_le (hh : ℕ) (hh1 : 1 ≤ hh) (j : ℕ) : radW hh j ≤ 7 * (2 * hh + 1) ^ j := by
  unfold radW
  refine Finset.sup_le fun l hl => ?_
  have hlj : l < j := Finset.mem_range.1 hl
  refine (radL_le hh hh1 l _).trans ?_
  have hsplit : (2 * hh + 1) ^ j = (2 * hh + 1) ^ l * (2 * hh + 1) ^ (j - l) := by
    rw [← pow_add]; congr 1; omega
  have hge : (2 * hh + 1) ^ l * (2 * hh + 1) ≤ (2 * hh + 1) ^ j := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (2 * hh + 1) ^ l * ((2 * hh + 1) ^ (j - l) + 4 * hh + 1 + 7 * hh + 2) =
      (2 * hh + 1) ^ j + (2 * hh + 1) ^ l * (11 * hh + 3) := by rw [hsplit]; ring
  rw [h1]
  have h2 : (2 * hh + 1) ^ l * (11 * hh + 3) ≤ 6 * ((2 * hh + 1) ^ l * (2 * hh + 1)) := by
    have : 11 * hh + 3 ≤ 6 * (2 * hh + 1) := by omega
    nlinarith [Nat.zero_le ((2 * hh + 1) ^ l)]
  omega

namespace WGrid

variable (G : WGrid)

/-- **The radius of `Δ` at the level `n` is at most `P`**: `2h_n + radW_n + 1 ≤ 8L^n ≤ L^{m_w+n}`. -/
lemma radn_le_P :
    2 * (half G.T.L G.n : ℤ) + (radW (SequenceAverages.hS G.T) G.n : ℤ) + 1 ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
  have hh1 := G.hS_pos
  have hL := SequenceAverages.L_eq G.T
  have hLT : G.T.L = G.S.L := rfl
  have h1 := radW_le _ hh1 G.n
  rw [← hL, hLT] at h1
  have hodd : 2 * half G.T.L G.n + 1 = G.T.L ^ G.n := two_half_add_one G.T.L_odd _
  rw [hLT] at hodd
  have hM : 12 ≤ G.S.L ^ G.mw := G.hM
  have hP : G.S.L ^ (G.mw + G.n) = G.S.L ^ G.mw * G.S.L ^ G.n := pow_add _ _ _
  have h8 : 8 * G.S.L ^ G.n ≤ G.S.L ^ (G.mw + G.n) := by rw [hP]; nlinarith [Nat.zero_le (G.S.L ^ G.n)]
  have : 2 * half G.T.L G.n + radW (SequenceAverages.hS G.T) G.n + 1 ≤ G.S.L ^ (G.mw + G.n) := by
    rw [hLT]; omega
  exact_mod_cast this

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **The radius of `Δ` at the scales up to `j + 1` is at most `L^{m_w+j}`**: `2h_s + radW_s + 1 ≤ 8L^{j+1}`, and
`L^{m_w-1} ≥ 8` (`m_w ≥ 4`). -/
lemma rad_le_Pq {j s : ℕ} (hs : s ≤ j + 1) :
    2 * (half G.T.L s : ℤ) + (radW (SequenceAverages.hS G.T) s : ℤ) + 1 ≤ ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) := by
  have hh1 := G.hS_pos
  have hL := SequenceAverages.L_eq G.T
  have hLT : G.T.L = G.S.L := rfl
  have h1 := radW_le _ hh1 s
  rw [← hL, hLT] at h1
  have hodd : 2 * half G.T.L s + 1 = G.T.L ^ s := two_half_add_one G.T.L_odd _
  rw [hLT] at hodd
  have hm4 := G.hmw4
  have hL3 := G.S.three_le_L
  have hsj : G.S.L ^ s ≤ G.S.L ^ (j + 1) := Nat.pow_le_pow_right G.S.Lpos hs
  have h8 : 8 * G.S.L ^ (j + 1) ≤ G.S.L ^ (G.mw + j) := by
    have e : G.S.L ^ (G.mw + j) = G.S.L ^ (G.mw - 1) * G.S.L ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have : 8 ≤ G.S.L ^ (G.mw - 1) :=
      calc 8 ≤ 3 ^ 2 := by norm_num
        _ ≤ G.S.L ^ 2 := Nat.pow_le_pow_left hL3 2
        _ ≤ G.S.L ^ (G.mw - 1) := Nat.pow_le_pow_right G.S.Lpos (by omega)
    exact Nat.mul_le_mul_right _ this
  have : 2 * half G.T.L s + radW (SequenceAverages.hS G.T) s + 1 ≤ G.S.L ^ (G.mw + j) := by
    rw [hLT]; omega
  exact_mod_cast this

end WGrid

/-- **The scales of the walk sequence are at most `n`.** -/
theorem sc_walkSeq_le (S : SeqDom) {n : ℕ} (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))) :
    (walkSeq S n mw hmw hC).toDomSeq.sc x ≤ n := by
  classical
  by_contra h
  push Not at h
  have hne : (walkSeq S n mw hmw hC).toDomSeq.sc x ≠ 0 := by omega
  have hP := Nat.findGreatest_of_ne_zero (P := fun m => (walkSeq S n mw hmw hC).ef x ∈
    (walkSeq S n mw hmw hC).Ω m) rfl hne
  have h2 : (walkSeq S n mw hmw hC).ef x ∈ (if (walkSeq S n mw hmw hC).toDomSeq.sc x ≤ n then
      S.Ω ((walkSeq S n mw hmw hC).toDomSeq.sc x) else ∅) := hP
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at h2
  exact h2

/-- **A site of the walk sequence whose box of the radius `L^s`, `s` its scale, meets a site of the scale at most `j`
has the scale at most `j + 1`**: for `s ≥ j + 2` the met site lies outside `Ω_{s-1}`, against the separation
`dist(Ω_{s-1}ᶜ, Ω_s) > RMa_{s-1} ≥ L^s a₀` (`eq:separation`). -/
theorem delta_reach_scale_le (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) (hmw1 : 1 ≤ mw) (hR4 : 4 ≤ S.R)
    {x z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {j : ℕ}
    (hz : (walkSeq S n mw hmw hC).toDomSeq.sc z ≤ j)
    (hd : Blocks.dinf z x ≤ S.L ^ (walkSeq S n mw hmw hC).toDomSeq.sc x) :
    (walkSeq S n mw hmw hC).toDomSeq.sc x ≤ j + 1 := by
  classical
  have heta := eta_pos (k := S.k) S.Lpos
  have hsn := sc_walkSeq_le S mw hmw hC x
  set s := (walkSeq S n mw hmw hC).toDomSeq.sc x with hsdef
  by_contra hlt
  push Not at hlt
  have hne : s ≠ 0 := by omega
  have hP := Nat.findGreatest_of_ne_zero (P := fun m => (walkSeq S n mw hmw hC).ef x ∈
    (walkSeq S n mw hmw hC).Ω m) rfl hne
  have hxS : S.ef x ∈ S.Ω s := by
    have h : (walkSeq S n mw hmw hC).ef x ∈ (oldSeq S n).Ω s := hP
    rwa [oldSeq_Ω_le S hsn] at h
  have hz' : S.ef z ∉ S.Ω (s - 1) := by
    intro h
    have hzT : z ∈ (walkSeq S n mw hmw hC).toDomSeq.Ω (s - 1) := by
      show (walkSeq S n mw hmw hC).ef z ∈ (oldSeq S n).Ω (s - 1)
      rw [oldSeq_Ω_le S (by omega)]
      exact h
    have := ((walkSeq S n mw hmw hC).toDomSeq.mem_iff z (s - 1)).1 hzT
    omega
  have hxS' : S.ef x ∈ S.Ω (s - 1 + 1) := by rwa [show s - 1 + 1 = s by omega]
  have hs := S.sep (s - 1) (by omega) (by omega) ⟨_, hz'⟩ ⟨_, hxS'⟩
  have hsd := setDist_le (A := (S.Ω (s - 1))ᶜ) (B := S.Ω (s - 1 + 1)) hz' hxS'
  have hdist : @dist (Tor (ellT S.L S.mT)) _ (S.ef z) (S.ef x) ≤ ((S.L ^ s : ℕ) : ℝ) * eta S.L S.k := by
    have h := dist_ef_eq (S := walkSeq S n mw hmw hC) z x
    have h2 : (Blocks.dinf z x : ℝ) ≤ ((S.L ^ s : ℕ) : ℝ) := by exact_mod_cast hd
    have e : @dist (Tor (ellT S.L S.mT)) _ (S.ef z) (S.ef x) = (Blocks.dinf z x : ℝ) * eta S.L S.k := h
    rw [e]
    exact mul_le_mul_of_nonneg_right h2 heta.le
  have hmM : 1 ≤ S.mM := le_trans hmw1 hmw
  have hnat : S.L ^ s < S.R * S.L ^ S.mM * S.L ^ (s - 1) := by
    have e : S.L ^ s = S.L * S.L ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    have hLm : S.L ≤ S.L ^ S.mM := by
      calc S.L = S.L ^ 1 := (pow_one _).symm
        _ ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hmM
    have hpos : 0 < S.L ^ (s - 1) := pow_pos S.Lpos _
    have hL0 : 0 < S.L := S.Lpos
    rw [e]
    have : S.L < S.R * S.L ^ S.mM := by nlinarith
    exact Nat.mul_lt_mul_of_pos_right this hpos
  have hreal : ((S.L ^ s : ℕ) : ℝ) * eta S.L S.k < ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (s - 1) := by
    have e1 : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (s - 1) =
        ((S.R * S.L ^ S.mM * S.L ^ (s - 1) : ℕ) : ℝ) * eta S.L S.k := by
      unfold sp; push_cast; ring
    rw [e1]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hnat) heta
  have hsd' : setDist (S.Ω (s - 1))ᶜ (S.Ω (s - 1 + 1)) ≤ @dist (Tor (ellT S.L S.mT)) _ (S.ef z) (S.ef x) := hsd
  linarith

namespace WGrid

variable (G : WGrid)

/-- **`Δ` of the walk sequence vanishes at the sites whose box of the radius `P` misses the support.** -/
lemma DeltaT_zero (U : Config N (SequenceAverages.N0 G.T))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) (z : Site (SequenceAverages.N0 G.T))
    (hf : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → f (ofs z w) = 0) :
    DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) f z = 0 := by
  have hsc := sc_walkSeq_le G.S G.mw G.hmw G.hC z
  have hP := G.radn_le_P
  have hN := G.hsm40
  have hhalf : half G.T.L (G.T.toDomSeq.sc z) ≤ half G.T.L G.n := by
    unfold half
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right G.T.Lpos hsc) 1)
  have hr0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS G.T) G.n : ℤ) := by positivity
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast hN
  have hhz : ((half G.T.L (G.T.toDomSeq.sc z) : ℕ) : ℤ) ≤ ((half G.T.L G.n : ℕ) : ℤ) := by exact_mod_cast hhalf
  refine DeltaS_zero_of_box _ U _ f z
    (by show 2 * (2 * ((half G.T.L (G.T.toDomSeq.sc z) : ℕ) : ℤ) + 1) < ((SequenceAverages.N0 G.T : ℕ) : ℤ); omega)
    fun w hw => hf w fun i => (hw i).trans
      (by show 2 * ((half G.T.L (G.T.toDomSeq.sc z) : ℕ) : ℤ) + 1 ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ); omega)

end WGrid

namespace WGrid

variable (G : WGrid)

/-- **`Δ` of the second walk sequence vanishes at the sites whose box of the radius `P` misses the support.** -/
lemma DeltaT'_zero (U' : Config N (SequenceAverages.N0 G.T'))
    (f : Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) (z : Site (SequenceAverages.N0 G.T'))
    (hf : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ)) → f (ofs z w) = 0) :
    DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U') f z = 0 := by
  have hsc := sc_walkSeq_le G.S' G.mw G.hmw' G.hC' z
  have hP := G.radn_le_P
  have hN := G.hsm40'
  have hLT : G.T'.L = G.T.L := G.hL
  have hhalf : half G.T'.L (G.T'.toDomSeq.sc z) ≤ half G.T.L G.n := by
    rw [hLT]
    unfold half
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right G.T.Lpos hsc) 1)
  have hr0 : (0 : ℤ) ≤ (radW (SequenceAverages.hS G.T) G.n : ℤ) := by positivity
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast hN
  have hhz : ((half G.T'.L (G.T'.toDomSeq.sc z) : ℕ) : ℤ) ≤ ((half G.T.L G.n : ℕ) : ℤ) := by exact_mod_cast hhalf
  refine DeltaS_zero_of_box _ U' _ f z
    (by show 2 * (2 * ((half G.T'.L (G.T'.toDomSeq.sc z) : ℕ) : ℤ) + 1) < ((SequenceAverages.N0 G.T' : ℕ) : ℤ); omega)
    fun w hw => hf w fun i => (hw i).trans
      (by show 2 * ((half G.T'.L (G.T'.toDomSeq.sc z) : ℕ) : ℤ) + 1 ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ); omega)

/-- **`Z_□ = Δ - π_{Ω_□}Δ_□` commutes with the transport on `X`** on the functions supported within `R_d` of the centre
of a cube with `CubeOK`, for `R_d + 2P ≤ ρ_B`. -/
theorem ZqL_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1)
    (u : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) (hu : ∀ z, u z ≠ 0 → G.NearC q (G.Rd q.1 : ℤ) z) :
    ZqL G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' (G.τ.transportL G.X u) =
      G.τ.transportL G.X (ZqL G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U u) := by
  classical
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  have hqn := hq.2.2.1
  have hP12 := G.P_ge_12 q.1
  have hρB := G.hρB _ hqn
  have hTz : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hTz' : (SequenceAverages.N0 G.T' : ℤ) = (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := rfl
  have hRd0 : (0 : ℤ) ≤ (G.Rd q.1 : ℤ) := by positivity
  have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hN40n : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast G.hsm40
  have hN40n' : (40 : ℤ) * ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
    exact_mod_cast G.hsm40'
  have hPnz : ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast hPn
  have hN40 : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by omega
  have hN40' : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by omega
  have hρ' : (G.DL' q (G.hjT' hq)).ρ 0 = (G.DL q (G.hjT hq)).ρ 0 := by
    have := cubeSpec_rhoI (T := G.T) (T' := G.T') G.hk G.hL rfl G.hme G.heM G.heM' (G.hjT hq) (G.hjT' hq)
      (cubeC G.hM G.hR (q := q)) (cubeC G.hM' G.hR' (q := G.cm q)) (r := 0) 0
    simpa [rhoI] using this
  set P : ℤ := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) with hPdef
  have hΩn : ∀ x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0),
      G.NearC q ((G.Rd q.1 : ℤ) + P) x := fun x hx i =>
    ((G.ball_facts hq hx).2.2.2.1 i).trans (by omega)
  funext y'
  by_cases hy : ∃ x, G.NearC q ((G.Rd q.1 : ℤ) + P) x ∧ G.τ.map x = y'
  · obtain ⟨x, hx, rfl⟩ := hy
    have hboxP := G.box_gen hq hx (r := ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) (by omega)
    have hxX : x ∈ G.X := by have := (hboxP 0 (fun i => by simp)).1; rwa [ofs_zero] at this
    rw [G.τ.transportL_map_mem _ hxX hxX]
    have hsc0 : G.T'.toDomSeq.sc (G.τ.map x) = G.T.toDomSeq.sc x := G.sc_X hxX
    have hscx : G.T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := G.sc_near_le hq fun i => (hx i).trans (by omega)
    have hff : ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ)) →
        G.τ.transportL G.X u (G.τ.map (ofs x w)) = u (ofs x w) := fun w hw =>
      G.τ.transportL_map_mem u (hboxP w hw).1 (hboxP w hw).1
    have eT := seq_DeltaS_pt_gen G.τ G.hk G.hL U U' u (G.τ.transportL G.X u) hxX hsc0
      (by show _ ≤ G.mw + G.n + 1; exact hscx.trans (by omega)) (G.S.L ^ (G.mw + (q.1 : ℕ))) hboxP hff
      (G.rad_le_Pq hscx) (by omega) (by omega)
    show DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U') (G.τ.transportL G.X u) (G.τ.map x) -
        (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL' q (G.hjT' hq)).ρ 0)).indicator
          (DeltaS (G.DL' q (G.hjT' hq)).toSeqDom.toDomSeq U' (SFBounds.Wf (G.DL' q (G.hjT' hq)).toSeqDom U')
            (G.τ.transportL G.X u)) (G.τ.map x) =
      DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) u x -
        (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)).indicator
          (DeltaS (G.DL q (G.hjT hq)).toSeqDom.toDomSeq U (SFBounds.Wf (G.DL q (G.hjT hq)).toSeqDom U) u) x
    rw [eT, hρ']
    by_cases hxΩ : x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)
    · refine congrArg (fun t => DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) u x - t)
        ((Set.indicator_of_mem (hΩmap x hxΩ) _).trans (Eq.trans ?_ (Set.indicator_of_mem hxΩ _).symm))
      obtain ⟨-, hsc, hscj, -, hbox⟩ := G.ball_facts hq hxΩ
      have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
      exact local_DeltaS_pt_gen G.τ G.hk G.hL (G.DL q (G.hjT hq)) (G.DL' q (G.hjT' hq)) U U' u (G.τ.transportL G.X u)
        hxX hsc (by show _ ≤ G.mw + G.n + 1; exact hscj.trans (by omega)) (G.R q.1) hbox
        (fun w hw => G.τ.transportL_map_mem u (hbox w hw).1 (hbox w hw).1) (G.hRR _ hqn _ hscj) (by omega) (by omega)
    · have hxΩ' : G.τ.map x ∉ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) :=
        fun h => by
          obtain ⟨z, hz, hze⟩ := hΩ' _ h
          exact hxΩ ((G.τ.injOn (hΩX hz) hxX hze) ▸ hz)
      exact congrArg (fun t => DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) u x - t)
        ((Set.indicator_of_notMem hxΩ' _).trans (Set.indicator_of_notMem hxΩ _).symm)
  · -- both sides vanish
    have hR : G.τ.transportL G.X (ZqL G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U u) y' = 0 := by
      by_cases hy2 : ∃ x, x ∈ G.X ∩ G.X ∧ G.τ.map x = y'
      · obtain ⟨x, ⟨hxX, -⟩, rfl⟩ := hy2
        rw [G.τ.transportL_map_mem _ hxX hxX]
        have hxΩ : x ∉ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := fun h =>
          hy ⟨x, hΩn x h, rfl⟩
        show DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) u x -
          (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)).indicator
            (DeltaS (G.DL q (G.hjT hq)).toSeqDom.toDomSeq U (SFBounds.Wf (G.DL q (G.hjT hq)).toSeqDom U) u) x = 0
        refine (congrArg (fun t => DeltaS G.T.toDomSeq U (SFBounds.Wf G.T U) u x - t)
          (Set.indicator_of_notMem hxΩ _)).trans ?_
        rw [sub_zero]
        have hscn : G.T.toDomSeq.sc x ≤ G.n := sc_walkSeq_le G.S G.mw G.hmw G.hC x
        have hLs : ((G.S.L ^ G.T.toDomSeq.sc x : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
        have hodd : 2 * half G.T.L (G.T.toDomSeq.sc x) + 1 = G.S.L ^ G.T.toDomSeq.sc x :=
          two_half_add_one G.T.L_odd _
        have hoddz : 2 * (half G.T.L (G.T.toDomSeq.sc x) : ℤ) + 1 = ((G.S.L ^ G.T.toDomSeq.sc x : ℕ) : ℤ) := by
          exact_mod_cast hodd
        have hoddD : 2 * (half G.T.toDomSeq.L (G.T.toDomSeq.sc x) : ℤ) + 1 = ((G.S.L ^ G.T.toDomSeq.sc x : ℕ) : ℤ) :=
          hoddz
        refine DeltaS_zero_of_box _ U _ u x (by omega) fun w hw => ?_
        by_contra hne
        have hzn := hu _ hne
        have hscz : G.T.toDomSeq.sc (ofs x w) ≤ (q.1 : ℕ) + 1 := G.sc_near_le hq fun i => (hzn i).trans (by omega)
        have hw' : ∀ i, |w i| ≤ ((G.S.L ^ G.T.toDomSeq.sc x : ℕ) : ℤ) := fun i => by
          have := hw i; omega
        have hd : Blocks.dinf (ofs x w) x ≤ G.S.L ^ G.T.toDomSeq.sc x := dinf_ofs_le x hw'
        have hscx : G.T.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 + 1 :=
          delta_reach_scale_le G.S G.hn G.mw G.hmw G.hC (by have := G.hmw4; omega) G.hR4 hscz hd
        have hwP : ∀ i, |w i| ≤ P := fun i => by
          have h1 := hw i
          have h2 : ((G.S.L ^ G.T.toDomSeq.sc x : ℕ) : ℤ) ≤ P := by
            rw [hPdef]
            exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by have := G.hmw4; omega)
          omega
        exact hy ⟨x, G.near_of_ofs q hzn hwP (by omega), rfl⟩
      · exact G.τ.transportL_nmem _ hy2
    rw [hR]
    have hy'Ω : y' ∉ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL' q (G.hjT' hq)).ρ 0) := fun h => by
      rw [hρ'] at h
      obtain ⟨z, hz, rfl⟩ := hΩ' _ h
      exact hy ⟨z, hΩn z hz, rfl⟩
    show DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U') (G.τ.transportL G.X u) y' -
      (ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL' q (G.hjT' hq)).ρ 0)).indicator
        (DeltaS (G.DL' q (G.hjT' hq)).toSeqDom.toDomSeq U' (SFBounds.Wf (G.DL' q (G.hjT' hq)).toSeqDom U')
          (G.τ.transportL G.X u)) y' = 0
    refine (congrArg (fun t => DeltaS G.T'.toDomSeq U' (SFBounds.Wf G.T' U') (G.τ.transportL G.X u) y' - t)
      (Set.indicator_of_notMem hy'Ω _)).trans ?_
    rw [sub_zero]
    have hscn' : G.T'.toDomSeq.sc y' ≤ G.n := sc_walkSeq_le G.S' G.mw G.hmw' G.hC' y'
    have hLs' : ((G.S.L ^ G.T'.toDomSeq.sc y' : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by omega)
    have hodd' : 2 * half G.T'.L (G.T'.toDomSeq.sc y') + 1 = G.S.L ^ G.T'.toDomSeq.sc y' := by
      rw [← show G.T'.L = G.S.L from G.hL]; exact two_half_add_one G.T'.L_odd _
    have hoddz' : 2 * (half G.T'.L (G.T'.toDomSeq.sc y') : ℤ) + 1 = ((G.S.L ^ G.T'.toDomSeq.sc y' : ℕ) : ℤ) := by
      exact_mod_cast hodd'
    have hoddD' : 2 * (half G.T'.toDomSeq.L (G.T'.toDomSeq.sc y') : ℤ) + 1 =
        ((G.S.L ^ G.T'.toDomSeq.sc y' : ℕ) : ℤ) := hoddz'
    refine DeltaS_zero_of_box _ U' _ _ y' (by omega) fun w hw0 => ?_
    by_contra hne
    -- the support point met by the box, and the scale of `y'`
    have hex0 : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = ofs y' w := by
      by_contra hn
      exact hne (G.τ.transportL_nmem u hn)
    obtain ⟨z0, ⟨hz0X, -⟩, hzw0⟩ := hex0
    have huz0 : u z0 ≠ 0 := fun h0 => hne (by rw [← hzw0, G.τ.transportL_map_mem u hz0X hz0X, h0])
    have hz0n := hu z0 huz0
    have hscz0 : G.T'.toDomSeq.sc (ofs y' w) ≤ (q.1 : ℕ) + 1 := by
      rw [← hzw0, G.sc_X hz0X]; exact G.sc_near_le hq fun i => (hz0n i).trans (by omega)
    have hw0' : ∀ i, |w i| ≤ ((G.S'.L ^ G.T'.toDomSeq.sc y' : ℕ) : ℤ) := fun i => by
      have := hw0 i; rw [G.hL]; omega
    have hd0 : Blocks.dinf (ofs y' w) y' ≤ G.S'.L ^ G.T'.toDomSeq.sc y' := dinf_ofs_le y' hw0'
    have hscy : G.T'.toDomSeq.sc y' ≤ (q.1 : ℕ) + 1 + 1 :=
      delta_reach_scale_le G.S' G.hn' G.mw G.hmw' G.hC' (by have := G.hmw4; omega) G.hR4' hscz0 hd0
    have hLP : ((G.S.L ^ G.T'.toDomSeq.sc y' : ℕ) : ℤ) ≤ P := by
      rw [hPdef]
      exact_mod_cast Nat.pow_le_pow_right G.S.Lpos (by have := G.hmw4; omega)
    have hw : ∀ i, |w i| ≤ P := fun i => by have := hw0 i; omega
    have hex : ∃ z, z ∈ G.X ∩ G.X ∧ G.τ.map z = ofs y' w := by
      by_contra hn
      exact hne (G.τ.transportL_nmem u hn)
    obtain ⟨z, ⟨hzX, -⟩, hzw⟩ := hex
    have huz : u z ≠ 0 := fun h0 => hne (by rw [← hzw, G.τ.transportL_map_mem u hzX hzX, h0])
    have hzc := hu z huz
    have hv' : ∀ i, |(-w) i| ≤ P := fun i => by rw [Pi.neg_apply, abs_neg]; exact hw i
    have hwX := (G.box_gen hq hzc (r := P) (by omega) (-w) hv').1
    refine hy ⟨ofs z (-w), G.near_ofs q hzc hv' (by omega), ?_⟩
    rw [G.τ.map_ofs hzX hwX (fun i => by have := hv' i; omega) (fun i => by have := hv' i; omega), hzw]
    exact GridMaps.WGrid.ofs_ofs_neg' _ _

end WGrid

end GridMaps
end CoreLean
