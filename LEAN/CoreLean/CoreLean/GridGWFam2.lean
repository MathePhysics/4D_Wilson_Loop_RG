module

public import CoreLean.GA2
public import CoreLean.GB2
public import CoreLean.GV2
public import CoreLean.GT4
public import CoreLean.GridGWFam
public import CoreLean.GridRC

@[expose] public section

/-! # The data terms of one cube of the family of `G` under grid maps

`eq:walk-locality` at the level of the terms, at the cubes with `CubeOK`, for the terms `𝒜_{□,κ} = D_κπG_qQ'^*χ`,
`ℬ_{□,κ} = 𝒜_{□,κ}χC_□χQ'`, `ρ₁ = χ₁X_□(1 − χ₁)C_□χ` and `𝒯⁵_{□,κ} = D_κT₅𝒢_□` of `lem:g-walks`.
* `WGrid.inC_enl1`, `WGrid.inC_ball`, `WGrid.inCQd_transport`, `WGrid.gwA_transport`, `WGrid.gwCQ_transport`,
  `WGrid.gwB_transport`, `WGrid.hmulL_one_sub`, `WGrid.gwRho1_transport`, `WGrid.PBs_hmul`, `WGrid.bsi_PB`,
  `WGrid.Gqa_transport_ball`, `WGrid.T5mid_transport_gen`, `WGrid.gwT5op_transport`, `WGrid.gwT5_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex SequenceOperators

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- The sites where `χ = inC` does not vanish lie in `□̃¹`. -/
lemma inC_enl1 {q : Cube G.T G.hM G.hR} {x : Site (SequenceAverages.N0 G.T)}
    (hx : inC G.hM G.hR (q := q) x ≠ 0) : x ∈ enl q 1 := by
  have hs := sM_pos (S := G.T) q.1
  show dist (G.T.ef x) (cubeC G.hM G.hR (q := q)) ≤ (((1 : ℕ) : ℝ) + 1) * sM G.T q.1
  unfold inC at hx
  split_ifs at hx with h
  · push_cast
    linarith
  · exact absurd rfl hx

/-- The sites where `χ = inC` does not vanish lie in the ball of `G_□`. -/
lemma inC_ball {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q) {x : Site (SequenceAverages.N0 G.T)}
    (hx : inC G.hM G.hR (q := q) x ≠ 0) :
    x ∈ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) := by
  refine G.mem_ball_of_le2 hq ?_
  have hs := sM_pos (S := G.T) q.1
  unfold inC at hx
  split_ifs at hx with h
  · linarith
  · exact absurd rfl hx

/-- **`χQ'` at corresponding cubes**, `χ = inC`, on any function. -/
theorem inCQd_transport [NeZero N] {U : Config N (SequenceAverages.N0 G.T)} {U' : Config N (SequenceAverages.N0 G.T')}
    {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (g : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    hmulL (inC G.hM' G.hR' (q := G.cm q)) (Qd G.T' U' (G.τ.transportL G.X g)) =
      G.τ.transportL G.X (hmulL (inC G.hM G.hR (q := q)) (Qd G.T U g)) := by
  rw [← G.inC_transport hq]
  obtain ⟨hΩX, -, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  have hsM' : sM G.T' (G.cm q).1 = sM G.T q.1 := by
    show ((G.S'.L ^ G.mw : ℕ) : ℝ) * sp G.S'.L G.S'.k q.1 = ((G.S.L ^ G.mw : ℕ) : ℝ) * sp G.S.L G.S.k q.1
    rw [G.hL, G.hk]
  have h5 := G.P5_le_Rd hq
  have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hNz : (40 : ℤ) * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    have hPn : G.S.L ^ (G.mw + (q.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) :=
      Nat.pow_le_pow_right G.S.Lpos (by have := hq.2.2.1; omega)
    have h : 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 G.T := by
      show 40 * G.S.L ^ (G.mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC); omega
    exact_mod_cast h
  have hR0 : (0 : ℤ) ≤ (G.R q.1 : ℤ) := by positivity
  have hρB := G.hρB _ hq.2.2.1
  have hNB := G.hNB _ hq.2.2.1
  have hNB' := G.hNB' _ hq.2.2.1
  funext y
  show ((inC G.hM' G.hR' (q := G.cm q) y : ℝ) : ℂ) • Qd G.T' U' (G.τ.transportL G.X g) y =
    ((inC G.hM' G.hR' (q := G.cm q) y : ℝ) : ℂ) • G.τ.transportL G.X (Qd G.T U g) y
  by_cases h0 : inC G.hM' G.hR' (q := G.cm q) y = 0
  · rw [h0]
    simp
  have hy : dist (G.T'.ef y) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ sM G.T q.1 := by
    unfold inC at h0
    split_ifs at h0 with h
    · rw [← hsM']
      exact h
    · exact absurd rfl h0
  have hyΩ : y ∈ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) := by
    have hsp : ∀ l, 0 ≤ sp G.T.L G.T.k l := fun l => (sp_pos (k := G.T.k) G.T.Lpos l).le
    have hs := Finset.sum_nonneg (fun l (_ : l ∈ Finset.Ico 0 (q.1 : ℕ)) => hsp l)
    have hsM := sM_pos (S := G.T) q.1
    have h0' : (0 : ℝ) ≤ 2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l := by
      positivity
    show dist (G.T'.ef y) (cubeC G.hM' G.hR' (q := G.cm q)) ≤ (5 + ((0 : ℕ) : ℝ)) * sM G.T q.1 +
      2 * ((G.T.L ^ G.e : ℕ) : ℝ) * ∑ l ∈ Finset.Ico 0 (q.1 : ℕ), sp G.T.L G.T.k l
    push_cast at h0' ⊢
    linarith
  obtain ⟨z, hz, rfl⟩ := hΩ' y hyΩ
  have hzR := (G.ball_facts hq hz).2.2.2.1
  have hzX : z ∈ G.X := hΩX hz
  have hsc : G.T'.toDomSeq.sc (G.τ.map z) = G.T.toDomSeq.sc z := G.sc_X hzX
  have hscq : G.T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := G.sc_near_le hq fun i => (hzR i).trans (by omega)
  obtain ⟨hbX, hbc, -, hblk⟩ := G.τ.block_agree G.hk G.hL U U' hzX hsc
    (by show _ ≤ G.mw + G.n + 1; exact hscq.trans (by have := hq.2.2.1; omega))
    (G.R q.1) (G.box_of_near hq hzR) (G.hRR _ hq.2.2.1 _ hscq) (by omega) (by omega)
  rw [G.τ.transportL_map_mem _ hzX hzX]
  congr 1
  exact G.τ.Qd_pt G.hk G.hL U U' g _ hzX hsc
    (by show _ ≤ G.mw + G.n + 1; exact hscq.trans (by have := hq.2.2.1; omega)) (G.R q.1) (G.box_of_near hq hzR)
    (G.hRR _ hq.2.2.1 _ hscq) (by omega) (by omega) fun w hw =>
      G.τ.transportL_map_mem g (hblk w hw).1 (hblk w hw).1

/-- **`𝒜_{□,κ} = D_κπG_qQ'^*χ` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwA_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (κ : Fin 4)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwA G.hme G.heM' G.hD' hG (G.τ.σ κ) U' hq₂ (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwA G.hme G.heM G.hD hG κ U hq₁ f) := by
  have hsupp : ∀ x, hmulL (inC G.hM G.hR (q := q)) f x ≠ 0 →
      ∀ i, |(x i - ciSite q i).valMinAbs| ≤ 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) := fun x hx =>
    G.enl1_near hq (G.inC_enl1 fun h0 => hx (by
      show ((inC G.hM G.hR (q := q) x : ℝ) : ℂ) • f x = 0
      rw [h0]
      simp))
  obtain ⟨hGa, hGs⟩ := G.Gqa_transport hq (Qsd G.T U (hmulL (inC G.hM G.hR (q := q)) f))
  set v := Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U
    (Qsd G.T U (hmulL (inC G.hM G.hR (q := q)) f)) with hvdef
  set h := piF0 hG Set.univ v with hhdef
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  have hhΩ : ∀ z, z ∉ ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) → h z = 0 :=
    fun z hz => by
      show (Set.univ : Set (Site (SequenceAverages.N0 G.T))).indicator (fun x => piProj hG (v x)) z = 0
      rw [Set.indicator_of_mem (Set.mem_univ z)]
      by_cases h0 : v z = 0
      · rw [h0, hp0]
      · exact absurd (hGs z h0) hz
  have hπ : piF0 hG Set.univ (G.τ.transportL G.X v) = G.τ.transportL G.X h := G.piL_transport hG v
  show Dd true U' (G.τ.σ κ) (piF0 hG Set.univ (Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) U'
      (Qsd G.T' U' (hmulL (inC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f))))) =
    G.τ.transportL G.X (Dd true U κ h)
  rw [G.inC_transport hq, G.Qsd_transport2 hq _ hsupp, hGa, hπ, ← G.τ.transportL_eq_X h hhΩ]
  exact (congrFun (G.D0_ball_transport hq hρd 1 h hhΩ) (G.τ.σ κ)).trans (GridMap.transportF1_apply G.τ G.X _ κ)

/-- **`χC_□χQ'` at corresponding cubes**, on any function. -/
theorem gwCQ_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwCQ G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwCQ G.hme G.heM G.hD hG U q f) := by
  show hmulL (inC G.hM' G.hR' (q := G.cm q)) (blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
      (hmulL (inC G.hM' G.hR' (q := G.cm q)) (Qd G.T' U' (G.τ.transportL G.X f)))) =
    G.τ.transportL G.X (hmulL (inC G.hM G.hR (q := q)) (blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q
      (hmulL (inC G.hM G.hR (q := q)) (Qd G.T U f))))
  rw [G.inCQd_transport hq f, G.localInv_X hG hq _ fun z hz => G.inC_ball hq fun h0 => hz (by
    show ((inC G.hM G.hR (q := q) z : ℝ) : ℂ) • Qd G.T U f z = 0
    rw [h0]
    simp), G.inC_transport hq]

/-- **`ℬ_{□,κ} = 𝒜_{□,κ}χC_□χQ'` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwB_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (κ : Fin 4)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwB G.hme G.heM' G.hD' hG (G.τ.σ κ) U' hq₂ (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwB G.hme G.heM G.hD hG κ U hq₁ f) := by
  show gwA G.hme G.heM' G.hD' hG (G.τ.σ κ) U' hq₂ (gwCQ G.hme G.heM' G.hD' hG U' (G.cm q) (G.τ.transportL G.X f)) =
    G.τ.transportL G.X (gwA G.hme G.heM G.hD hG κ U hq₁ (gwCQ G.hme G.heM G.hD hG U q f))
  rw [G.gwCQ_transport hG hq f, G.gwA_transport hG hq hρd κ hq₁ hq₂]

/-- The multiplication by `1 - h`. -/
lemma hmulL_one_sub {m : ℕ} (h : Site m → ℝ) (w : Site m → Matrix (Fin N) (Fin N) ℂ) :
    hmulL (fun z => 1 - h z) w = w - hmulL h w := by
  funext z
  show (((1 - h z : ℝ)) : ℂ) • w z = w z - ((h z : ℝ) : ℂ) • w z
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]

/-- **`ρ₁ = χ₁X_□(1 − χ₁)C_□χ` at corresponding cubes**, on any function. -/
theorem gwRho1_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (f : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    gwRho1 hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportL G.X f) =
      G.τ.transportL G.X (gwRho1 hG G.hM G.hR G.hme G.heM G.hD U q f) := by
  set w := blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q (hmulL (inC G.hM G.hR (q := q)) f) with hwdef
  show chiq (N := N) G.hM' G.hR' (G.cm q) (blockDirichletLocalOp G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
      (hmulL (fun z => 1 - chiC G.hM' G.hR' (q := G.cm q) z)
        (blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q)
          (hmulL (inC G.hM' G.hR' (q := G.cm q)) (G.τ.transportL G.X f))))) =
    G.τ.transportL G.X (chiq (N := N) G.hM G.hR q (blockDirichletLocalOp G.hM G.hR G.hme G.heM G.hD hG U q
      (hmulL (fun z => 1 - chiC G.hM G.hR (q := q) z) w)))
  rw [G.inC_transport hq, G.localInv_X hG hq _ fun z hz => G.inC_ball hq fun h0 => hz (by
    show ((inC G.hM G.hR (q := q) z : ℝ) : ℂ) • f z = 0
    rw [h0]
    simp), hmulL_one_sub, hmulL_one_sub, G.chi_transport hq w, ← map_sub, ← hmulL_one_sub,
    G.localOp_X hG hq _ fun z hz => by
      by_contra hzΩ
      apply hz
      show ((1 - chiC G.hM G.hR (q := q) z : ℝ) : ℂ) • w z = 0
      rw [hwdef, G.localInv_supp hG hq _ hzΩ, smul_zero]]
  exact G.chi_transport hq _


/-- **`Π̃_B` commutes with the multiplications by real functions.** -/
lemma PBs_hmul [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (S : SeqDom)
    (Ω : Set (Site (SequenceAverages.N0 S))) (h : Site (SequenceAverages.N0 S) → ℝ)
    (w : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    PBs S hG Ω (hmulL h w) = hmulL h (PBs S hG Ω w) := by
  classical
  funext y
  show PBs S hG Ω (hmulL h w) y = ((h y : ℝ) : ℂ) • PBs S hG Ω w y
  rw [PBs_apply', PBs_apply']
  split_ifs
  · exact proj_smul hG _ _
  · rw [smul_zero]

/-- **The block inverse on the sites is fixed by `Π̃_B` on both sides.** -/
lemma bsi_PB [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) (S : SeqDom)
    (Ω : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S))
    (g : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    blockSiteInverse hG S Ω U (PBs S hG Ω g) = blockSiteInverse hG S Ω U g ∧
      PBs S hG Ω (blockSiteInverse hG S Ω U g) = blockSiteInverse hG S Ω U g := by
  rw [blockSiteInverse_site]
  exact ⟨cinv_P (PBs_idem S hG Ω) g, P_cinv (PBs_idem S hG Ω) g⟩

/-- **`G_{a,□}` on the transport on the ball**: it reads its argument on the Dirichlet set, so it agrees with the
transport on `X`. -/
lemma Gqa_transport_ball [NeZero N] {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (z : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U'
        (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) z) =
      G.τ.transportL G.X (Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U z) := by
  classical
  obtain ⟨-, g2⟩ := G.Gqa_eq hq
  obtain ⟨-, -, h3, -⟩ := G.dir_op_eq hq
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  set P' := piD (N := N) (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)) with hP'def
  have hP : P' (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) z) =
      P' (G.τ.transportL G.X z) := by
    funext y
    show (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)).indicator _ y =
      (scalarCubeDir G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)).indicator _ y
    rw [h3]
    by_cases hy : y ∈ ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0)
    · obtain ⟨x, hx, rfl⟩ := hΩ' y hy
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, G.τ.transportL_map_mem _ (hΩX hx) hx,
        G.τ.transportL_map_mem _ (hΩX hx) (hΩX hx)]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
  rw [← (G.Gqa_transport hq z).1, g2]
  show ((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2 •
      cinv P' (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q))
        (G.τ.transportL (ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0)) z) =
    ((SequenceAverages.a0 G.T' : ℝ) : ℂ) ^ 2 •
      cinv P' (scalarCubeOp G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q)) (G.τ.transportL G.X z)
  rw [← cinv_P (piD_idem _), hP, cinv_P (piD_idem _)]


/-- **The middle factor `Q'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□` of `T₅` under an intertwining map** `J`: if `J`
carries `C_□` and `Q'^*_□` on the range of `Π̃_B`, `Π̃_BQ'_□` on `w`, and `χ` on the functions with the property `Sup`
(which the values of `C_□` and `Π̃_B` have), and `C_□` reads and takes its values in the range of `Π̃_B`, which commutes
with `χ`, then `J` carries the middle factor on `w`. -/
theorem T5mid_transport_gen {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (J : V →ₗ[ℂ] V') (PB Cl χ Ql Qsl : Module.End ℂ V) (PB' Cl' χ' Ql' Qsl' : Module.End ℂ V') (Sup : V → Prop)
    (hClP : ∀ g, Cl (PB g) = Cl g) (hClR : ∀ g, PB (Cl g) = Cl g) (hClP' : ∀ g, Cl' (PB' g) = Cl' g)
    (hC : ∀ g, J (Cl g) = Cl' (J g)) (hCs : ∀ g, Sup (Cl g)) (hPs : ∀ g, Sup (PB g))
    (hPχ : ∀ g, PB (χ g) = χ (PB g)) (hPχ' : ∀ g, PB' (χ' g) = χ' (PB' g))
    (hχ : ∀ g, Sup g → χ' (J g) = J (χ g)) (hQs : ∀ v, PB v = v → J (Qsl v) = Qsl' (J v))
    (w : V) (w' : V') (hQ : J (PB (Ql w)) = PB' (Ql' w')) :
    J ((Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql) w) =
      (Qsl' * ((1 - χ') * Cl' + χ' * Cl' * (1 - χ')) * Ql') w' := by
  have e1 : J (Cl (Ql w)) = Cl' (Ql' w') := by
    rw [← hClP (Ql w), hC, hQ, hClP']
  have e2 : J (Cl (Ql w - χ (Ql w))) = Cl' (Ql' w' - χ' (Ql' w')) := by
    rw [← hClP (Ql w - χ (Ql w)), map_sub PB, hPχ (Ql w), hC, map_sub J, ← hχ _ (hPs (Ql w)), hQ,
      ← hPχ' (Ql' w'), ← map_sub PB', hClP']
  have hPy : PB ((Cl (Ql w) - χ (Cl (Ql w))) + χ (Cl (Ql w - χ (Ql w)))) =
      (Cl (Ql w) - χ (Cl (Ql w))) + χ (Cl (Ql w - χ (Ql w))) := by
    rw [map_add PB, map_sub PB, hPχ (Cl (Ql w)), hPχ (Cl (Ql w - χ (Ql w))), hClR, hClR]
  show J (Qsl ((Cl (Ql w) - χ (Cl (Ql w))) + χ (Cl (Ql w - χ (Ql w))))) =
    Qsl' ((Cl' (Ql' w') - χ' (Cl' (Ql' w'))) + χ' (Cl' (Ql' w' - χ' (Ql' w'))))
  rw [hQs _ hPy, map_add J, map_sub J, ← hχ _ (hCs (Ql w)), ← hχ _ (hCs (Ql w - χ (Ql w))), e1, e2]

/-- **`D_κT₅` at corresponding cubes** (`T₅ = πG_qQ'^*_□((1 - χ)C_□ + χC_□(1 - χ))Q'_□πG_q` with the local `Q'_□`,
`C_□`), on any function, for `R_d + 2P ≤ ρ_B`. -/
theorem gwT5op_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (κ : Fin 4)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (v : Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :
    Dd true U' (G.τ.σ κ) (gwT5op G.hme G.heM' G.hD' hG U' hq₂ (G.τ.transportL G.X v)) =
      G.τ.transportL G.X (Dd true U κ (gwT5op G.hme G.heM G.hD hG U hq₁ v)) := by
  classical
  obtain ⟨hΩX, hΩmap, hΩ'⟩ := G.ball_map hq (G.hjT hq)
  obtain ⟨hfac, hRN, hRN', -⟩ := G.loc_ingr hG hq
  obtain ⟨hd1, -, hd3, -⟩ := G.dir_op_eq hq
  set Ω := ballC (T := G.T) (hM := G.hM) (hR := G.hR) q ((G.DL q (G.hjT hq)).ρ 0) with hΩdef
  set Ω' := ballC (T := G.T') (hM := G.hM') (hR := G.hR') (G.cm q) ((G.DL q (G.hjT hq)).ρ 0) with hΩ'def
  set D := (G.DL q (G.hjT hq)).toSeqDom with hDdef
  set D' := (G.DL' q (G.hjT' hq)).toSeqDom with hD'def
  set J := G.τ.transportL (N := N) Ω with hJdef
  set Gq := Gqaop G.hM G.hR G.hme G.heM (inD_of_inDdir _ G.hM G.hR G.hD hq.1) U with hGqdef
  set Gq' := Gqaop G.hM' G.hR' G.hme G.heM' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq.2.1) U' with hGq'def
  set χ : Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :=
    hmulL (inC G.hM G.hR (q := q)) with hχdef
  set χ' : Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :=
    hmulL (inC G.hM' G.hR' (q := G.cm q)) with hχ'def
  -- the local operators, as maps of the functions on the sites of `T` and `T'`
  set Cl : Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :=
    blockSiteInverse hG (cubeT G.hM G.hR (inD_of_inDdir _ G.hM G.hR G.hD hq₁) G.hme G.heM)
      (scalarCubeDir (S := G.T) G.hM G.hR G.hme G.heM G.hD q) U with hCldef
  set Cl' : Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :=
    blockSiteInverse hG (cubeT G.hM' G.hR' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) G.hme G.heM')
      (scalarCubeDir (S := G.T') G.hM' G.hR' G.hme G.heM' G.hD' (G.cm q)) U' with hCl'def
  set Ql : Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :=
    Qd (cubeT G.hM G.hR (inD_of_inDdir _ G.hM G.hR G.hD hq₁) G.hme G.heM) U with hQldef
  set Ql' : Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :=
    Qd (cubeT G.hM' G.hR' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) G.hme G.heM') U' with hQl'def
  set Qsl : Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) :=
    Qsd (cubeT G.hM G.hR (inD_of_inDdir _ G.hM G.hR G.hD hq₁) G.hme G.heM) U with hQsldef
  set Qsl' : Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) :=
    Qsd (cubeT G.hM' G.hR' (inD_of_inDdir _ G.hM' G.hR' G.hD' hq₂) G.hme G.heM') U' with hQsl'def
  set PB : Module.End ℂ (Site (SequenceAverages.N0 G.T) → Matrix (Fin N) (Fin N) ℂ) := PBs D hG Ω with hPBdef
  set PB' : Module.End ℂ (Site (SequenceAverages.N0 G.T') → Matrix (Fin N) (Fin N) ℂ) := PBs D' hG Ω' with hPB'def
  -- the facts used, stated in the names above
  have hBD : ∀ y ∈ Ω, InBD D'.toDomSeq D'.L Ω' (G.τ.map y) ↔ InBD D.toDomSeq D.L Ω y := fun y hy => G.inBD_iff hq hy
  have hp0 : piProj hG (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
    simpa using proj_smul hG 0 (0 : Matrix (Fin N) (Fin N) ℂ)
  have hGqJ : ∀ z, Gq' (J z) = G.τ.transportL G.X (Gq z) := fun z => G.Gqa_transport_ball hq z
  have hπX : ∀ f, piF0 hG Set.univ (G.τ.transportL G.X f) = G.τ.transportL G.X (piF0 hG Set.univ f) := fun f =>
    G.piL_transport hG f
  have hJX : ∀ g, (∀ x, x ∉ Ω → g x = 0) → J g = G.τ.transportL G.X g := fun g hg => G.τ.transportL_eq_X g hg
  have eC : blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q = blockSiteInverse hG D Ω U := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.1)).trans (congrArg (fun Ωs => blockSiteInverse hG D Ωs U) hd1)
  have eC' : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) = blockSiteInverse hG D' Ω' U' := by
    unfold blockDirichletLocalInv
    exact (dite_eq_left_of_eq_true (eq_true hq.2.1)).trans (congrArg (fun Ωs => blockSiteInverse hG D' Ωs U') hd3)
  have hClE : blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q = Cl := by
    unfold blockDirichletLocalInv
    exact dite_eq_left_of_eq_true (eq_true hq₁)
  have hClE' : blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) = Cl' := by
    unfold blockDirichletLocalInv
    exact dite_eq_left_of_eq_true (eq_true hq₂)
  have hCl : ∀ g, Cl g = blockDirichletLocalInv G.hM G.hR G.hme G.heM G.hD hG U q g := fun g => by rw [hClE]
  have hCl' : ∀ g, Cl' g = blockDirichletLocalInv G.hM' G.hR' G.hme G.heM' G.hD' hG U' (G.cm q) g := fun g => by
    rw [hClE']
  have hClP : ∀ g, Cl (PB g) = Cl g := fun g => by
    rw [hCl, hCl, eC]
    exact (bsi_PB hG D Ω U g).1
  have hClR : ∀ g, PB (Cl g) = Cl g := fun g => by
    rw [hCl, eC]
    exact (bsi_PB hG D Ω U g).2
  have hClP' : ∀ g, Cl' (PB' g) = Cl' g := fun g => by
    rw [hCl', hCl', eC']
    exact (bsi_PB hG D' Ω' U' g).1
  have hC : ∀ g, J (Cl g) = Cl' (J g) := fun g => by
    rw [hCl, hCl']
    exact G.localInv_transport hG hq g
  have hCs : ∀ g, ∀ x, x ∉ Ω → Cl g x = 0 := fun g x hx => by
    rw [hCl]
    exact G.localInv_supp hG hq g hx
  have hPs : ∀ g, ∀ x, x ∉ Ω → PB g x = 0 := fun g x hx =>
    (PBs_apply' D hG Ω g x).trans (ite_eq_right_of_eq_false _ _ (eq_false fun h => hx (InBD.mem h)))
  have hPχ : ∀ g, PB (χ g) = χ (PB g) := fun g => PBs_hmul hG D Ω _ g
  have hPχ' : ∀ g, PB' (χ' g) = χ' (PB' g) := fun g => PBs_hmul hG D' Ω' _ g
  -- `πG_q` takes its values in the ball
  have hπΩ : ∀ z x, x ∉ Ω → piF0 hG Set.univ (Gq z) x = 0 := fun z x hx => by
    show (Set.univ : Set (Site (SequenceAverages.N0 G.T))).indicator (fun y => piProj hG (Gq z y)) x = 0
    rw [Set.indicator_of_mem (Set.mem_univ x)]
    by_cases h0 : Gq z x = 0
    · rw [h0, hp0]
    · exact absurd ((G.Gqa_transport hq z).2 x h0) hx
  -- the multiplication by `χ` on the functions carried by the ball
  have hχ : ∀ g, (∀ x, x ∉ Ω → g x = 0) → χ' (J g) = J (χ g) := fun g hg => by
    have hgχ : ∀ x, x ∉ Ω → χ g x = 0 := fun x hx => by
      show ((inC G.hM G.hR (q := q) x : ℝ) : ℂ) • g x = 0
      rw [hg x hx, smul_zero]
    rw [hJX g hg, hJX _ hgχ]
    exact G.inC_transport hq g
  have hQs : ∀ y, PB y = y → J (Qsl y) = Qsl' (J y) := fun y hy =>
    Qsd_transport_PB hG G.τ G.hk G.hL _ _ U U' hΩX hΩmap hΩ' hBD (G.R q.1) hfac hRN hRN' y hy
  -- the first factor
  have ew : piF0 hG Set.univ (Gq' (G.τ.transportL G.X v)) = J (piF0 hG Set.univ (Gq v)) := by
    rw [(G.Gqa_transport hq v).1, hπX, hJX _ (hπΩ v)]
  have hQ : J (PB (Ql (piF0 hG Set.univ (Gq v)))) = PB' (Ql' (J (piF0 hG Set.univ (Gq v)))) :=
    PBQd_transport hG G.τ G.hk G.hL _ _ U U' hΩX hΩmap hΩ' hBD (G.R q.1) hfac hRN hRN' _ (hπΩ v)
  have key := T5mid_transport_gen J PB Cl χ Ql Qsl PB' Cl' χ' Ql' Qsl' (fun g => ∀ x, x ∉ Ω → g x = 0) hClP hClR
    hClP' hC hCs hPs hPχ hPχ' hχ hQs (piF0 hG Set.univ (Gq v)) (J (piF0 hG Set.univ (Gq v))) hQ
  have step : piF0 hG Set.univ (Gq' ((Qsl' * ((1 - χ') * Cl' + χ' * Cl' * (1 - χ')) * Ql')
      (piF0 hG Set.univ (Gq' (G.τ.transportL G.X v))))) =
      J (piF0 hG Set.univ (Gq ((Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql) (piF0 hG Set.univ (Gq v))))) := by
    rw [ew, ← key, hGqJ, hπX, ← hJX _ (hπΩ _)]
  show Dd true U' (G.τ.σ κ) (piF0 hG Set.univ (Gq' ((Qsl' * ((1 - χ') * Cl' + χ' * Cl' * (1 - χ')) * Ql')
      (piF0 hG Set.univ (Gq' (G.τ.transportL G.X v)))))) =
    G.τ.transportL G.X (Dd true U κ
      (piF0 hG Set.univ (Gq ((Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql) (piF0 hG Set.univ (Gq v))))))
  rw [step]
  exact (congrFun (G.D0_ball_transport hq hρd 1 _ (hπΩ _)) (G.τ.σ κ)).trans (GridMap.transportF1_apply G.τ G.X _ κ)

/-- **`𝒯⁵_{□,κ} = D_κT₅𝒢_□` at corresponding cubes**, for `R_d + 2P ≤ ρ_B`. -/
theorem gwT5_transport [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput) {U : Config N (SequenceAverages.N0 G.T)}
    {U' : Config N (SequenceAverages.N0 G.T')} {q : Cube G.T G.hM G.hR} (hq : G.CubeOK U U' q)
    (hρd : (G.Rd q.1 : ℤ) + 2 * ((G.S.L ^ (G.mw + (q.1 : ℕ)) : ℕ) : ℤ) ≤ G.ρB q.1) (κ : Fin 4)
    (hq₁ : (toDomainsDirichlet _ G.hM G.hR G.hD).InD q) (hq₂ : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD (G.cm q))
    (u : Form1 N (SequenceAverages.N0 G.T)) :
    gwT5 G.hme G.heM' G.hD' hG (G.τ.σ κ) U' hq₂ (G.τ.transportF1 G.X u) =
      G.τ.transportL G.X (gwT5 G.hme G.heM G.hD hG κ U hq₁ u) := by
  show Dd true U' (G.τ.σ κ) (gwT5op G.hme G.heM' G.hD' hG U' hq₂
      (gwG hG G.hM' G.hR' G.hme G.heM' G.hD' U' (G.cm q) (G.τ.transportF1 G.X u))) =
    G.τ.transportL G.X (Dd true U κ (gwT5op G.hme G.heM G.hD hG U hq₁ (gwG hG G.hM G.hR G.hme G.heM G.hD U q u)))
  rw [G.gwG_transport hG hq hρd u]
  exact G.gwT5op_transport hG hq hρd κ hq₁ hq₂ _

end WGrid

end GridMaps
end CoreLean
