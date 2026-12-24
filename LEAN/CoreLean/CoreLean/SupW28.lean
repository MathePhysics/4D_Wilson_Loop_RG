module

public import CoreLean.SupW27
public import CoreLean.SupWalksStatementT

@[expose] public section

/-! # `lem:sup-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9912–9917. The thresholds `m₀`, `e₀`, `m_w`, `a_w` are those of `scalar_walk_expansion_T`; the
number `c_w` is `cwOf` with `min(c_q, c_W)` in place of `c_q`, so that at the admissible quadruples the cone conditions
hold (`qgood1_small`, `2c_w ≤ c_q`) and the transports of the blocks near the cubes of the walks at most double the norms
(`Wf_double_small`, `c_w ≤ c_W`); `δ_sf = (3/8)δ_sf⁰`; `C_w = CwOf + BbOf·c₁(3/16)`, so that the chain of the transposed
terms at the rate `((7/8)δ_sf⁰ - 2ε)/2` has `Bc ≤ C_w/M_w`; `B_sf = 1` and `24C_n = B_max` bounds the constants
`6Le^{5δ_sf/2}B_w`, `c_vL²` and `JL` of the two families. The families are `supD_fam` and `supT_fam` with the averages,
in the form of the statement by `supD_cast`, `supT_cast`; the expansions are `supD_exp` (walk sums) and `supT_exp`
(transposed walk sums, `walkT_hasSum`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- **`lem:sup-walks`** (core l. 9912) at `Ω_D = 𝕋`. -/
theorem sup_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : SupWalksStatementT G := by
  intro R₀ _
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C₁, hC₁, hLip⟩ := PartitionUnity.prof_lip
  obtain ⟨C₂, hC₂, hSecond⟩ := PartitionUnity.prof_second
  have hCst0 := CwOf_pos R₀ N C₁ C₂
  obtain ⟨m₀A, e₀A, m_wA, hm₀A, hmwA, awA, hawA, hSum⟩ := walk_sums_at_config (N := N) R₀ G hGc hG hconn
  obtain ⟨m₀B, hm₀B, aB', haB', B₁, hB₁, hBnd⟩ :=
    walk_fieldNorm_bound (N := N) G hGc hG hconn R₀ hC₁ hLip hC₂ hSecond hCst0 hβ0.le hβ1
  obtain ⟨m₀F, hm₀F, aF, haF, hFr⟩ := frames_of_admissible (N := N) G hGc hG hconn R₀.L R₀.three_le_L
  obtain ⟨m₀H, hm₀H, aH, haH, hHolo⟩ := walk_holo (N := N) G hGc hG hconn R₀
  have hh1 : 1 ≤ hS R₀ := by unfold hS; have := R₀.three_le_L; omega
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small (N := N) G hGc (hS R₀) hh1
  obtain ⟨cW, hcW0, hcW⟩ := WalkLocalTransports.Wf_double_small (N := N) G hGc hconn (hS R₀) hh1
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hcf := cw_facts (L := (R₀.L : ℝ)) hL1 haF haB' haH (lt_min hcq hcW0)
  obtain ⟨hcw0, h864, h486F, h486B, h132, h18, hcqW, hα1⟩ := hcf
  set cw := cwOf (R₀.L : ℝ) aF aB' aH (min cq cW) with hcwdef
  have hcq' : 2 * cw ≤ cq := hcqW.trans (min_le_left _ _)
  have hcwW : cw ≤ cW := by have := hcqW.trans (min_le_right cq cW); linarith only [this, hcw0]
  have hL1' : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by have := R₀.three_le_L; omega)
  obtain ⟨mT, hmT⟩ := pow_unbounded_of_one_lt
    (max (max (R₀.toContSeq.r1 (3 / 8) (dsf0 R₀)) (R₀.toContSeq.r1 (7 / 16) (dsf0 R₀)))
      (max (R₀.toContSeq.r1 (3 / 16) (dsf0 R₀)) (1024 * R₀.L * Real.log R₀.L))) hL1'
  set Bw0 := BwOf R₀ N cw C₁ B₁ with hBw0def
  set cv := max 0 (scalarValueCoeff R₀ N (dsf0 R₀)) with hcvdef
  set J0 := JOf R₀ N cw C₁ with hJ0def
  set Bmax := 6 * (R₀.L : ℝ) * Real.exp (5 * (3 / 8 * dsf0 R₀ / 2)) * Bw0 +
    (cv * (R₀.L : ℝ) ^ 2 + J0 * R₀.L) + 1 with hBmaxdef
  set Cw' := CwOf R₀ N C₁ C₂ + BbOf R₀ N C₁ C₂ * R₀.toContSeq.c1 (3 / 16) (dsf0 R₀) with hCw'def
  have hBw00 : 0 ≤ Bw0 := le_max_left _ _
  have hcv0 : 0 ≤ cv := le_max_left _ _
  have hJ00 : 0 ≤ J0 := le_max_left _ _
  have hBb0 : 0 ≤ BbOf R₀ N C₁ C₂ := le_max_left _ _
  have hc316 := c1_nonnegS R₀ (3 / 16) (dsf0 R₀)
  have hD1 : 0 ≤ 6 * (R₀.L : ℝ) * Real.exp (5 * (3 / 8 * dsf0 R₀ / 2)) * Bw0 :=
    mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hBw00
  have hcvL0 : 0 ≤ cv * (R₀.L : ℝ) ^ 2 := mul_nonneg hcv0 (by positivity)
  have hJL0 : 0 ≤ J0 * (R₀.L : ℝ) := mul_nonneg hJ00 (by positivity)
  have hD2 : 0 ≤ cv * (R₀.L : ℝ) ^ 2 + J0 * R₀.L := add_nonneg hcvL0 hJL0
  have hBmax1 : 1 ≤ Bmax := by linarith only [hD1, hD2, hBmaxdef]
  have hBbc : 0 ≤ BbOf R₀ N C₁ C₂ * R₀.toContSeq.c1 (3 / 16) (dsf0 R₀) := mul_nonneg hBb0 hc316
  have hCw'pos : 0 < Cw' := by linarith only [hBbc, hCst0, hCw'def]
  have hCwCw' : CwOf R₀ N C₁ C₂ ≤ Cw' := by linarith only [hBbc, hCw'def]
  have hBs24 : 24 * (Bmax / 24) * 1 = Bmax := by ring
  refine ⟨max (max m₀A m₀B) (max m₀F m₀H), e₀A, max (max m_wA 3) mT, awA, cw, Bmax / 24, 1, Cw',
    3 / 8 * dsf0 R₀, hawA, hcw0, by linarith only [hBmax1], one_pos, hCw'pos,
    by have := dsf0_pos R₀; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmw hRe hnn hRM hsize RW hD
  intro 𝔔 a0c Gloc Δ Gp Jt good Mw 𝒟 lQ rQ p fac Lq Rq κi κo m
  -- the thresholds at `S`
  have hm₀A' : m₀A ≤ m' := le_trans (le_trans (le_max_left m₀A m₀B) (le_max_left _ _)) hm
  have hm₀B' : m₀B ≤ m' := le_trans (le_trans (le_max_right m₀A m₀B) (le_max_left _ _)) hm
  have hm₀F' : m₀F ≤ m' := le_trans (le_trans (le_max_left m₀F m₀H) (le_max_right _ _)) hm
  have hm₀H' : m₀H ≤ m' := le_trans (le_trans (le_max_right m₀F m₀H) (le_max_right _ _)) hm
  have hmwA' : m_wA ≤ S.mM := le_trans (le_trans (le_max_left m_wA 3) (le_max_left _ _)) hmw
  have hM₃ : 3 ≤ S.mM := le_trans (le_trans (le_max_right m_wA 3) (le_max_left _ _)) hmw
  have hmT' : mT ≤ S.mM := le_trans (le_max_right _ _) hmw
  have hm2 : 2 ≤ m' := hm₀B.trans hm₀B'
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hds : dsf0 S = dsf0 R₀ := dsf0_congr hSL
  have hR₀' : 21 * S.L ≤ S.L ^ (e - m') := by rw [show 21 * S.L = 21 * R₀.L by rw [hSL]]; exact hRe
  have hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l :=
    fun l => le_trans (by omega) (hnn l)
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by exact_mod_cast S.Lpos) _
  obtain ⟨hThr, hRM3, hLT⟩ := seq_facts R₀ S hSL hmT' hM₃ hT hRM hmT
  have hr38 : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hds, r1_congrL hSL]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hThr
  have hr716 : S.toContSeq.r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hds, r1_congrL hSL]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hThr
  have hr316 : S.toContSeq.r1 (3 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hds, r1_congrL hSL]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hThr
  have hlog : 1024 * (S.L : ℝ) * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [hLS]
    exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hThr
  have hε := eps_le S hlog
  have hSR : hS S = hS R₀ := by unfold hS; rw [hSL]
  have hLS1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hLS1
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hLS1
    have h2 : 21 * (S.L : ℝ) * 1 ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, hRM, hLS1]
  have hlog5 : 5 * Real.log S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 5 * Real.log S.L ≤ 1024 * (S.L : ℝ) * Real.log S.L :=
      mul_le_mul_of_nonneg_right (by linarith only [hLS1]) hlogL
    linarith only [h1, hlog]
  have hcone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U := fun ω Φ hΦ z hz =>
    cone_of_admissible (fun T hT => hQG T (hT.trans hSR)) hcq' hnn ω Φ hΦ z hz
  have hW2all := fun (ω : RWalk hD RW) (Φ : Quad S N)
      (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (z : Cube S hM hR)
      (hz : (z, 0) ∈ ω.cubes) => adm_W2 hcwW (hcW S hSR hnn) ω Φ hΦ z hz
  have hQGall := fun (ω : RWalk hD RW) (Φ : Quad S N)
      (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (z : Cube S hM hR)
      (hz : (z, 0) ∈ ω.cubes) => adm_QG hcone ω Φ hΦ z hz
  have h864S : 864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 := by rw [hLS]; exact h864
  have h486FS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aF := by rw [hLS]; exact h486F
  have h486BS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aB' := by rw [hLS]; exact h486B
  have h18S : 18 * (S.L : ℝ) ^ 2 * (2 * cw) ≤ aH := by rw [hLS]; exact h18
  have hαS : alphaW S cw ≤ 1 := by unfold alphaW; rw [hLS]; exact hα1
  have hN' := card_scalar_dirichlet_adjacent_le hM hR hD
  have hcondS : 2 * (((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ)) : ℝ) * Cw' ≤ (S.L : ℝ) ^ S.mM := by
    have e : (((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ)) : ℝ) = (5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4 := by
      push_cast; ring
    rw [e]; exact hsize
  have hCwS : CwOf S N C₁ C₂ = CwOf R₀ N C₁ C₂ := CwOf_congr hSL N C₁ C₂
  have hHoloS : ∀ (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l)) (U : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
      (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))),
      (∀ w, LieCQuad G (v + φ w)) →
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw)
        (scalarWalk hD RW (wideDom_univ S) q l hq hc).X (Quad.move U v) →
      AnalyticAt ℂ (fun w => LinearMap.toContinuousLinearMap
        ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • WalksG.walkTerm
          (DeltaS S.toDomSeq (Quad.move U (v + φ w)).U (Wf S (Quad.move U (v + φ w)).U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
            (scalarCubeOp hM hR hme heM hD (Quad.move U (v + φ w)).U r)) q l)) 0 := by
    intro q l hq hc U v W _ _ φ hφ hadm
    exact hHolo S hSL hM hR hme heM hM₃ he hm₀H' hRe hD cw hcw0 h132 h18S RW q l hq hc U v φ hφ hadm
  have hSumΦ : ∀ Φ : Quad S N, WalkConfig G S Set.univ awA Φ.U → ∀ f,
      HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
        WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
          (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
          j.1.1 j.1.2 f)
        (cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) f) :=
    fun Φ hW f => by
      have h := hSum S hSL hM hR hme heM hT he hm₀A' he₀ hmwA' hRe hnn hRM hD Φ.U hW 1 f
      simpa only [one_smul] using h
  -- the constants of the family of `𝒟G'_ω`
  have hCwle : Cw S N (dsf0 S) (alphaW S cw) C₁ C₂ ≤ |Cw S N (dsf0 S) 1 C₁ C₂| :=
    (Cw_mono S hαS C₁ C₂ hC₂).trans (le_abs_self _)
  have hc1 := (Cw_c1_le_CwOf S N hαS hC₂ (a := 7 / 16) (Or.inl rfl)).trans hCwS.le
  have hc2 := (Cw_c1_le_CwOf S N hαS hC₂ (a := 3 / 8) (Or.inr (Or.inl rfl))).trans hCwS.le
  have hc3 : bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤
      CwOf R₀ N C₁ C₂ := by
    rw [bSE_eq, div_mul_cancel₀ _ hMpos.ne']
    exact (bSEb_c1_le_CwOf S N C₁ C₂).trans hCwS.le
  have hF : ffConst S N (alphaW S cw) C₁ B₁ ≤ Bw0 := by
    rw [hBw0def, ← BwOf_congr hSL]
    exact (ffConst_le S N _ C₁ B₁).trans (le_max_right _ _)
  have ht : |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤
      Cw' / (S.L : ℝ) ^ S.mM := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((absCw_c1_le_CwOf S N C₁ C₂).trans hCwS.le).trans hCwCw') hMpos.le
  have ht0 : 0 ≤ |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) :=
    mul_nonneg (div_nonneg (abs_nonneg _) hMpos.le) (c1_nonnegS S _ _)
  have hr : 3 / 8 * dsf0 R₀ / 2 ≤ 3 / 8 * dsf0 S / 2 := by rw [hds]
  have hδ0 : 0 ≤ 3 / 8 * dsf0 R₀ / 2 := by have := dsf0_pos R₀; positivity
  have hBsS : 6 * S.L * Real.exp (5 * (3 / 8 * dsf0 R₀ / 2)) * Bw0 ≤ 24 * (Bmax / 24) * 1 := by
    rw [hBs24, hLS]; linarith only [hBmaxdef, hD2]
  -- the constants of the family of `G'^T_ω𝒟'`
  have hB : 0 ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := div_nonneg (le_max_left _ _) hMpos.le
  have hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := by
    rw [bSE_eq]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hMpos.le
  have hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) (alphaW S cw) C₁ 0 ≤ JOf S N cw C₁ :=
    (mul_le_mul_of_nonneg_left (Cuw1_le S N _ _ C₁) (Real.sqrt_nonneg _)).trans (le_max_right _ _)
  have hds0 := dsf0_pos S
  have hρε2 : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by
    linarith only [hε, hds0]
  have hsum2 : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤
      S.toContSeq.c1 (3 / 16) (dsf0 S) := fun x =>
    (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (show 3 / 8 * dsf0 S / 2 ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 by
        linarith only [hε, hds0]) (S.dF_nonneg _ _)))).trans (hsum_i S hr316 x)
  have hδr2 : 3 / 8 * dsf0 R₀ / 2 ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 := by
    rw [← hds]; linarith only [hε, hds0]
  have hθ0 : 0 ≤ Cw' / (S.L : ℝ) ^ S.mM := div_nonneg hCw'pos.le hMpos.le
  have hθ2 : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤ Cw' / (S.L : ℝ) ^ S.mM := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    rw [BbOf_congr hSL, CoreLean.SFBounds.c1_congr hSL, hds]
    linarith only [hCw'def, hCst0]
  have hcvS : max 0 (scalarValueCoeff S N (dsf0 S)) = cv := by rw [hcvdef, hds, scalarValueCoeff_congr hSL]
  have hJS : JOf S N cw C₁ = J0 := JOf_congr hSL N cw C₁
  have hAI : max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 ≤ 24 * (Bmax / 24) * 1 := by
    rw [hBs24, hcvS, hLS]; linarith only [hBmaxdef, hD1, hJL0]
  have hAD : JOf S N cw C₁ * S.L ≤ 24 * (Bmax / 24) * 1 := by
    rw [hBs24, hJS, hLS]; linarith only [hBmaxdef, hD1, hcvL0]
  have hcvS0 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) := le_max_left _ _
  have hJS0 : 0 ≤ JOf S N cw C₁ := le_max_left _ _
  have hPI : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) *
      (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) ≤ 24 * (Bmax / 24) * 1 * (Cw' / (S.L : ℝ) ^ S.mM) := by
    have hA0 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 := mul_nonneg hcvS0 (by positivity)
    calc _ ≤ Cw' / (S.L : ℝ) ^ S.mM * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hθ2 hA0
      _ ≤ Cw' / (S.L : ℝ) ^ S.mM * (24 * (Bmax / 24) * 1) := mul_le_mul_of_nonneg_left hAI hθ0
      _ = _ := by ring
  have hPD : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) * (JOf S N cw C₁ * S.L) ≤
      24 * (Bmax / 24) * 1 * (Cw' / (S.L : ℝ) ^ S.mM) := by
    have hA0 : 0 ≤ JOf S N cw C₁ * S.L := mul_nonneg hJS0 (Nat.cast_nonneg _)
    calc _ ≤ Cw' / (S.L : ℝ) ^ S.mM * (JOf S N cw C₁ * S.L) := mul_le_mul_of_nonneg_right hθ2 hA0
      _ ≤ Cw' / (S.L : ℝ) ^ S.mM * (24 * (Bmax / 24) * 1) := mul_le_mul_of_nonneg_left hAD hθ0
      _ = _ := by ring
  have hZI : max 0 (scalarValueCoeff S N (dsf0 S)) ≤ 24 * (Bmax / 24) * 1 :=
    (le_mul_of_one_le_right hcvS0 (one_le_pow₀ hLS1)).trans hAI
  have hFrS := fun (ω : RWalk hD RW) (Φ : Quad S N)
      (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ) (c' : Cube S hM hR × ℕ)
      (hc' : c' ∈ ω.cubes) (hc0 : c'.2 = 0) =>
    hFr S hSL hM hR hme heM he hm₀F' hRe hT hRM hr38 hD cw hcw0 h864S h486FS RW ω Φ hΦ c' hc' hc0
  refine ⟨⟨fun j => scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_, ?_⟩,
    ⟨fun j => scalarWalkRev hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_, ?_⟩⟩
  · exact supD_cast hme heM (supD_fam hme heM G hD hM₃ hm2 he hR₀' hn2 hnn hRM2 hlog5 RW (1 / 2) cw 𝒟 lQ rQ hN'
      (ffConst_nonneg S N _ C₁ hB₁) hF ht0 ht hr hδ0 hBsS hCw'pos.le hcondS
      (fun q l hq hc Φ hΦ f y hy => hBnd S hSL hM hR hme heM hM₃ he hm₀B' hRe hT hRM hr38 hr716
        (c := S.toContSeq.c1 (3 / 16) (dsf0 S)) (hsum_i S hr316) hD cw hcw0 h864S h486BS (abs_nonneg _) hCwle
        hc1 hc2 hc3 RW q l hq hc Φ hΦ f y hy)
      hFrS hHoloS hcone hW2all hQGall)
  · exact fun Φ hg => supD_exp hme heM hD 𝒟 lQ rQ Φ (hSumΦ Φ hg.2)
  · exact supT_cast hme heM (supT_fam hme heM G hD hM₃ hm2 he hR₀' hn2 hnn RW cw 𝒟 lQ rQ hC₁ hLip hC₂ hSecond hB
      hCoef (le_max_left _ _) hJ hρε2 hsum2 hδ0 hδr2 hθ2 hPI hPD hZI hAD hN' hCw'pos.le hcondS hFrS hHoloS hcone
      hW2all hQGall)
  · exact fun Φ hg => supT_exp hme heM hD 𝒟 lQ rQ Φ (walkT_hasSum hme heM hD Φ.U _ (cinv_transpP _ Φ.U)
      (hSumΦ Φ hg.2))

end CoreLean.WalkFamilies
