module

public import CoreLean.TW23
public import CoreLean.TW2
public import CoreLean.SupW22

@[expose] public section

/-! # `lem:transposed-walks` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 10105–10166. The thresholds are those of `scalar_walk_expansion_T` together with those of the
Laplacian of the walk terms (`walk_lap_bound`), of the identity at the quadruples of `𝔔_w(□, 0)` (`identity_iii`), and of
the transports of the blocks (`Wf_double_small`); `c_w` is chosen below all of them (`cw_facts` with the minima of the
numbers). The constant `C_t` is the largest of `1`, `C''_w = C_w + B_bc₁(3/16)`, and twice the constants `B_w + C_Δ`,
`B^{Id}_w`, `B^{(3)}_w` of the three families (`TW23`), all uniform in the sequences with the same `L`; the families are
`family_iL`, `family_ii_id`, `family_iii` with `θ = C''_w/M_w`, and the expansions are `walk_sums_at_config` and
`walkT_hasSum`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- **`lem:transposed-walks`** (core l. 10105) at `Ω_D = 𝕋`. -/
theorem transposed_walks_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : TransposedWalksStatementT G := by
  intro R₀ _ β hβ0 hβ1
  obtain ⟨C₁, hC₁, hLip⟩ := PartitionUnity.prof_lip
  obtain ⟨C₂, hC₂, hSecond⟩ := PartitionUnity.prof_second
  have hCst0 := CwOf_pos R₀ N C₁ C₂
  obtain ⟨m₀A, e₀A, m_wA, hm₀A, hmwA, awA, hawA, hSum⟩ := walk_sums_at_config (N := N) R₀ G hGc hG hconn
  obtain ⟨m₀B, hm₀B, aB', haB', B₁, hB₁, hBnd⟩ :=
    walk_fieldNorm_bound (N := N) G hGc hG hconn R₀ hC₁ hLip hC₂ hSecond hCst0 hβ0.le hβ1
  obtain ⟨m₀L, hm₀L, aL, haL, hLapB⟩ := walk_lap_bound (N := N) G hGc hG hconn R₀ hC₁ hLip hC₂ hSecond hCst0
  obtain ⟨m₀F, hm₀F, aF, haF, hFr⟩ := frames_of_admissible (N := N) G hGc hG hconn R₀.L R₀.three_le_L
  obtain ⟨m₀I, hm₀I, aI, haI, hId⟩ := identity_iii (N := N) G hGc hG hconn R₀.L R₀.three_le_L
  obtain ⟨m₀H, hm₀H, aH, haH, hHolo⟩ := walk_holo (N := N) G hGc hG hconn R₀
  have hh1 : 1 ≤ hS R₀ := by unfold hS; have := R₀.three_le_L; omega
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small (N := N) G hGc (hS R₀) hh1
  obtain ⟨cW, hcW0, hWd⟩ := WalkLocalTransports.Wf_double_small (N := N) G hGc hconn (hS R₀) hh1
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have haF' : 0 < min (min aF aL) aI := lt_min (lt_min haF haL) haI
  have hcq' : 0 < min cq cW := lt_min hcq hcW0
  have hcf := cw_facts (L := (R₀.L : ℝ)) hL1 haF' haB' haH hcq'
  obtain ⟨hcw0, h864, h486F, h486B, h132, h18, hcqW, hα1⟩ := hcf
  have hL1' : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by have := R₀.three_le_L; omega)
  obtain ⟨mT, hmT⟩ := pow_unbounded_of_one_lt
    (max (max (R₀.toContSeq.r1 (3 / 8) (dsf0 R₀)) (R₀.toContSeq.r1 (7 / 16) (dsf0 R₀)))
      (max (R₀.toContSeq.r1 (3 / 16) (dsf0 R₀)) (1024 * R₀.L * Real.log R₀.L))) hL1'
  set cw := cwOf (R₀.L : ℝ) (min (min aF aL) aI) aB' aH (min cq cW) with hcwdef
  set Cw2 := CwOf R₀ N C₁ C₂ + BbOf R₀ N C₁ C₂ * R₀.toContSeq.c1 (3 / 16) (dsf0 R₀) with hCw2
  set BiL := BwiLOf R₀ N cw C₁ C₂ B₁ with hBiL
  set BId := BwIdOf R₀ N cw β C₁ C₂ with hBId
  set B3 := Bw3Of R₀ N cw β C₁ C₂ with hB3
  have hBb0 := le_max_left 0 (bSEb R₀ N (dsf0 R₀) C₁ C₂)
  have hc10 := c1_nonnegS R₀ (3 / 16) (dsf0 R₀)
  have hCw2pos : 0 < Cw2 := by
    have : 0 ≤ BbOf R₀ N C₁ C₂ * R₀.toContSeq.c1 (3 / 16) (dsf0 R₀) := mul_nonneg hBb0 hc10
    linarith
  refine ⟨max (max (max m₀A m₀B) (max m₀F m₀H)) (max m₀L m₀I), e₀A, max (max m_wA 3) mT, awA, cw,
    max (max 1 Cw2) (max (2 * BiL) (max (2 * BId) (2 * B3))), 3 / 8 * dsf0 R₀, hawA, hcw0,
    le_trans (le_max_left _ _) (le_max_left _ _), by have := dsf0_pos R₀; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmw hRe hnn hRM hsize RW hD
  intro 𝔔 a0c Gloc Δ Glat H J good F0 E3 emb psi LapC
  -- the thresholds at `S`
  have hm₀A' : m₀A ≤ m' :=
    le_trans (le_trans (le_trans (le_max_left m₀A m₀B) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm₀B' : m₀B ≤ m' :=
    le_trans (le_trans (le_trans (le_max_right m₀A m₀B) (le_max_left _ _)) (le_max_left _ _)) hm
  have hm₀F' : m₀F ≤ m' :=
    le_trans (le_trans (le_trans (le_max_left m₀F m₀H) (le_max_right _ _)) (le_max_left _ _)) hm
  have hm₀H' : m₀H ≤ m' :=
    le_trans (le_trans (le_trans (le_max_right m₀F m₀H) (le_max_right _ _)) (le_max_left _ _)) hm
  have hm₀L' : m₀L ≤ m' := le_trans (le_trans (le_max_left m₀L m₀I) (le_max_right _ _)) hm
  have hm₀I' : m₀I ≤ m' := le_trans (le_trans (le_max_right m₀L m₀I) (le_max_right _ _)) hm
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
  have hcone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U := fun ω Φ hΦ z hz =>
    cone_of_admissible (fun T hT => hQG T (hT.trans hSR)) (hcqW.trans (min_le_left _ _)) hnn ω Φ hΦ z hz
  have hcwW : cw ≤ cW := by
    have := hcqW.trans (min_le_right cq cW)
    linarith
  have hWadm : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl z 4 →
        ∀ (x : Site (SequenceAverages.N0 S)) (Z : Matrix (Fin N) (Fin N) ℂ),
          ‖Ad (Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun ω Φ hΦ z hz =>
    adm_W2 hcwW (fun h1 h2 h3 h4 U h5 y hy h6 h7 x Z => hWd S hSR hnn h1 h2 h3 h4 U h5 y hy h6 h7 x Z) ω Φ hΦ z hz
  have h864S : 864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 := by rw [hLS]; exact h864
  have h486FS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aF := by
    rw [hLS]; exact h486F.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h486LS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aL := by
    rw [hLS]; exact h486F.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h486IS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aI := by
    rw [hLS]; exact h486F.trans (min_le_right _ _)
  have h486BS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aB' := by rw [hLS]; exact h486B
  have h18S : 18 * (S.L : ℝ) ^ 2 * (2 * cw) ≤ aH := by rw [hLS]; exact h18
  have hαS : alphaW S cw ≤ 1 := by unfold alphaW; rw [hLS]; exact hα1
  have hN' := card_scalar_dirichlet_adjacent_le hM hR hD
  -- the constants at `S`
  set Ct := max (max 1 Cw2) (max (2 * BiL) (max (2 * BId) (2 * B3))) with hCtdef
  have hCwS : CwOf S N C₁ C₂ = CwOf R₀ N C₁ C₂ := CwOf_congr hSL N C₁ C₂
  have hCw2S : Cw2 = CwOf S N C₁ C₂ + BbOf S N C₁ C₂ * S.toContSeq.c1 (3 / 16) (dsf0 S) := by
    rw [hCw2, hCwS, BbOf_congr hSL, CoreLean.SFBounds.c1_congr hSL, hds]
  have hCw2Ct : Cw2 ≤ Ct := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcondS : 2 * (((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ)) : ℝ) * Cw2 ≤ (S.L : ℝ) ^ S.mM := by
    have e : (((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ)) : ℝ) = (5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4 := by
      push_cast; ring
    rw [e]
    have hpos : 0 ≤ 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (S.L : ℝ) + 3) ^ 4) := by positivity
    exact (mul_le_mul_of_nonneg_left hCw2Ct hpos).trans hsize
  have hCw2S0 : 0 ≤ Cw2 := hCw2pos.le
  have hCwle2 : CwOf S N C₁ C₂ ≤ Cw2 := by
    rw [hCw2S]
    have hb : (0 : ℝ) ≤ BbOf S N C₁ C₂ := le_max_left _ _
    have := mul_nonneg hb (c1_nonnegS S (3 / 16) (dsf0 S))
    linarith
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
  have hFrS : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ c' ∈ ω.cubes, c'.2 = 0 → ∃ V : Config N (SequenceAverages.N0 S),
        (∀ ν x, x ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 →
          x + unit _ ν ∈ tcube S c'.1.1 (cubeC hM hR (q := c'.1)) 5 → Φ.U ν x = V ν x) ∧
        RetainedScalarWalkData S hM hR hme heM hD V (alphaW S cw) ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
        CubeFrame hM hR hme heM hD Φ.U (alphaW S cw) c'.1 := fun ω Φ hΦ c' hc' hc0 =>
    hFr S hSL hM hR hme heM he hm₀F' hRe hT hRM hr38 hD cw hcw0 h864S h486FS RW ω Φ hΦ c' hc' hc0
  -- the output constants of the transposed walk terms
  have hB : 0 ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := div_nonneg (le_max_left _ _) hMpos.le
  have hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := by
    rw [bSE_eq]
    exact div_le_div_of_nonneg_right (le_max_right _ _) hMpos.le
  have hK0 : 0 ≤ KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := div_nonneg (le_max_left _ _) hMpos.le
  have hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤
      KtIdOf S N cw β C₁ :=
    (terminalId_le S N (alphaW_nonneg S hcw0.le) hβ0 hβ1 (by positivity) zero_le_one).trans (le_max_right _ _)
  have hds0 := dsf0_pos S
  have hθ : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤ Cw2 / (S.L : ℝ) ^ S.mM := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hMpos.le
    rw [hCw2S]
    have := (CwOf_pos S N C₁ C₂).le
    linarith
  have hδ0' : 0 ≤ 3 / 8 * dsf0 R₀ / 2 := by have := dsf0_pos R₀; positivity
  have hCwR : CwOf R₀ N C₁ C₂ ≤ Cw2 := hCwS ▸ hCwle2
  have hFat : ∀ Φ : Quad S N, good Φ → ∀ f, HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD)
      (toDomainsDirichlet S hM hR hD).InD =>
      WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
        j.1.1 j.1.2 f) (cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U
          (Wf S Φ.U)) f) := fun Φ hgood f => by
    have h := hSum S hSL hM hR hme heM hT he hm₀A' he₀ hmwA' hRe hnn hRM hD Φ.U hgood.2 1 f
    simpa only [one_smul] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) the walks of `G'` with their Laplacians
    refine ⟨fun j => scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_⟩
    intro K
    have hCwle : Cw S N (dsf0 S) (alphaW S cw) C₁ C₂ ≤ |Cw S N (dsf0 S) 1 C₁ C₂| :=
      (Cw_mono S hαS C₁ C₂ hC₂).trans (le_abs_self _)
    have hc1 := (Cw_c1_le_CwOf S N hαS hC₂ (a := 7 / 16) (Or.inl rfl)).trans hCwS.le
    have hc2 := (Cw_c1_le_CwOf S N hαS hC₂ (a := 3 / 8) (Or.inr (Or.inl rfl))).trans hCwS.le
    have hc3 : bSE S S N (dsf0 S) C₁ C₂ * (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤
        CwOf R₀ N C₁ C₂ := by
      rw [bSE_eq, div_mul_cancel₀ _ hMpos.ne']
      exact (bSEb_c1_le_CwOf S N C₁ C₂).trans hCwS.le
    have hF : ffConst S N (alphaW S cw) C₁ B₁ ≤ BwOf R₀ N cw C₁ B₁ := by
      rw [← BwOf_congr hSL]
      exact (ffConst_le S N _ C₁ B₁).trans (le_max_right _ _)
    have hFl : LapCoefB S N (alphaW S cw) C₁ C₂ = LapCoefB R₀ N (alphaW R₀ cw) C₁ C₂ := by
      rw [LapCoefB_congr hSL, alphaW_congr hSL]
    have hFFl : ffConst S N (alphaW S cw) C₁ B₁ + LapCoefB S N (alphaW S cw) C₁ C₂ ≤ BiL := by
      rw [hFl, hBiL]; unfold BwiLOf; linarith
    have ht : |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤
        Cw2 / (S.L : ℝ) ^ S.mM := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (((absCw_c1_le_CwOf S N C₁ C₂).trans hCwS.le).trans hCwR) hMpos.le
    have ht0 : 0 ≤ |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) :=
      mul_nonneg (div_nonneg (abs_nonneg _) hMpos.le) (c1_nonnegS S _ _)
    have hr : 3 / 8 * dsf0 R₀ / 2 ≤ 3 / 8 * dsf0 S / 2 := by rw [hds]
    have hfam := family_iL hme heM G hD hM₃ hm2 he hR₀' hn2 RW β cw hN' (ffConst_nonneg S N _ C₁ hB₁)
      (LapCoefB_nonneg S N _ C₁ C₂) hFFl ht0 ht hr hCw2S0 hcondS
      (fun q l hq hc Φ hΦ f y hy => hBnd S hSL hM hR hme heM hM₃ he hm₀B' hRe hT hRM hr38 hr716
        (c := S.toContSeq.c1 (3 / 16) (dsf0 S)) (hsum_i S hr316) hD cw hcw0 h864S h486BS (abs_nonneg _) hCwle
        hc1 hc2 hc3 RW q l hq hc Φ hΦ f y hy)
      (fun q l hq hc Φ hΦ f y hy => by
        refine (hLapB S hSL hM hR hme heM hM₃ he hm₀L' hRe hT hRM hr38 hr716
          (c := S.toContSeq.c1 (3 / 16) (dsf0 S)) (hsum_i S hr316) hD cw hcw0 h864S h486LS (abs_nonneg _) hCwle
          hc1 hc2 hc3 RW q l hq hc Φ hΦ f y hy).trans ?_
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (lapCoef_le S N (alphaW_nonneg S hcw0.le) hC₂) (pow_nonneg ht0 _)) ?_
        exact Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _))
      hHoloS hcone
    refine ⟨⟨_, hfam.mono_const ?_⟩, ?_⟩
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · intro Φ hgood f
      exact hSum S hSL hM hR hme heM hT he hm₀A' he₀ hmwA' hRe hnn hRM hD Φ.U hgood.2 (a0c ^ 2) f
  · -- (ii) the transposed walks with the identity source
    refine ⟨fun j => scalarWalkRev hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_⟩
    intro K
    have hρε2 : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) := by
      linarith only [hε, hds0]
    have hδσ2 : 3 / 8 * dsf0 R₀ / 2 ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 := by
      rw [← hds]; linarith only [hε, hds0]
    have hsum2 : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
        2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ S.toContSeq.c1 (3 / 16) (dsf0 S) :=
      fun x => hsum_316 hr316 (by linarith only [hε, hds0]) x
    have hBIdS : BwIdOf S N cw β C₁ C₂ = BId := BwIdOf_congr hSL N cw β C₁ C₂
    have hPos2 : (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM + 96 * (S.L : ℝ) ^ 2 * (KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM *
        Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * (BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM))) *
        (S.toContSeq.c1 (3 / 16) (dsf0 S) * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) ≤
        BwIdOf S N cw β C₁ C₂ * (Cw2 / (S.L : ℝ) ^ S.mM) :=
      (hPosId_of N cw β C₁ C₂).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCwle2 hMpos.le) (BwIdOf_nonneg N cw β C₁ C₂))
    have hZero2 := ZIdOf_le_BwId (S := S) N cw β C₁ C₂
    unfold ZIdOf at hZero2
    have hfam := family_ii_id hme heM G hD hLT hRM3 hM₃ hm2 he hR₀' hn2 RW cw hC₁ hLip hC₂ hSecond hβ0 hβ1 hB hCoef
      hK0 (hK_bound S N hcw0.le hβ0 hβ1 hC₂) (le_max_left _ _) hKt hρε2 hsum2 hδ0' hδσ2 hθ hPos2 hZero2 hN'
      hCw2S0 hcondS hFrS hHoloS hcone
    refine ⟨⟨_, hfam.mono_const ?_⟩, ?_⟩
    · rw [hBIdS]
      exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    · intro Φ hgood k
      have hT := walkT_hasSum hme heM hD Φ.U _ (cinv_transpP _ Φ.U) (hFat Φ hgood) k
      have z2 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
          (0 : Form2 N (SequenceAverages.N0 S))) 0 := hasSum_zero
      have z1 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
          (0 : Form1 N (SequenceAverages.N0 S))) 0 := hasSum_zero
      have h2 := z2.prodMk ((hT.const_smul (a0c ^ 2)).prodMk z1)
      convert h2 using 1
      · funext j
        rfl
      · rfl
  · -- (iii) the identity
    intro q Φ hq hΦ f
    exact hId S hSL hM hR hme heM he hm₀I' hRe hT hRM hr38 hD cw hcw0 h864S h486IS q Φ hq hΦ f
  · -- (iii) the family
    refine ⟨fun j => scalarWalkRev hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_⟩
    intro K
    set lam := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hlam
    have hρε3 : 0 < (7 / 8 * dsf0 S - 3 * lam) - lam := by linarith only [hε, hds0]
    have hδσ3 : 3 / 8 * dsf0 R₀ / 2 ≤ ((7 / 8 * dsf0 S - 3 * lam) - lam) / 2 := by
      rw [← hds]; linarith only [hε, hds0]
    have hsum3 : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-(((7 / 8 * dsf0 S - 3 * lam) - lam) / 2 * S.dF x.1 z.1)) ≤
        S.toContSeq.c1 (3 / 16) (dsf0 S) :=
      fun x => hsum_316 hr316 (by linarith only [hε, hds0]) x
    have hB3S : Bw3Of S N cw β C₁ C₂ = B3 := Bw3Of_congr hSL N cw β C₁ C₂
    have hPos3 := (hPos3_of (S := S) N cw β C₁ C₂).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hCwle2 hMpos.le) (Bw3Of_nonneg N cw β C₁ C₂))
    have hfam := family_iii hme heM G hD hLT hRM3 hM₃ hm2 he hR₀' hn2 RW cw hC₁ hLip hC₂ hSecond hβ0 hβ1 hB hCoef
      hK0 (hK_bound S N hcw0.le hβ0 hβ1 hC₂) (le_max_left _ _) hKt (ρ := 7 / 8 * dsf0 S - 3 * lam) (ε := lam)
      rfl rfl hρε3 hsum3 hδ0' hδσ3 hθ hPos3 (hZero3_of N cw β C₁ C₂) hN' hCw2S0 hcondS hFrS hWadm hHoloS hcone
    refine ⟨⟨_, hfam.mono_const ?_⟩, ?_⟩
    · rw [hB3S]
      exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    · intro Φ hgood s _ _
      have hT := walkT_hasSum hme heM hD Φ.U _ (cinv_transpP _ Φ.U) (hFat Φ hgood) (LapM Φ.U s.2.1)
      have z2 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
          (0 : Form2 N (SequenceAverages.N0 S))) 0 := hasSum_zero
      have z1 : HasSum (fun _ : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
          (0 : Form1 N (SequenceAverages.N0 S))) 0 := hasSum_zero
      have h2 := z2.prodMk (hT.prodMk z1)
      convert h2 using 1
      · funext j
        rfl
      · rfl

end CoreLean.WalkFamilies
