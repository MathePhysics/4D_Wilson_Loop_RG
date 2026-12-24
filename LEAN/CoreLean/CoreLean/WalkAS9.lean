module

public import CoreLean.WalkAS1
public import CoreLean.WalkAS6
public import CoreLean.WalkAS8
public import CoreLean.WalkTA8b
public import CoreLean.WalkW2Holo
public import CoreLean.ScalarWalkExpansionStatementT

@[expose] public section

/-! # `lem:scalar-walk-expansion` at `Ω_D = 𝕋`

BALABAN_CORE.tex, l. 9815–9829. The thresholds `m₀`, `e₀`, `m_w`, `a_w` and the number `c_w` are those of the walk
sums (`walk_sums_at_config`), of the bound of the walk terms (`walk_fieldNorm_bound`), of the frames
(`frames_of_admissible`), of the holomorphy (`walk_holo`), and of the cone conditions (`qgood1_small`); `m_w` is also
large enough that `L^{m_w}` exceeds the thresholds `r₁` of the sums over `𝐁` and `1024L log L`. The constants
`C_w`, `B_w`, `B''_w` and `δ₀ = (3/8)dsf0` are those of `WalkAS7` at the reference sequence, equal to those at every
sequence with the same `L`. The two families are `family_i` and `family_ii`, and the expansions are
`walk_sums_at_config` and `transposed_hasSum`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

/-- The size conditions at a sequence with `m_M ≥ m_T`, `L^{m_T} > Thr`. -/
lemma seq_facts (R₀ S : SeqDom) (hSL : S.L = R₀.L) {mT : ℕ} (hmT' : mT ≤ S.mM) (hM₃ : 3 ≤ S.mM)
    (hT : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hRM : 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {Thr : ℝ}
    (hmT : Thr < (R₀.L : ℝ) ^ mT) :
    Thr ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧ 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
      10 < S.L ^ S.mT := by
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hMpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM := pow_pos (by linarith) _
  have h1 : (R₀.L : ℝ) ^ mT ≤ (S.L : ℝ) ^ S.mM := by rw [← hLS]; exact pow_le_pow_right₀ hL1S hmT'
  have h2 : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR1 : (1 : ℝ) ≤ S.R := by exact_mod_cast S.one_le_R
    push_cast
    exact le_mul_of_one_le_left hMpos.le hR1
  have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1S hM₃
  have h4 : 8 * (S.L : ℝ) ^ 3 ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := by
    have : 8 * (S.L : ℝ) ^ S.mM ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM :=
      mul_le_mul_of_nonneg_right (by linarith) hMpos.le
    linarith
  refine ⟨hmT.le.trans (h1.trans h2), h4.trans hRM, ?_⟩
  have := Nat.one_le_pow S.mM S.L S.Lpos
  omega

/-- **`lem:scalar-walk-expansion`** (core l. 9815) at `Ω_D = 𝕋`. -/
theorem scalar_walk_expansion_T (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : ScalarWalkExpansionStatementT G := by
  intro R₀ _ β hβ0 hβ1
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
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hcf := cw_facts (L := (R₀.L : ℝ)) hL1 haF haB' haH hcq
  obtain ⟨hcw0, h864, h486F, h486B, h132, h18, hcq', hα1⟩ := hcf
  have hL1' : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by have := R₀.three_le_L; omega)
  obtain ⟨mT, hmT⟩ := pow_unbounded_of_one_lt
    (max (max (R₀.toContSeq.r1 (3 / 8) (dsf0 R₀)) (R₀.toContSeq.r1 (7 / 16) (dsf0 R₀)))
      (max (R₀.toContSeq.r1 (3 / 16) (dsf0 R₀)) (1024 * R₀.L * Real.log R₀.L))) hL1'
  refine ⟨max (max m₀A m₀B) (max m₀F m₀H), e₀A, max (max m_wA 3) mT, awA, cwOf (R₀.L : ℝ) aF aB' aH cq,
    BwOf R₀ N (cwOf (R₀.L : ℝ) aF aB' aH cq) C₁ B₁, BwiiOf R₀ N (cwOf (R₀.L : ℝ) aF aB' aH cq) β C₁ C₂,
    CwOf R₀ N C₁ C₂, 3 / 8 * dsf0 R₀, hawA, hcw0, le_max_left _ _, BwiiOf_nonneg R₀ N _ β C₁ C₂, hCst0,
    by have := dsf0_pos R₀; positivity, ?_⟩
  intro S hSL hM hR e m' hme heM hT he hm he₀ hmw hRe hnn hRM hsize RW hD
  intro 𝔔 a0c Gloc Δ Gp Jt good Mw
  set cw := cwOf (R₀.L : ℝ) aF aB' aH cq with hcwdef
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
  have hcone : ∀ (ω : RWalk hD RW) (Φ : Quad S N),
      Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) ω.X Φ →
      ∀ z : Cube S hM hR, (z, 0) ∈ ω.cubes → ConeHyp (hM := hM) (hR := hR) z Φ.U := fun ω Φ hΦ z hz =>
    cone_of_admissible (fun T hT => hQG T (hT.trans hSR)) hcq' hnn ω Φ hΦ z hz
  have h864S : 864 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ 1 := by rw [hLS]; exact h864
  have h486FS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aF := by rw [hLS]; exact h486F
  have h486BS : 486 * (S.L : ℝ) ^ 6 * (2 * cw) ≤ aB' := by rw [hLS]; exact h486B
  have h18S : 18 * (S.L : ℝ) ^ 2 * (2 * cw) ≤ aH := by rw [hLS]; exact h18
  have hαS : alphaW S cw ≤ 1 := by unfold alphaW; rw [hLS]; exact hα1
  have hN' := card_scalar_dirichlet_adjacent_le hM hR hD
  have hcondS : 2 * (((5 ^ 4 + 3 ^ 4 + (2 * S.L + 3) ^ 4 : ℕ)) : ℝ) * CwOf R₀ N C₁ C₂ ≤ (S.L : ℝ) ^ S.mM := by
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
  constructor
  · -- (i) the walks of `G'`
    refine ⟨fun j => scalarWalk hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_⟩
    intro K
    refine ⟨?_, ?_⟩
    · have hCwle : Cw S N (dsf0 S) (alphaW S cw) C₁ C₂ ≤ |Cw S N (dsf0 S) 1 C₁ C₂| :=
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
      have ht : |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) ≤
          CwOf R₀ N C₁ C₂ / (S.L : ℝ) ^ S.mM := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ((absCw_c1_le_CwOf S N C₁ C₂).trans hCwS.le) hMpos.le
      have ht0 : 0 ≤ |Cw S N (dsf0 S) 1 C₁ C₂| / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 16) (dsf0 S) :=
        mul_nonneg (div_nonneg (abs_nonneg _) hMpos.le) (c1_nonnegS S _ _)
      have hr : 3 / 8 * dsf0 R₀ / 2 ≤ 3 / 8 * dsf0 S / 2 := by rw [hds]
      exact family_i hme heM G hD hM₃ hm2 he hR₀' hn2 RW β cw hN' (ffConst_nonneg S N _ C₁ hB₁) hF ht0 ht hr
        hCst0.le hcondS
        (fun q l hq hc Φ hΦ f y hy => hBnd S hSL hM hR hme heM hM₃ he hm₀B' hRe hT hRM hr38 hr716
          (c := S.toContSeq.c1 (3 / 16) (dsf0 S)) (hsum_i S hr316) hD cw hcw0 h864S h486BS (abs_nonneg _) hCwle
          hc1 hc2 hc3 RW q l hq hc Φ hΦ f y hy)
        hHoloS hcone
    · intro Φ hgood f
      exact hSum S hSL hM hR hme heM hT he hm₀A' he₀ hmwA' hRe hnn hRM hD Φ.U hgood.2 (a0c ^ 2) f
  · -- (ii) the transposed walks
    intro μ
    refine ⟨fun j => scalarWalkRev hD RW (wideDom_univ S) j.1.1 j.1.2 j.2.1 j.2.2, fun j => rfl, ?_⟩
    intro T K
    refine ⟨?_, ?_⟩
    · have hB : 0 ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := div_nonneg (le_max_left _ _) hMpos.le
      have hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM := by
        rw [bSE_eq]
        exact div_le_div_of_nonneg_right (le_max_right _ _) hMpos.le
      have hK0 : 0 ≤ KbOf S N cw β C₁ C₂ / (S.L : ℝ) ^ S.mM := div_nonneg (le_max_left _ _) hMpos.le
      have hJ : Real.sqrt N * Cuw1 S S N (dsf0 S) (alphaW S cw) C₁ 0 ≤ JOf S N cw C₁ :=
        (mul_le_mul_of_nonneg_left (Cuw1_le S N _ _ C₁) (Real.sqrt_nonneg _)).trans (le_max_right _ _)
      have hKt : scalarTransposeTerminalHolderCoeff S N (dsf0 S) (alphaW S cw) β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤
          KtOf S N cw β C₁ :=
        (terminal_le S N (alphaW_nonneg S hcw0.le) hβ0 hβ1 (by positivity) zero_le_one).trans (le_max_right _ _)
      have hds0 := dsf0_pos S
      have hρε : 0 < 7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
        linarith only [hε, hds0]
      have hδσ : 3 / 8 * dsf0 R₀ / 2 ≤ (7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 := by
        rw [← hds]; linarith only [hε, hds0]
      have hθ : BbOf S N C₁ C₂ / (S.L : ℝ) ^ S.mM * S.toContSeq.c1 (3 / 8) (dsf0 S) ≤
          CwOf R₀ N C₁ C₂ / (S.L : ℝ) ^ S.mM := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right ((BbOf_c1_le_CwOf S N C₁ C₂).trans hCwS.le) hMpos.le
      have hPos := hPos_of S N cw β C₁ C₂
      rw [BwiiOf_congr hSL, hCwS] at hPos
      have hZero := (ZOf_le_Bwii S N cw β C₁ C₂).trans (BwiiOf_congr hSL N cw β C₁ C₂).le
      exact family_ii hme heM G hD hLT hRM3 hM₃ hm2 he hR₀' hn2 RW cw μ hC₁ hLip hC₂ hSecond hβ0 hβ1 hB hCoef hK0
        (hK_bound S N hcw0.le hβ0 hβ1 hC₂) (le_max_left _ _) hJ (le_max_left _ _) hKt hρε
        (hsum_ii S hr38 hε) (by have := dsf0_pos R₀; positivity) hδσ hθ hPos hZero hN' hCst0.le hcondS
        (fun ω Φ hΦ c' hc' hc0 => hFr S hSL hM hR hme heM he hm₀F' hRe hT hRM hr38 hD cw hcw0 h864S h486FS RW ω Φ
          hΦ c' hc' hc0)
        hHoloS hcone
    · intro Φ hgood k
      have hF : ∀ f, HasSum (fun j : WalkIdx (scalarDirichletAdjacent hM hR hD) (toDomainsDirichlet S hM hR hD).InD =>
          WalksG.walkTerm (DeltaS S.toDomSeq Φ.U (Wf S Φ.U)) (hCDir (N := N) S hM hR hD)
            (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD Φ.U r))
            j.1.1 j.1.2 f) (cinv (piD (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) (DeltaS S.toDomSeq Φ.U
              (Wf S Φ.U)) f) := fun f => by
        have h := hSum S hSL hM hR hme heM hT he hm₀A' he₀ hmwA' hRe hnn hRM hD Φ.U hgood.2 1 f
        simpa only [one_smul] using h
      exact transposed_hasSum hme heM hD Φ.U μ hF k

end CoreLean.WalkFamilies
