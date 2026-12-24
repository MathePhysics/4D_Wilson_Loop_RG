module

public import CoreLean.GS2
public import CoreLean.SBW31

@[expose] public section

/-! # `lem:g-walks`: `𝒵^{ρ′}_□` at the configurations small on `□̃⁹`, (W2), and its family

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). At a configuration small on `□̃⁹`, as for `𝒵'_□`
(`Z2_HB_adm`): the frame `V` of `frame_global`, the frame of the local sequence (`cube_fine_ops_U`), the kernel bound of
`C_□` (`clipped_cube_block_kernel`), the clipped frame and the unit of the local operator
(`clipped_scalar_frame_and_bonds`), `DeltaS_comm_pi`, and the summations at the rate `θ_C/2` give `gwZR2_HB_frame`,
transferred by `gwZR2_loc`. Holomorphy: `𝒬¹_□` (`gwQ1E_analyticAt`), the two `G'_□` (`cubeGp'_analyticAt`) and `Z_□`
(`Zq_analyticAt`). Covariance: `gwQ1E_gauge`, `cubeGp'_gauge` twice, `Zq_gauge`. The family follows from
`one_cube_family` with the radius `2`, data to sources.
* `gwZR2_HB_adm`, `gwZR2_analyticAt`, `gwZR2_gauge`, `gwZR2_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The block bound of `𝒵^{ρ′}_□` at the configurations small on `□̃⁹`**: in `□̃⁶`, from data into sources,
`(z2Const, −2, θ_C/4)` with `C_l = √N C_v`, `b_E = N K_Ca₀⁴`, `c = c₁(1/2, θ_C)`, `c_T = c₁(1, θ_C/8)` and
`B_l = √N max(0, C_val)`. -/
theorem gwZR2_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))) {q : Cube S hM hR}
        (hq : (toDomainsDirichlet S hM hR hD).InD q),
        2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
          (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
              (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) →
        (∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
          MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
            (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l) →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c →
        smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
          (gwZR2 hme heM hD hG hq U) (enl q 6)
          (z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨mC, hmC, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG (NeZero.pos N) hconn (2 * h₀ + 1) hL3
  obtain ⟨mF, hmF, aF, haF, hFrame⟩ := clipped_scalar_frame_and_bonds G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨max mK (max mC mF), le_trans hmK (le_max_left _ _),
    min cG (min (1 / 32) (min (aK / (18 * Lr ^ 2)) (min (aC / (18 * Lr ^ 2)) (aF / (18 * Lr ^ 2))))),
    lt_min hcG (lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))), ?_⟩
  intro S hSh hM3 hRM hnn hM hR e m' hme heM he hm hRe hlRM hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpos : 0 < 18 * Lr ^ 2 := by positivity
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aC := by
    have h1 : α + α₁ ≤ aC / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have haF' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aF := by
    have h1 : α + α₁ ≤ aF / (18 * Lr ^ 2) :=
      hc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR1 : 1 ≤ S.R := by have := S.Lpos; omega
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
    nlinarith
  have hmK' : mK ≤ m' := le_trans (le_max_left _ _) hm
  have hmC' : mC ≤ m' := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hmF' : mF ≤ m' := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hm
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, hVc, hVb, hWS, hWT⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  -- the kernel bound of `C_□` at `V`
  have hloc := hKer S hSL hM hR hme heM he hmK' hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  -- the frame of the local sequence at `V`
  obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, -⟩ := hcube S hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)
    (by norm_num) he hSL hmC' hRe' V α α₁ hα hα₁ h32 haC' hSmallV
  have hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (huG x)
  -- the clipped frame and the unit of the local operator at `V`
  obtain ⟨hKV, hFr⟩ := hFrame S hSL hM hR hme heM he hmF' hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haF' q hq hSmallV
  obtain ⟨F, -⟩ := hFr
  have hKV' : IsUnit (ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V))) := by
    have hop : scalarCubeOp hM hR hme heM hD V q =
        (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) :
          Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) := by
      simp only [scalarCubeOp, dite_eq_left hq]
    rw [hop] at hKV
    exact hKV
  have hcommT := DeltaS_comm_pi (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG V
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V) (fun μ x Z => proj_Ad hG (hVc μ x) Z)
    (fun y hy x _ Z => proj_Ad hG (hWT y hy x).1 Z)
  -- the summations at the rate `θ_C/2`
  have hθ := thetaC_pos S N
  have hr := r1_half_le S N (by omega : e ≤ S.mM) hR1 hlRM
  have hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) ≤
      (S.toContSeq).c1 (1 / 2) (thetaC S N) := fun y => by
    have e : ∀ z : Bp S, Real.exp (-(thetaC S N / 2 * dB S y z)) =
        Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z.1)) := fun z => by
      show Real.exp (-(thetaC S N / 2 * S.dF y.1 z.1)) = _
      congr 1; ring
    simp only [e]
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(1 / 2 * thetaC S N * S.dF y.1 z)))]
    exact S.summation_fine (by norm_num) hθ hr y.2
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (thetaC S N) := by unfold Summation.ContSeq.c1; positivity
  have hη : 0 < dirichletBlockRate S N := div_pos hθ (by norm_num)
  have hTRM : ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toContSeq).r1 1 (dirichletBlockRate S N) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ) := by
    have hm : (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM = S.L ^ e := by
      change S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]
      congr 1
      omega
    rw [hm, r1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM]
    exact hlRM
  have hsumT : ∀ y : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
      ∑ z : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM),
        Real.exp (-(thetaC S N / 2 * dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) y z)) ≤
          (S.toContSeq).c1 1 (dirichletBlockRate S N) := fun y =>
    (CoreLean.WalkLocal.block_sum_of_rate_le (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hη
      (by unfold dirichletBlockRate; linarith) hTRM y).trans_eq
      (c1_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM _ _)
  have hcT : 0 ≤ (S.toContSeq).c1 1 (dirichletBlockRate S N) := by unfold Summation.ContSeq.c1; positivity
  -- the bound at `V`
  have hHB : HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind V
      (gwZR2 hme heM hD hG hq V) (enl q 6)
      (z2Const S (Real.sqrt N * Cv (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (dsf0 S) (Csc S N)
          (4 * N * (S.L : ℝ) ^ 4))
        (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))
        ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
        (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2) :=
    gwZR2_HB_frame hme heM hD (by omega) hM3 hG hq V hVb hVc (fun y hy x Z => (hWS y hy x).2 Z)
      (fun y hy x => (hWS y hy x).1) (fun y hy x Z => (hWT y hy x).2 Z) (fun y hy x => (hWT y hy x).1)
      ⟨F⟩ hKV' hcommT hRM2 hR1 (KcC_nonneg S N) hθ.le hc1 hcT hloc
      B u hu (δ := dsf0 S) H hGp (thetaC_le_dsf0 S N) (thetaC_le_dsf0 S N) hsum hsumT
  rw [Cv_cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM] at hHB
  rw [gwZR2_loc hme heM hD hG hq he hnn hRMT hnT U V fun μ x h1 h2 => (hVU μ x h1 h2).symm]
  exact hHB

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`𝒵^{ρ′}_□` is analytic along the moves.** -/
theorem gwZR2_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (v : Mv) (hQG : ConeHyp q (Quad.move U v).U)
    (hKF : IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True) (fun W => LogM (W : Mat))
        (Quad.move U v).U 1)))
    (hKM : IsUnit (ckern (piB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG
        (scalarCubeDir (S := S) hM hR hme heM hD q))
      (Mop (Gp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
        (Qpseq (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U)
        (QpseqStar (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun _ => True)
          (fun W => LogM (W : Mat)) (Quad.move U v).U))))
    (hK : IsUnit (ckern (piD (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (Quad.move U v).U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v).U))))
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwZR2 hme heM hD hG hq (Quad.move U v').U f) v := by
  have hG' : AnalyticAt ℂ (fun v' => eclm (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
      (Quad.move U v').U (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (Quad.move U v').U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM))) v :=
    eclm_analyticAt (cubeGp'_analyticAt hme heM hD hq he hmM U v hQG hK)
  have hw1 := clm_apply_analyticAt hG' (gwQ1E_analyticAt hme heM hD hG hq he hmM hnn U v hQG hKF hKM f)
  have hw2 := clm_apply_analyticAt hG' hw1
  simp only [gwZR2_apply hme heM hD hG hq]
  exact (Zq_analyticAt hme heM hD hq he hmM hnn U v hQG _ hw2
    (fun v' x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hx)).fun_const_smul

/-- **`𝒵^{ρ′}_□` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwZR2_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hmM : 2 ≤ (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwZR2 hme heM hD hG hq (U.gauge u) (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwZR2 hme heM hD hG hq U f x) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hQ1 := gwQ1E_gauge hme heM hD hG hq he hnn U u huG hQU hQV f
  have hG1 := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV (gwQ1E hme heM hD hG U q f)
  have hG2 := cubeGp'_gauge hme heM hD hq he hmM U u hQU hQV
    (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U)
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (gwQ1E hme heM hD hG U q f))
  have h1 := (congrArg (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) hQ1).trans hG1
  have h2 := (congrArg (Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq (U.gauge u)
    (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (U.gauge u))
    (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) h1).trans hG2
  have hZ2 := (congrArg (Zq hM hR (inD_of_inDdir S hM hR hD hq) hme heM (U.gauge u)) h2).trans
    (Zq_gauge hme heM hD hq he hmM hn2 U u hQU hQV _
      (fun x hx => Gp'_supp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) _ hx))
  rw [gwZR2_apply hme heM hD hG hq, gwZR2_apply hme heM hD hG hq]
  refine (congrArg (fun g => (((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • g) hZ2).trans ?_
  funext x
  simp only [Pi.smul_apply]
  rw [Ad_smul]

open scoped Classical in
/-- **The family of `𝒵^{ρ′}_□`** with the radius `2`, data → sources. -/
theorem gwZR2_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) (hRW : 2 ≤ RW) {cw c b θ : ℝ}
    (hcw : cw ≤ c) (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwZR2 hme heM hD hG hq U) (enl q 6) b (-2) θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 2)]) ∧
      IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b (-2) θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q Φ) := by
  refine one_cube_family G 2 hRW pointDataKind sourceKind cw b (-2) θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ source_zero pointData_nonneg hb (-2) θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwZR2_loc hme heM hD hG hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, hK⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwZR2_analyticAt hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) hnn U v hQG hKF hKM hK f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwZR2_gauge hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) hnn Φ.U u hu
      (hIn q hq _ α α₁ hα hα₁ hc hs).1 (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
