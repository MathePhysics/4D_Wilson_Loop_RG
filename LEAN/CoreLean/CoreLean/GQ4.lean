module

public import CoreLean.GP3
public import CoreLean.SBW37

@[expose] public section

/-! # `lem:g-walks`: `𝒬¹_□` in the form `Q'^*Eχ_□C_□χ` of the identity

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968). In the identity of `R_G` (`gwTerms`) the factor
`𝒬¹_□` enters as `Q'^*Eχ_□C_□χ`, with the corner `E` (`π` at the points of `𝐁`, `0` elsewhere) between `Q'^*` and
`χ_□`; `E` acts pointwise with `‖EX‖ ≤ √N‖X‖` (`corner_pt`), does not depend on the configuration, and is covariant
(`corner_gauge`). The block bound `(2√N·√N K_c a₀⁴, −4, θ)` in `□̃⁴` follows from `gwQ1A_HB` by `bb_comp_left_pt` and
`bb_comp_left_Qsd`; locality, holomorphy and covariance as for `𝒬¹_□` (`gwQ1_loc`, `gwQ1_analyticAt`, `gwQ1_gauge`).
* `gwQ1EA`, `gwQ1E`, `gwQ1EA_zero`, `gwQ1E_HB`, `gwQ1E_loc`, `gwQ1E_HB_adm`, `gwQ1E_analyticAt`, `gwQ1E_gauge`,
  `gwQ1E_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Mv" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **`Eχ_□C_□χ`**, a map of data. -/
def gwQ1EA {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  blockSiteCorner hG S DD * gwQ1A hme heM hD hG U q

/-- **`𝒬¹_□ = Q'^*Eχ_□C_□χ`**, from data to sources. -/
def gwQ1E {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  Qsd S U * gwQ1EA hme heM hD hG U q

/-- `Eχ_□C_□χf` vanishes where `χ_□` does. -/
lemma gwQ1EA_zero {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) {y : Fine} (h0 : chiC hM hR (q := q) y = 0) :
    gwQ1EA hme heM hD hG U q f y = 0 := by
  have hz : gwQ1A hme heM hD hG U q f y = 0 := by
    rw [gwQ1A_apply hme heM hD hG U hq]
    change ((chiC hM hR (q := q) y : ℝ) : ℂ) • (_ : Mat) = 0
    rw [h0]; simp
  have h1 := (corner_pt (S := S) hG DD).2 (gwQ1A hme heM hD hG U q f) y
  rw [hz, norm_zero, mul_zero] at h1
  exact norm_le_zero_iff.1 h1

open scoped Classical in
/-- **The block bound of `𝒬¹_□ = Q'^*Eχ_□C_□χ`** in `□̃⁴`, `(2√N·√N K_c a₀⁴, −4, θ)`. -/
theorem gwQ1E_HB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {Kc θ : ℝ}
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hW : ∀ y : WalkLocal.Bp S, y.1 ∈ enl q 4 → ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1E hme heM hD hG U q) (enl q 4)
      (2 * (Real.sqrt N * (Real.sqrt N * Kc * SequenceAverages.a0 S ^ 4))) (-4) θ := by
  have h1 := gwQ1A_HB hme heM hD hG U hKc hθ hq hloc
  have h2 := bb_comp_left_pt h1 (Real.sqrt_nonneg _) (corner_pt (S := S) hG DD).2
  exact bb_comp_left_Qsd h2 hW

/-- **`𝒬¹_□` reads `𝐔` on the bonds of `□̃⁵`.** -/
lemma gwQ1E_loc {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMT : 2 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ≤
      (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ))
    (hnT : ∀ l, 4 * hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) + 4 ≤
      MultiscaleAverages.nn (hS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mT
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).k l)
    (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = U' μ x) :
    gwQ1E hme heM hD hG U q = gwQ1E hme heM hD hG U' q := by
  classical
  have hA : gwQ1EA hme heM hD hG U q = gwQ1EA hme heM hD hG U' q := by
    unfold gwQ1EA gwQ1A
    rw [localInv_loc hme heM hD hG hq he hRMT hnT U U' hUU]
  refine LinearMap.ext fun f => ?_
  change Qsd S U (gwQ1EA hme heM hD hG U q f) = Qsd S U' (gwQ1EA hme heM hD hG U' q f)
  rw [hA]
  set g : Fine → Mat := gwQ1EA hme heM hD hG U' q f
  funext x
  by_cases hx : bc S.toDomSeq x ∈ enl q 4
  · exact Qsd_congr_at hnn g hUU x (fun z hz => ball_enl5 hD hq hx z hz)
  · have hg : g (bc S.toDomSeq x) = 0 := by
      have h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0 := by
        by_contra h
        exact hx (chi_mem_enl4 h)
      exact gwQ1EA_zero hme heM hD hG U' hq f h0
    rw [Qsd_val, Qsd_val, hg]
    simp [Ad]

/-- **The block bound of `𝒬¹_□ = Q'^*Eχ_□C_□χ` in `□̃⁴` at the configurations small on `□̃⁹`.** -/
theorem gwQ1E_HB_adm (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set GLN)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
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
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1E hme heM hD hG U q)
          (enl q 4) (2 * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4))) (-4) (thetaC S N) := by
  have hL3 : 3 ≤ 2 * h₀ + 1 := by omega
  obtain ⟨mK, hmK, aK, haK, hKer⟩ := clipped_cube_block_kernel G hGc hG hconn (2 * h₀ + 1) hL3
  obtain ⟨cG, hcG, hGlob⟩ := frame_global G hGc hG hconn h₀ hh₀
  set Lr : ℝ := ((2 * h₀ + 1 : ℕ) : ℝ) with hLr
  have hLr1 : (1 : ℝ) ≤ Lr := by rw [hLr]; push_cast; have : (0 : ℝ) ≤ h₀ := Nat.cast_nonneg h₀; linarith
  refine ⟨mK, hmK, min cG (min (1 / 32) (aK / (18 * Lr ^ 2))),
    lt_min hcG (lt_min (by norm_num) (by positivity)), ?_⟩
  intro S hSh hRM hnn hM hR e m' hme heM he hm hRe hD q hq hRMT hnT U α α₁ hα hα₁ hc hU
  have hSL : S.L = 2 * h₀ + 1 := by rw [L_eq S, hSh]
  have hLS : Lr = (S.L : ℝ) := by rw [hLr, hSL]
  have hcG' : α + α₁ ≤ cG := hc.trans (min_le_left _ _)
  have h32 : α + α₁ ≤ 1 / 32 := hc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ aK := by
    have h1 : α + α₁ ≤ aK / (18 * Lr ^ 2) := hc.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hpos : 0 < 18 * Lr ^ 2 := by positivity
    rw [← hLS]; rw [le_div_iff₀ hpos] at h1; linarith
  have hRe' : 21 * (2 * h₀ + 1) ≤ S.L ^ (e - m') := by rw [← hSL]; exact hRe
  have hSmallU : SmallOn G S q.1 (enl q 9) U α α₁ := smallOn_of_smallCfg hU
  obtain ⟨V, hVU, -, -, hWS, -⟩ := hGlob S hSh hRM hnn hM hR hme heM hD hq U hα hα₁ hcG' hU
  have hSmallV : SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) V α α₁ :=
    smallOn_congr (hSmallU.mono (tcube_mono S q.1 _ (by norm_num))) hVU
  have hloc := hKer S hSL hM hR hme heM he hm hRe' hD (wideDom_univ S)
    V V (fun _ _ _ => rfl) α α₁ hα hα₁ h32 haK' q hq hSmallV
  rw [scalarCubeDir_univ hM hR hme heM hD hq] at hloc
  have hUV : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → U μ x = V μ x :=
    fun μ x h1 h2 => (hVU μ x h1 h2).symm
  have hQ := gwQ1E_HB hme heM hD hG V (KcC_nonneg S N) (thetaC_pos S N).le hq hloc
    (fun y _ x Z => ((hWS y.1 y.2 x).2 Z).2)
  rw [gwQ1E_loc hme heM hD hG hq he hnn hRMT hnT U V hUV]
  exact hQ

/-- **`𝒬¹_□ = Q'^*Eχ_□C_□χ` is analytic along the moves.** -/
theorem gwQ1E_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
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
    (f : Fine → Mat) :
    AnalyticAt ℂ (fun v' => gwQ1E hme heM hD hG (Quad.move U v').U q f) v := by
  classical
  have hC := localInv_analyticAt hme heM hD hG hq he hmM U v hQG hKF hKM (hmulL (inC hM hR (q := q)) f)
  have e1 : ∀ v', gwQ1EA hme heM hD hG (Quad.move U v').U q f = blockSiteCorner hG S DD
      (chiq hM hR q (blockDirichletLocalInv hM hR hme heM hD hG (Quad.move U v').U q
        (hmulL (inC hM hR (q := q)) f))) := fun v' => rfl
  have hg : AnalyticAt ℂ (fun v' => gwQ1EA hme heM hD hG (Quad.move U v').U q f) v := by
    simp only [e1]
    exact linear_analyticAt (blockSiteCorner hG S DD) (linear_analyticAt (chiq hM hR q) hC)
  refine SFBounds.pi_analyticAt fun x => ?_
  have e : ∀ v', gwQ1E hme heM hD hG (Quad.move U v').U q f x =
      Ad (Wf S (Quad.move U v').U (bc S.toDomSeq x) x)⁻¹
        (gwQ1EA hme heM hD hG (Quad.move U v').U q f (bc S.toDomSeq x)) := fun v' => by
    show Qsd S (Quad.move U v').U (gwQ1EA hme heM hD hG (Quad.move U v').U q f) x = _
    rw [Qsd_val]
  simp only [e]
  by_cases h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have : ∀ v', Ad (Wf S (Quad.move U v').U (bc S.toDomSeq x) x)⁻¹
        (gwQ1EA hme heM hD hG (Quad.move U v').U q f (bc S.toDomSeq x)) = 0 := fun v' => by
      rw [gwQ1EA_zero hme heM hD hG _ hq f h0]; simp [Ad]
    simp only [this]
    exact analyticAt_const
  · have h4 := chi_mem_enl4 h0
    have hQ := qgood_pts_of_cone hD hq hQG (SFBounds.bc_mem_detB S x) h4
    exact Ad_inv_apply_analyticAt (W := fun v' => Wf S (Quad.move U v').U (bc S.toDomSeq x) x)
      (fun Z => Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) (move_val_analyticAt U v) hnn
        (SFBounds.bc_mem_detB S x) (mem_blockOf_bcB x) hQ Z) (analyticAt_pi_iff.1 hg _)

include hme heM in
/-- **`𝒬¹_□ = Q'^*Eχ_□C_□χ` is covariant** under the cone conditions near `□` at both configurations. -/
lemma gwQ1E_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (huG : ∀ x, u x ∈ G.complexified)
    (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) (f : Fine → Mat) :
    gwQ1E hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwQ1E hme heM hD hG U q f x) := by
  classical
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  have hA : gwQ1EA hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) (gwQ1EA hme heM hD hG U q f x) := by
    unfold gwQ1EA gwQ1A
    simp only [Module.End.mul_apply]
    rw [hmulL_gauge, localInv_gauge hme heM hD hG hq he hn2 U u huG hQU hQV, chi_gauge q u]
    exact corner_gauge hG S DD u huG _
  set g := gwQ1EA hme heM hD hG U q f with hgd
  change Qsd S (U.gauge u) (gwQ1EA hme heM hD hG (U.gauge u) q (fun x => Ad (u x) (f x))) =
    fun x => Ad (u x) (Qsd S U g x)
  rw [hA]
  funext x
  by_cases h0 : chiC hM hR (q := q) (bc S.toDomSeq x) = 0
  · have hz : g (bc S.toDomSeq x) = 0 := gwQ1EA_zero hme heM hD hG U hq f h0
    have h1 : Qsd S (U.gauge u) (fun z => Ad (u z) (g z)) x = 0 := by
      rw [Qsd_val]
      show Ad (Wf S (U.gauge u) (bc S.toDomSeq x) x)⁻¹ (Ad (u (bc S.toDomSeq x)) (g (bc S.toDomSeq x))) = 0
      rw [hz]; simp [Ad]
    have h2 : Qsd S U g x = 0 := by
      rw [Qsd_val, hz]; simp [Ad]
    rw [h1, h2]; simp [Ad]
  · have h4 := chi_mem_enl4 h0
    exact Qsd_cov_at hnn U u g x (qgood_pts_of_cone hD hq hQU (SFBounds.bc_mem_detB S x) h4)
      (qgood_pts_of_cone hD hq hQV (SFBounds.bc_mem_detB S x) h4)

open scoped Classical in
/-- **The family of `𝒬¹_□ = Q'^*Eχ_□C_□χ`** with the radius `0`, data → sources. -/
theorem gwQ1E_family (G : GaugeGroup N) (hG : G.LieInput) (he : 2 ≤ e) (hm2 : 2 ≤ m')
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (RW : ℕ) {cw c b θ : ℝ} (hcw : cw ≤ c)
    (hb : 0 ≤ b) (hθ : 0 < θ)
    (hIn : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U)
    (hHB : ∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
      (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
      HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1E hme heM hD hG U q) (enl q 4) b (-4) θ) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, 0)]) ∧
      IsWalkFamily G pointDataKind sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) b (-4) θ ω (fun _ => b)
        (fun q => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1) ∧
      ∀ Φ, Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G cw) Set.univ Φ →
        IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) =>
          oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1) Φ
          (∑ q ∈ Finset.univ.filter (fun q => (toDomainsDirichlet S hM hR hD).InD q),
            oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q Φ) := by
  refine one_cube_family G 0 (Nat.zero_le _) pointDataKind sourceKind cw b (-4) θ hb hθ
    (pointData_nonneg) (fun _ _ => rfl) (fun _ _ => rfl)
    (hb_zero _ _ source_zero pointData_nonneg hb (-4) θ) _ ?_ ?_ ?_ ?_
  · intro q hq U U' hUU
    exact gwQ1E_loc hme heM hD hG hq he hnn (cubeT_RM hme heM hD hq he) (cubeT_nT hme heM hD hq hm2) U U' hUU
  · intro q hq U v hΦ f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨hQG, hKF, hKM, -⟩ := hIn q hq _ α α₁ hα hα₁ hc hs
    exact gwQ1E_analyticAt hme heM hD hG hq he (cubeT_mM hme heM hD hq hm2) hnn U v hQG hKF hKM f
  · intro q hq Φ u hu hΦ hΦ' f
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    obtain ⟨β, β₁, hβ, hβ₁, hc', hs'⟩ := qsmall_le hcw hΦ'
    exact gwQ1E_gauge hme heM hD hG hq he hnn Φ.U u hu (hIn q hq _ α α₁ hα hα₁ hc hs).1
      (hIn q hq _ β β₁ hβ hβ₁ hc' hs').1 f
  · intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hc, hs⟩ := qsmall_le hcw hΦ
    exact hHB q hq Φ.U α α₁ hα hα₁ hc hs

end WalkFamilies
end CoreLean

end
