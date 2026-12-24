module

public import CoreLean.LocalUnitsCubePair

@[expose] public section

/-! # `lem:local-units`(iii): the units form families of walk terms

BALABAN_CORE.tex, proof of `lem:local-units`: "By Lemma `one-cube` it therefore suffices to prove (W2) and bounds
`eq:one-cube`." The walks are `(□)`; on `𝔔_u` (`Qu c_cube`):

* (W1), the reading and the vanishing: `𝒰_□𝔰`, `𝒱_□𝔰` read `𝔰` on `□̃⁴` (`HL_fSource_rest`) and their block norms vanish
  off `□̃⁴` (`unitU_van`, `unitV_van`); the bounds `eq:one-cube` (`cube_pair_bounds` at the frame of `cube_frame`, with
  the chart data of the local sequence `hChart` and the kernel bound of `Q`, `hQb_of_small`), and the walk distance on
  `□̃⁴` at most `40L^{m_M+1}` (`walk_dist_enl4_le`);
* (W2): locality (`unitU_loc`, `unitV_loc`), holomorphy (`unitU_holo`, `unitV_holo` with `cube_holo_inputs` at the frame
  inverses and the cone conditions), covariance (`unitU_cov`, `unitV_cov` with `cube_cov_inputs`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths RetainedUnit RelativeAverage AverageHolo CompressedInverse SequenceSymmetry

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
/-- The reblocked local sequence of `□` (`r = 0`). -/
local notation "TT" => cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm
set_option hygiene false in
/-- Its clipped domain. -/
local notation "ΩQ" => cubeSmallFieldDomain (S := S) hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) ΩD

/-- The block norm of a source in divergence form is nonnegative. -/
lemma divKind_blk_nonneg (β : ℝ) (U : Config N (SequenceAverages.N0 S))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (y : Bp S) : 0 ≤ (divKind (N := N) (S := S) β).blk U s y := by
  have hpos := mul_pos (SequenceAverages.a0_pos S) (WalkLocal.aB_pos S y)
  show 0 ≤ supSet s.2.2 (blockOf y : Set (Site (SequenceAverages.N0 S))) +
    (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y)
  have h1 := supSet_nonneg' s.2.2 (blockOf y : Set (Site (SequenceAverages.N0 S)))
  have h2 := supSet_nonneg' (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y)
  have h3 := localHolder_nonneg U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y
  have h4 := supSet_nonneg' (fun _ : Unit => s.2.1) (blockTilde y)
  have h5 := localHolder_nonneg U β (fun _ : Unit => s.2.1) y
  have h6 : 0 ≤ (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ := inv_nonneg.2 hpos.le
  positivity

omit [NeZero N] in
open BlockFormDirichlet.LayerBump in
/-- **The kernel bound of `Q` at the layer bonds near `□`** at a configuration small on `□̃⁹`, from `Qat_small_le`
(`layer_near`: the level is at most `j + 1` and the ball of the radius `2a_n` about the initial site lies in `□̃⁹`). -/
lemma hQb_of_small {G : GaugeGroup N} {c : ℝ}
    (hc : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq T j y μ, ‖A b.2 b.1‖)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁)
    (hαc : α + α₁ ≤ c) (hU : smallCfg G q.1 (enl q 9) U α α₁) :
    ∀ c' : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c').1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (rowIndex S c')‖ ≤
        2 * (((S.L : ℝ) ^ c'.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c'.scale (initialFine S c') c'.1.2.2, ‖A b.2 b.1‖ := by
  intro c' hy A
  obtain ⟨hsc, hball⟩ := layer_near hD hq hRM hmM c' hy
  obtain ⟨U0, B, hUB, hSW⟩ := hU
  exact hc S rfl hnn (rowIndex_mem S c') hα hα₁ hαc hsc hSW U hUB hball A

include hme heM in
/-- `𝒰_□` reads the source on `□̃⁴`. -/
lemma unitU_reads {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitU (hD := hD) hme heM hG q U s = unitU (hD := hD) hme heM hG q U ((divKind (N := N) (S := S) β).rest (enl q 4) s) := by
  simp only [unitU, LinearMap.comp_apply]
  rw [HL_fSource_rest hD q U β s]

include hme heM in
/-- `𝒱_□` reads the source on `□̃⁴`. -/
lemma unitV_reads {G : GaugeGroup N} (hG : G.LieInput) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (β : ℝ)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitV (hD := hD) hme heM hG q U s = unitV (hD := hD) hme heM hG q U ((divKind (N := N) (S := S) β).rest (enl q 4) s) := by
  simp only [unitV, LinearMap.comp_apply]
  rw [HL_fSource_rest hD q U β s]

include hme heM in
/-- **The Dirichlet domain of the local sequence is wide for it** (`cube_small_field_clipped_isWide`,
`retainedFluctuation_wideDom_of_isWide`), and `RM = L^e ≥ 2L` for it. -/
lemma cube_wide_rm {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (he : 2 ≤ e) (hWide : S.IsWide ΩD) :
    WideDom (TT) (scalarCubeDir (S := S) hM hR hme heM hD q) ∧
      2 * ((TT).L : ℝ) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [scalarCubeDir_eq hM hR hme heM hD hq]
    exact retainedFluctuation_wideDom_of_isWide
      (cube_small_field_clipped_isWide hM hR hme heM (inD_of_inDdir S hM hR hD hq) he (by norm_num) hWide)
  · have hP := cubeTR_product hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm
    have hTL : ((TT).L : ℝ) = S.L := rfl
    rw [hTL]
    have hP' : (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) = (S.L : ℝ) ^ e := by exact_mod_cast hP
    rw [hP']
    have hL2 : (2 : ℝ) ≤ S.L := by exact_mod_cast (show 2 ≤ S.L by have := S.three_le_L; omega)
    calc 2 * (S.L : ℝ) ≤ S.L * S.L := mul_le_mul_of_nonneg_right hL2 (by linarith)
      _ = (S.L : ℝ) ^ 2 := by ring
      _ ≤ (S.L : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he

include hme heM in
/-- **`lem:local-units`(iii)** for one sequence: with the walks `(□)`, on `𝔔_u = Qu c_cube`, the units `𝒰_□` (sources
in divergence form to fields) and `𝒱_□` (to sources) form families of walk terms with the constants
`(e^{δD}C, 1, δ)` and `(e^{δD}C, 0, δ)`, `D = 40L^{m_M+1}` (the walk diameter of `□̃⁴`) and `C` the larger of the
constants of `cube_pair_bounds`, for every rate `δ ≥ 0`, given: the setting of `lem:cube-setting` (`P`, the thresholds
and `R₀M₀ = L^e` above them), the chart data of the local sequences at their frames (`hChart`: `prop:divergence-operators`
with the second entry `0`, `lem:global-bounds`, and `thm:propagators`(i)), the profile constants, the numbers of
`qgood1_small` and `Qat_small_le`, and `c_cube` below all the thresholds. -/
theorem units_families {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (RW : ℕ) {β δ : ℝ} (hδ : 0 ≤ δ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hLT : 10 < S.L ^ S.mT) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hmM : 2 ≤ S.mM) (hRL : 16 * S.L ≤ S.R) (he : 2 ≤ e)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hWide : S.IsWide ΩD) (hTorus : 16 ≤ ellT S.L S.mT)
    (P : RetainedPropagatorCorollaryParameters S.L) (cPair cAvg c₆ cS θ ϱ : ℝ) (hcAvg : 0 < cAvg)
    (hm : P.size.m_sf ≤ m')
    (hRMe : max ((P.size.R_sf : ℝ) * (S.L : ℝ) ^ P.size.m_sf)
      (max ϱ (max (4 * (S.L : ℝ) ^ 2) (S.toContSeq.r1 (1 / 2) (θ / 2)))) ≤ (S.L : ℝ) ^ e)
    {δc Bg θc Bd κ γb CT γ CQ rG BG : ℝ} (hδc : 0 ≤ δc) (hBd : 0 ≤ Bd) (hrG : 0 ≤ rG) (hBG : 0 ≤ BG)
    (hChart : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
      (u : Site (SequenceAverages.N0 S) → GLN) (B : Form1 N (SequenceAverages.N0 S)) (α₁' : ℝ),
      (∀ x, u x ∈ G.carrier) →
      RetainedPairBackgroundSetting (S := TT) G ΩQ ((oneC (N := N)).gauge u) (AdF1 u B) P cPair cAvg c₆ cS θ ϱ 0
        α₁' 0 →
      RetainedDivergenceOperatorsAt (S := TT) hG ΩQ ((oneC (N := N)).gauge u) (AdF1 u B) 0 0 0
        δc Bg θc Bd κ γb CT α₁' β γ CQ ∧
      RetainedGlobalGreenClaims (S := TT) hG ΩQ
        (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))) rG BG ∧
      8 * ((TT).L : ℝ) ^ 2 ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) ∧
      (∀ μ x, moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)) μ x ∈ G.complexified) ∧
      (∀ y : Bp (TT),
        VectorBlockTransports (TT) (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))) y 2) ∧
      WideDom (TT) (S.ef ⁻¹' ΩQ) ∧
      RetainedPropagatorInvertible (S := TT) hG ΩQ
        (moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B))))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {CΔ C_Q : ℝ} (hCΔ : 252 * (N * Real.sqrt N) ≤ CΔ) (hC_Q : 16 ≤ C_Q) {cq cQ : ℝ}
    (hcq : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ (n : ℕ), n ≤ T.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cq → n ≤ j + 1 →
      RetainedUnit.SmallWith G T j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS T) T.mT T.k n)), RetainedUnit.blockN T n y ⊆ Q →
        RetainedUnit.blockN T n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS T) T.mT T.k U n μ y)
    (hcQ : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cQ → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq T j y μ, ‖A b.2 b.1‖)
    {ccube : ℝ} (hc1 : ccube ≤ retainedCubePairCutoff P N cPair cAvg c₆ cS) (hc2 : 18 * (S.L : ℝ) * ccube ≤ 1)
    (hc3 : 640 * ccube ≤ 1) (hc4 : ccube ≤ cq) (hc5 : ccube ≤ cQ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (divKind β) (fieldKind1 β) (Qu (hM := hM) (hR := hR) (N := N) G ccube)
        (Real.exp (δ * (40 * (S.L : ℝ) ^ (S.mM + 1))) *
          max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L)) (unitCv C1 C2 CΔ C_Q BG Bd S.L N))
        1 δ ω
        (fun _ => Real.exp (δ * (40 * (S.L : ℝ) ^ (S.mM + 1))) *
          max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L)) (unitCv C1 C2 CΔ C_Q BG Bd S.L N))
        (fun q Φ => LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U)) ∧
    IsWalkFamily G (divKind β) sourceKind1 (Qu (hM := hM) (hR := hR) (N := N) G ccube)
        (Real.exp (δ * (40 * (S.L : ℝ) ^ (S.mM + 1))) *
          max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L)) (unitCv C1 C2 CΔ C_Q BG Bd S.L N))
        0 δ ω
        (fun _ => Real.exp (δ * (40 * (S.L : ℝ) ^ (S.mM + 1))) *
          max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L)) (unitCv C1 C2 CΔ C_Q BG Bd S.L N))
        (fun q Φ => LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U)) := by
  have hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRMS
  have hCΔ0 : 0 ≤ CΔ := le_trans (by positivity) hCΔ
  have hCv := unitCv_nonneg (N := N) (C1 := C1) (C_Q := C_Q) S.L hC20 hCΔ0 (by linarith) hBG hBd
  have hCmax0 : 0 ≤ max (unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L))
      (unitCv C1 C2 CΔ C_Q BG Bd S.L N) := le_max_of_le_right hCv
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  -- the cone conditions at a pair
  have hcone : ∀ (q : Cube S hM hR) (Φ : Quad S N), Φ ∈ QSmall G ccube 9 q → ConeHyp q Φ.U := by
    intro q Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hΦ
    exact coneHyp_of_smallCfg hcq hn q hα hα₁ (hlt.le.trans hc4) hcfg
  -- the frame and the chart at a pair
  have hframe : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q →
      ((∀ (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
        (M : ℝ), 0 ≤ M → (∀ y' : Bp S, y'.1 ∈ enl q 4 → (divKind β).blk Φ.U s y' ≤ M) →
        ∀ y : Bp S, y.1 ∈ enl q 4 →
          (fieldKind1 (N := N) (S := S) β).blk Φ.U (unitU (hD := hD) hme heM hG q Φ.U s) y ≤
            unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L) * vectorBlockSpacing S y.1 * M) ∧
      ∀ (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
        (M : ℝ), 0 ≤ M → (∀ y' : Bp S, y'.1 ∈ enl q 4 → (divKind β).blk Φ.U s y' ≤ M) →
        ∀ y : Bp S, (sourceKind1 (N := N) (S := S)).blk Φ.U (unitV (hD := hD) hme heM hG q Φ.U s) y ≤
          unitCv C1 C2 CΔ C_Q BG Bd S.L N * M) ∧
      ∃ V : Config N (SequenceAverages.N0 S),
        (∀ i x, x ∈ nearD (TT) (scalarCubeDir (S := S) hM hR hme heM hD q) → Φ.U i x = V i x) ∧
        IsUnit (ckern (piF0 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
          (DeltaP (TT) (fun _ => True) (fun W => LogM (W : Mat)) V 1)) ∧
        IsUnit (ckern (piB (TT) hG (scalarCubeDir (S := S) hM hR hme heM hD q))
          (Mop (Gp (TT) hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q))
            (Qpseq (TT) (fun _ => True) (fun W => LogM (W : Mat)) V)
            (QpseqStar (TT) (fun _ => True) (fun W => LogM (W : Mat)) V))) ∧
        IsUnit (ckern (piF1 hG (scalarCubeDir (S := S) hM hR hme heM hD q))
          (DeltaAD (TT) hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
            (PairConcrete.aC_ne (TT)))) := by
    intro q hq Φ hΦ
    obtain ⟨α, α₁, hα, hα₁, hlt, hcfg⟩ := hΦ
    have hs : α + α₁ ≤ ccube := hlt.le
    obtain ⟨B, u, hu, hB, hUval, hNear, hBack⟩ := cube_frame hme heM hD hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg
      hq hm hWide hTorus hRMe hα hα₁ (hs.trans hc1) hcfg
    obtain ⟨hDiv, hGreen, hRM8, hVc, hTr, hWideT, hInv⟩ := hChart q hq u B _ hu hBack
    have hQb := hQb_of_small hD hcQ hn hq hRM hmM hα hα₁ (hs.trans hc5) hcfg
    have hsm : 18 * (S.L : ℝ) * (α + α₁) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) hc2
    have hcs : 640 * (α + α₁) ≤ 1 := by linarith
    have hDΩ : scalarCubeDir (S := S) hM hR hme heM hD q = S.ef ⁻¹' ΩQ := scalarCubeDir_eq hM hR hme heM hD hq
    refine ⟨cube_pair_bounds hme heM hD hG hq hm hLT hML hRMS hmM Φ.U B u hu hα hα₁ hsm hcs hcfg hB hUval hNear
      hDiv hδc hBd hβ0 hβ1 hrG hBG hGreen hRM8 hVc hTr hWideT hn hC10 hC1 hC20 hC2 hQb hCΔ hC_Q,
      moveC ((oneC (N := N)).gauge u) (truncD (TT) (S.ef ⁻¹' ΩQ) (AdF1 u B)), ?_, ?_, ?_, ?_⟩
    · rw [hDΩ]; exact hNear
    · rw [hDΩ]; exact hInv.1
    · rw [hDΩ]; exact hInv.2.1
    · rw [hDΩ]; exact hInv.2.2
  refine ⟨oneCube_family (divKind β) (fieldKind1 β) _ Subtype.val Subtype.val_injective ω hω _ hCmax0 1 hδ
      (divKind_blk_nonneg β) (fun q y y' hy hy' => walk_dist_enl4_le hD q.2 hRL (hω q) hy hy')
      (fun q Φ _ f => unitU_reads hme heM hD hG q.1 Φ.U β f) (fun q Φ _ f y hy => unitU_van hme heM hD hG q.2 Φ.U β f y hy)
      (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u huG hΦ hΦ' f => ?_),
    oneCube_family (divKind β) sourceKind1 _ Subtype.val Subtype.val_injective ω hω _ hCmax0 0 hδ
      (divKind_blk_nonneg β) (fun q y y' hy hy' => walk_dist_enl4_le hD q.2 hRL (hω q) hy hy')
      (fun q Φ _ f => unitV_reads hme heM hD hG q.1 Φ.U β f)
      (fun q Φ _ f y hy => unitV_van hme heM hD hG q.2 hML hRM hmM Φ.U f y hy)
      (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u huG hΦ hΦ' f => ?_)⟩
  · -- the bound of `𝒰_□`
    have hM0 : 0 ≤ M := (divKind_blk_nonneg β Φ.U f y).trans (hMb y hy)
    have hb := (hframe q.1 q.2 Φ (qsmall_of_adm hΦ)).1.1 f M hM0 hMb y hy
    rw [zpow_one]
    refine hb.trans ?_
    have hv := (WalkLocal.vectorBlockSpacing_pos S y.1).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hv) hM0
  · -- locality of `𝒰_□`
    obtain ⟨hWD, hRMT⟩ := cube_wide_rm hme heM hD q.2 hm he hWide
    show LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ.U) =
      LinearMap.toContinuousLinearMap (unitU (hD := hD) hme heM hG q.1 Φ'.U)
    rw [unitU_loc hme heM hD hG q.2 hm hRMT hn hWD Φ.U Φ'.U (fun μ x hx hx' => (hEq.2.1 μ x hx hx').1)]
  · -- holomorphy of `𝒰_□`
    obtain ⟨hWD, hRMT⟩ := cube_wide_rm hme heM hD q.2 hm he hWide
    have hQs := qsmall_of_adm hΦ
    obtain ⟨-, V, hNV, hKF, hKM, hKG⟩ := hframe q.1 q.2 _ hQs
    exact unitU_holo hme heM hD hG q.1 U v (cube_holo_inputs hme heM hD hG q.2 hm he hmM hRMT hWD U v
      (hcone q.1 _ hQs) V hNV hKF hKM hKG).1
  · -- covariance of `𝒰_□`
    have hc := cube_cov_inputs hme heM hD hG q.2 hm he hML hRM hmM Φ.U u huG (hcone q.1 Φ (qsmall_of_adm hΦ))
      (hcone q.1 (Φ.gauge u) (qsmall_of_adm hΦ'))
    exact unitU_cov hme heM hD hG q.1 Φ.U u β hc.1 f
  · -- the bound of `𝒱_□`
    have hM0 : 0 ≤ M := (divKind_blk_nonneg β Φ.U f y).trans (hMb y hy)
    have hb := (hframe q.1 q.2 Φ (qsmall_of_adm hΦ)).1.2 f M hM0 hMb y
    rw [zpow_zero, mul_one]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0)
  · -- locality of `𝒱_□`
    obtain ⟨hWD, hRMT⟩ := cube_wide_rm hme heM hD q.2 hm he hWide
    show LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ.U) =
      LinearMap.toContinuousLinearMap (unitV (hD := hD) hme heM hG q.1 Φ'.U)
    rw [unitV_loc hme heM hD hG q.2 hm hML hRM hmM hRMT hn hWD Φ.U Φ'.U
      (fun μ x hx hx' => (hEq.2.1 μ x hx hx').1)]
  · -- holomorphy of `𝒱_□`
    obtain ⟨hWD, hRMT⟩ := cube_wide_rm hme heM hD q.2 hm he hWide
    have hQs := qsmall_of_adm hΦ
    obtain ⟨-, V, hNV, hKF, hKM, hKG⟩ := hframe q.1 q.2 _ hQs
    have hCone := hcone q.1 _ hQs
    obtain ⟨hGs, hPP⟩ := cube_holo_inputs hme heM hD hG q.2 hm he hmM hRMT hWD U v hCone V hNV hKF hKM hKG
    refine unitV_holo hme heM hD hG q.2 hML hRM hmM U v hGs hPP fun c hc B => ?_
    simp only [SequenceAverages.Qseq_apply]
    exact SFAnalytic.Qcomp_analyticAt_active (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
      (fun l _ => hn l) B c.1.1 c.property.1 c.1.2.2 _ (layer_cone hD q.2 hRM hmM _ hCone c hc)
  · -- covariance of `𝒱_□`
    have hc := cube_cov_inputs hme heM hD hG q.2 hm he hML hRM hmM Φ.U u huG (hcone q.1 Φ (qsmall_of_adm hΦ))
      (hcone q.1 (Φ.gauge u) (qsmall_of_adm hΦ'))
    exact unitV_cov hme heM hD hG q.2 hML hRM hmM Φ.U u β hc.1 hc.2.1 hc.2.2 f

end WalkFamilies
end CoreLean

end
