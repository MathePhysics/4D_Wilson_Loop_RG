module

public import CoreLean.GridAxGood
public import CoreLean.GridDG28
public import CoreLean.LACriticalGrid

@[expose] public section

/-! # The critical pairs of two charts under a grid map, with the constants of the theorems used

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "so the critical pair and the transports `T` are
carried". `critical_grid` relates the critical pairs of any two charts `d`, `d'` of corresponding configurations,
`((𝐔'^Y)^{w'_B})(τb) = ((𝐔^Y)^{w_B})(b)` at the bonds of the support, given the orbits of the moved data and the axial
transport data in the second setting. `critical_grid_chart` discharges these as `derived_grid_maps` does: there are
`c, r > 0`, `C ≥ 1` of `L` and `G` such that the relation holds whenever there is an `ε₁` in the range
`C·C_dε₁ ≤ min(a^v₁, r)`, `L²B₃C·C_dε₁ ≤ c` with the data of `U` regular with `ε₁` and `‖B‖ < C_dε₁` (as in
`derived_grid_maps`; the `ε₁` of the charts is not used), the deviation of the first setting has values in `𝔤^c`, and the
geometric hypotheses of `derived_grid_maps` hold. The orbits are those of `DerivedConstants.Good` of the recast constants
(the moved data being regular by `retained_background_moved_supported_regular`, with the data of `U'` carried from those
of `U`, regular with `ε₁`: `data_mem_iff'`, `supportedRegularData_iff`), the axial
data those of `retained_support_axial_chart`, and the deviation of the first setting is below `C_dε'₁`: it vanishes off
the retained bonds, so `‖B‖ ≤ ‖τB‖ = ‖B'‖ < C_dε'₁` (`norm_le_rowMap`, `devRow_push'`, `d'.small`).
* `critical_grid_chart`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The critical pairs of two charts under a grid map** (see the module documentation). -/
theorem critical_grid_chart [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (P : DerivedConstants hG G.T.L), P.Good →
    ∀ {mc m : ℕ} (hm : m ≤ G.T.k) (hm' : m ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
      (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT))) (hm₁ : P.m₁ ≤ mc),
    ∀ (_hZX : (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁))
        ⁻¹' Z) ⊆ G.X) (_hZZ : G.τ.map '' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
            (retained_base_cells hm₁)) ⁻¹' Z) = (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm'
                hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z'))
      (_hΩ : ∀ i, 1 ≤ i → i ≤ m → G.T'.ef ⁻¹' minimalDomain G.T' P.m₁ mc Z' i =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i))
      (_hΩX : ∀ i, 1 ≤ i → i ≤ m → G.T.ef ⁻¹' minimalDomain G.T P.m₁ mc Z i ⊆ G.X)
      (_hmM : m ≤ G.T.mM + G.n + 1) (_hsm : 2 * G.S.L ^ m < SequenceAverages.N0 G.T)
      (_hsm' : 2 * G.S.L ^ m < SequenceAverages.N0 G.T')
      (_hsz : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T)
      (_hsz' : 24 * G.S.L ^ (m + 1) < SequenceAverages.N0 G.T')
      (_hrad : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (minimalSeq G.T P.m₁ mc Z m hm hmc)) j 0 + 1) <
          SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS (minimalSeq G.T P.m₁ mc Z m hm hmc)) j 0 + 1) < SequenceAverages.N0 G.T')
      (_hrad3 : ∀ j ≤ m, 2 * (radL (SequenceAverages.hS (minimalSeq G.T P.m₁ mc Z m hm hmc)) j 3 + 1) <
          SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS (minimalSeq G.T P.m₁ mc Z m hm hmc)) j 3 + 1) < SequenceAverages.N0 G.T')
      (_hr : ∀ j < m, 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
        SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
      (_hMesh : (minimalSeq G.T P.m₁ mc Z m hm hmc).L * P.R₂ * (minimalSeq G.T P.m₁ mc Z m hm hmc).L ^ P.m₁ ≤
          (minimalSeq G.T P.m₁ mc Z m hm hmc).L ^ (minimalSeq G.T P.m₁ mc Z m hm hmc).mM) (_hϱ : P.ϱ ≤ (((minimalSeq
              G.T P.m₁ mc Z m hm hmc).R * (minimalSeq G.T P.m₁ mc Z m hm hmc).L ^ (minimalSeq G.T P.m₁ mc Z m hm
                  hmc).mM : ℕ) : ℝ))
      (_hTor : 10 * (minimalSeq G.T P.m₁ mc Z m hm hmc).L ^ (minimalSeq G.T P.m₁ mc Z m hm hmc).mM < (minimalSeq G.T
          P.m₁ mc Z m hm hmc).L ^ (minimalSeq G.T P.m₁ mc Z m hm hmc).mT) (_hTor' : 10 * (minimalSeq G.T' P.m₁ mc Z'
              m hm' hmc').L ^ (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').mM < (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L
                  ^ (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').mT)
      (_hWide : RetainedSupportWideCollar (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ P.R₂ Z) (_hWide' :
          RetainedSupportWideCollar (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ P.R₂ Z')
      (U V : SupportedConfig (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells
          hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells
              hm₁)) ⁻¹' Z) N) (U' V' : SupportedConfig (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc')
                  P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m
                      hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') N)
      (_hU' : ∀ μ x, x ∈ bondsOf (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
          (retained_base_cells hm₁)) ⁻¹' Z) μ →
        supportedConfigValue G.T' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
            (retained_base_cells hm₁)) ⁻¹' Z') U' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (SeqDom.ef
                (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) U
                    μ x)
      (_hV' : ∀ μ x, x ∈ bondsOf (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁
          (retained_base_cells hm₁)) ⁻¹' Z) μ →
        supportedConfigValue G.T' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
            (retained_base_cells hm₁)) ⁻¹' Z') V' (G.τ.σ μ) (G.τ.map x) = supportedConfigValue G.T (SeqDom.ef
                (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) V
                    μ x)
      (d : SupportChart hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V) (d' : SupportChart hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U' V'),
      ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → C * (P.C_d * ε₁) ≤ min P.aV1 r → (G.T.L : ℝ) ^ 2 * (P.B₃ * (C * (P.C_d * ε₁))) ≤ c →
      SupportedRegularData (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) (supportData hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U) ε₁ →
      ‖supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V‖ < P.C_d * ε₁ →
      (∀ c, supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V c ∈ Gg.lieC) →
      ∀ μ x, x ∈ bondsOf (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) μ → (d'.critical.gauge d'.wB) (G.τ.σ μ) (G.τ.map x) = (d.critical.gauge d.wB) μ x := by
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_good Gg hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular Gg hGc (2 * h + 1)
  have hComplex := AverageHolo.carrier_le_complexified Gg hGc hconn
  refine ⟨cax, CMD, rMD, hcax, by linarith, hrMD, ?_⟩
  intro G hGh P hP mc m hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr
    hMesh hϱ hTor hTor' hWide hWide' U V U' V' hU' hV' d d' ε₁ hε₁ hCa hcs hdata hdev0 hBl
  have hR₂5 : 5 ≤ P.R₂ := by have := hP.2.2.1; omega
  have eL : (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L = (minimalSeq G.T P.m₁ mc Z m hm hmc).L := G.hL
  have hMesh' : (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L * P.R₂ * (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L ^ P.m₁ ≤ (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L ^ (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').mM := by rw [eL]; exact hMesh
  obtain ⟨hcol, hRM, -, -, -⟩ := reblock_facts (minimalSeq G.T P.m₁ mc Z m hm hmc) hm₁ hMesh le_rfl hTor hWide hR₂5
  obtain ⟨hcol', hRM', hRT', hTorA', hWideA'⟩ := reblock_facts (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') hm₁ hMesh' le_rfl hTor' hWide' hR₂5
  -- the range of `ε₁` of the chart of the first setting
  have hCd := P.one_le_C_d
  have hCdε : ε₁ ≤ P.C_d * ε₁ := le_mul_of_one_le_left hε₁ hCd
  have hCCd : P.C_d * ε₁ ≤ CMD * (P.C_d * ε₁) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hCMDa : CMD * (P.C_d * ε₁) ≤ P.aV1 := hCa.trans (min_le_left _ _)
  have hεr : P.C_d * ε₁ ≤ rMD := hCCd.trans (hCa.trans (min_le_right _ _))
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  have hA'L : ((((retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁))).L : ℕ) : ℝ) = (G.T.L : ℝ) := by exact_mod_cast eL
  have hcaxε : ((((retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁))).L : ℕ) : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) ≤ cax := by rw [hA'L]; exact hcs
  have hA'h : hS (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) = h := by rw [← hGh]; exact G.hS_eq
  have hA'L2 : ((retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁))).L = 2 * h + 1 := by rw [← hA'h]; exact SequenceAverages.L_eq (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁))
  -- the data of `U'`, carried from those of `U` (`data_mem_iff'`, `supportedRegularData_iff`)
  have hmem' : ∀ c, supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U' c ∈ Gg.carrier :=
    (G.data_mem_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hsm hsm' hrad hcol hRM hRM' U hZZ hcol' U' hU').1 d.data_mem
  have hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) U) (supportedConfigValue (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') U') x₀
      (G.τ.map x₀) (radL (SequenceAverages.hS (minimalSeq G.T P.m₁ mc Z m hm hmc)) j 3) :=
    fun j hj x₀ hx₀ => G.supported_agree' hZX U hZZ U' hU' hx₀ (hrad3 j hj).1 (hrad3 j hj).2
  have hdata' : SupportedRegularData (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') (supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U') ε₁ :=
    (G.supportedRegularData_iff hm hm' hmc hmc' Z Z' hZX hZZ.symm hΩ hΩX hmM hsz hsz' _ _ hagr ε₁).1 hdata
  have hdataC' : SupportedRegularData (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') (supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U') (P.C_d * ε₁) :=
    fun j μ ν x hp hc => (hdata' j μ ν x hp hc).trans hCdε
  have hOrbC := (P.recast_good G.hL hP).2.2.2.2.2.2 (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) rfl rfl hRT' hTorA' Z' hWide'
  -- the deviation of the first setting is below the radius of the chart of the second (`norm_le_rowMap`)
  have e0 : supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V = devRow (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) U V := supportDeviation_eq U V
  have e1 : supportDeviation hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U' V' = devRow (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') U' V' := supportDeviation_eq U' V'
  have e2 := G.devRow_push' hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' hrad U V hZZ U' V' hU' hV'
  have hoff : ∀ c, c ∉ BlockFormDirichlet.retainedLayerBonds (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ((retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)).ef '' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z)) → devRow (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) U V c = 0 :=
    fun c hc => by rw [← e0]; unfold supportDeviation; exact ite_eq_right_iff.2 (fun h' => absurd h' hc)
  have hdev' : ‖supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V‖ < P.C_d * d'.ε₁ := by
    rw [e0]
    refine lt_of_le_of_lt (G.norm_le_rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' _ hoff) ?_
    refine lt_of_eq_of_lt ?_ d'.small
    rw [e1]
    exact congrArg norm e2.symm
  refine G.critical_grid P hm hm' hmc hmc' Z Z' hm₁ hGc hZX hZZ hΩ hΩX hmM hsm hsm' hrad hr hcol hcol' hRM hRM'
    (cax := cax)
    (fun X α hα hαc hX => (hAxC (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) hA'h hRM' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') hcol' X α hα hαc hX).1)
    (Or.inr fun X α hα hαc hX => (hAxC (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) hGh hRM _ hcol X α hα
      (le_of_eq_of_le (congrArg (fun t : ℝ => t ^ 2 * α) (by exact_mod_cast eL.symm)) hαc) hX).2) hComplex U V U' V' hU' hV' d d'
    (r₀ := P.C_d * ε₁) (fun B hB0 _ _ hBr => ?_) hdev0 hdev' hBl
  have hB'n := (G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B).trans hB0.le
  have hB'r := G.rowMap_mem hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B (fun Y => Y ∈ Gg.lie) Gg.zero_mem_lie hBr
  obtain ⟨hmv, hreg⟩ := hMD (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) hA'L2 hRM' Z' hWideA' _ (P.C_d * ε₁) (by positivity) hεr hdataC' hmem'
    _ hB'n hB'r
  exact ⟨P.B₃ * (CMD * (P.C_d * ε₁)), by positivity, hcaxε,
    hOrbC _ (CMD * (P.C_d * ε₁)) (by positivity) hCMDa hmv hreg⟩

end GridMaps
end CoreLean
