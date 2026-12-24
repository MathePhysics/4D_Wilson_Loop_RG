module

public import CoreLean.GridDG26
public import CoreLean.GridDG27

@[expose] public section

/-! # `lem:derived-grid-maps`, DG11b: the statement with the constants of the theorems used

**`eq:derived-grid-maps`** in the range of the constants of `def:derived-minimiser` (as in `derived_real_part_minimal`):
there are numbers `c, r > 0`, `C ≥ 1` of `L` and `G` such that, for two settings and a grid map `τ` of `X`, the minimal
sequences of order `m` of `Z ⊂ X` and `Z'` with corresponding domains and with wide supports, gauge fields `U`, `U'` and
configurations `𝐔`, `𝐔'` on the bonds of `Z` and `Z'` equal at corresponding bonds, and a constant `ε₁` in the range
`C'_dε₁ ≤ a^v₁'`, `C·C_dε₁ ≤ min(a^v₁, r)`, `L²B₃C·C_dε₁ ≤ c`, with the data of `U` in `G` and regular with `ε₁` and the
deviation `B` of `𝐔` in `𝔤^c` with `‖B‖_∞ < C_dε₁`:

* `U_{m,Z'}(𝐔'; U')` is defined iff `U_{m,Z}(𝐔; U)` is (`WGrid.derivedChart_iff`);
* and then `U_{m,Z'}(𝐔'; U')(τb) = U_{m,Z}(𝐔; U)(b)` at the bonds `b` of `Z` (`WGrid.derived_eq`).

The orbits of the moved data in the second setting are those of `DerivedConstants.Good` (for the recast constants),
the moved data being regular by `retained_background_moved_supported_regular`; the axial transport data are those of
`retained_support_axial_good`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:derived-grid-maps`, `eq:derived-grid-maps`** (see the module documentation). -/
theorem derived_grid_maps [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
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
      {ε₁ : ℝ}, 0 ≤ ε₁ → P.C_d' * ε₁ ≤ P.aV1' → C * (P.C_d * ε₁) ≤ min P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (P.B₃ * (C * (P.C_d * ε₁))) ≤ c →
      (∀ c, supportData hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U c ∈ Gg.carrier) →
      SupportedRegularData (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells
          hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells
              hm₁)) ⁻¹' Z) (supportData hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U) ε₁ →
      (∀ c, supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V c ∈ Gg.lieC) →
      ‖supportDeviation hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U V‖ < P.C_d * ε₁ →
      (Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z U V) ↔
        Nonempty (DerivedChart G.T' hG (P.recast G.hL) mc m hm' hmc' hm₁ Z' U' V')) ∧
      (Nonempty (DerivedChart G.T hG P mc m hm hmc hm₁ Z U V) → ∀ μ x, x ∈ bondsOf (SeqDom.ef (retainedBaseReblock
          (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) μ →
        derivedMinimiserOn G.T' hG (P.recast G.hL) mc m hm' hmc' hm₁ Z' U' V' (G.τ.σ μ) (G.τ.map x) =
          derivedMinimiserOn G.T hG P mc m hm hmc hm₁ Z U V μ x) := by
  obtain ⟨cax, hcax, hAx⟩ := retained_support_axial_good Gg hG hGc h hh
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular Gg hGc (2 * h + 1)
  have hComplex := AverageHolo.carrier_le_complexified Gg hGc hconn
  refine ⟨cax, CMD, rMD, hcax, by linarith, hrMD, ?_⟩
  intro G hGh P hP mc m hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr
    hMesh hϱ hTor hTor' hWide hWide' U V U' V' hU' hV' ε₁ hε₁ hadm hCa hcs hmem hdata hBl hdev
  have hR₂5 : 5 ≤ P.R₂ := by have := hP.2.2.1; nlinarith
  have eL : (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L = (minimalSeq G.T P.m₁ mc Z m hm hmc).L := G.hL
  have hMesh' : (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L * P.R₂ * (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L ^ P.m₁ ≤
      (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').L ^ (minimalSeq G.T' P.m₁ mc Z' m hm' hmc').mM := by rw [eL]; exact hMesh
  obtain ⟨hcol, hRM, hRT, hTorA, hWideA⟩ := reblock_facts (minimalSeq G.T P.m₁ mc Z m hm hmc) hm₁ hMesh le_rfl hTor hWide hR₂5
  obtain ⟨hcol', hRM', hRT', hTorA', hWideA'⟩ := reblock_facts (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') hm₁ hMesh'
      le_rfl hTor' hWide' hR₂5
  -- the range of `ε₁`
  have hCd := P.one_le_C_d
  have hCdε : ε₁ ≤ P.C_d * ε₁ := le_mul_of_one_le_left hε₁ hCd
  have hCCd : P.C_d * ε₁ ≤ CMD * (P.C_d * ε₁) := le_mul_of_one_le_left (by positivity) (by linarith)
  have hCMDa : CMD * (P.C_d * ε₁) ≤ P.aV1 := hCa.trans (min_le_left _ _)
  have hεr : P.C_d * ε₁ ≤ rMD := hCCd.trans (hCa.trans (min_le_right _ _))
  have hB₃0 : 0 ≤ P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  have hA'L : (((retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)).L :
      ℕ) : ℝ) = (G.T.L : ℝ) := by exact_mod_cast eL
  have hcaxε : (((retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)).L :
      ℕ) : ℝ) ^ 2 * (P.B₃ * (CMD * (P.C_d * ε₁))) ≤ cax := by rw [hA'L]; exact hcs
  have hA'h : hS (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)) = h
      := by rw [← hGh]; exact G.hS_eq
  have hA'L2 : (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁ (retained_base_cells hm₁)).L = 2
      * h + 1 := by rw [← hA'h]; exact SequenceAverages.L_eq (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm'
          hmc') P.m₁ hm₁ (retained_base_cells hm₁))
  -- the fields of the first setting which are small, or minimal for the data of `U`, are good on the chains
  have hAh : hS (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) = h := hGh
  have hAxG : ∀ (X : SupportedConfig (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) N) (α : ℝ), 0 ≤ α → ((G.T.L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) hG
        (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) X α → AxGood
          (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁))
          (supportedConfigValue (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁))
            (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) X) :=
    fun X α hα hαc hX => (hAx (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) hAh hRM
      (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) hcol X α hα hαc hX).2
  have hdataC : SupportedRegularData (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z)
      (supportData hG (minimalSeq G.T P.m₁ mc Z m hm hmc) P hm₁ Z U) (CMD * (P.C_d * ε₁)) :=
    fun j μ ν x hp hc => (hdata j μ ν x hp hc).trans (hCdε.trans hCCd)
  have hOrb₀ := hP.2.2.2.2.2.2 (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) rfl rfl
    hRT hTorA Z hWide _ (CMD * (P.C_d * ε₁)) (by positivity) hCMDa hmem hdataC
  have hgm := fun X => axGood_of_orbit hComplex hAxG (α := P.B₃ * (CMD * (P.C_d * ε₁))) (by positivity) hcs hOrb₀ X
  refine ⟨G.derivedChart_iff P hm hm' hmc hmc' Z Z' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr hcol
    hcol' hRM hRM' hMesh hϱ hTor hTor' hWide hWide' U V U' V' hU' hV' (Or.inr hgm), fun hD => ?_⟩
  -- the data of `U'`
  have hmem' : ∀ c, supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL) hm₁ Z' U' c ∈ Gg.carrier :=
    (G.data_mem_iff' hm hm' hmc hmc' Z Z' hm₁ hZX hΩ hΩX hmM hsm hsm' hrad hcol hRM hRM' U hZZ hcol' U' hU').1 hmem
  have hagr : ∀ j, j ≤ m → ∀ x₀ ∈ G.X, AgreeP G.τ.σ (supportedConfigValue (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m
      hm hmc) P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T P.m₁ mc Z m hm hmc)
          P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z) U)
      (supportedConfigValue (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
          (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
              (retained_base_cells hm₁)) ⁻¹' Z') U') x₀ (G.τ.map x₀) (radL (SequenceAverages.hS (minimalSeq G.T P.m₁
                  mc Z m hm hmc)) j 3) :=
    fun j hj x₀ hx₀ => G.supported_agree' hZX U hZZ U' hU' hx₀ (hrad3 j hj).1 (hrad3 j hj).2
  have hdata' : SupportedRegularData (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
      (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
          (retained_base_cells hm₁)) ⁻¹' Z') (supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL)
              hm₁ Z' U') ε₁ :=
    (G.supportedRegularData_iff hm hm' hmc hmc' Z Z' hZX hZZ.symm hΩ hΩX hmM hsz hsz' _ _ hagr ε₁).1 hdata
  have hdataC' : SupportedRegularData (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
      (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
          (retained_base_cells hm₁)) ⁻¹' Z') (supportData hG (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') (P.recast G.hL)
              hm₁ Z' U') (P.C_d * ε₁) :=
    fun j μ ν x hp hc => (hdata' j μ ν x hp hc).trans hCdε
  -- the orbits of the moved data in the second setting
  have hOrbC := (P.recast_good G.hL hP).2.2.2.2.2.2 (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁
      hm₁ (retained_base_cells hm₁)) rfl rfl hRT' hTorA' Z' hWide'
  refine G.derived_eq P hm hm' hmc hmc' Z Z' hm₁ hGc hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr hcol hcol'
    hRM hRM' hMesh hϱ hTor' hWide' (cax := cax)
    (fun X α hα hαc hX => (hAx (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
        (retained_base_cells hm₁)) hA'h hRM' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc')
            P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Z') hcol' X α hα hαc hX).1)
    (Or.inr fun X α hα hαc hX => hAxG X α hα (by rwa [hA'L] at hαc) hX) hComplex U V U' V' hU' hV' (Or.inr hgm)
    (r₀ := P.C_d * ε₁) (fun B hB0 hBr => ?_) hdev hBl hD
  set B' := G.rowMap hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B with hB'_def
  have hB'n : ‖B'‖ ≤ P.C_d * ε₁ :=
    ((G.norm_rowMap_le hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B).trans hB0.le)
  have hB'r : ∀ c', B' c' ∈ Gg.lie := fun c' =>
    G.rowMap_mem hm hm' hmc hmc' Z Z' hZX hΩ hΩX hmM hsm hsm' B (fun Y => Y ∈ Gg.lie) Gg.zero_mem_lie hBr c'
  obtain ⟨hmv, hreg⟩ := hMD (retainedBaseReblock (minimalSeq G.T' P.m₁ mc Z' m hm' hmc') P.m₁ hm₁
      (retained_base_cells hm₁)) hA'L2 hRM' Z' hWideA' _ (P.C_d * ε₁) (by positivity) hεr hdataC' hmem' B' hB'n hB'r
  exact ⟨P.B₃ * (CMD * (P.C_d * ε₁)), by positivity, hcaxε,
    hOrbC _ (CMD * (P.C_d * ε₁)) (by positivity) hCMDa hmv hreg⟩

end GridMaps
end CoreLean
