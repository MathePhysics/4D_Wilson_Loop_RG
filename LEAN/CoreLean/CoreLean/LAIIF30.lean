module

public import CoreLean.DomainPair8
public import CoreLean.LACubeSeqBridge
public import CoreLean.LAIIF29
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The critical pairs of the charts of the restrictions to `Y` of corresponding configurations

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "so the critical pair and the transports `T` are
carried", for the charts of the potential of the space (`SpaceChoice.chart`): these live on the sequence localised to `Y`,
`localisedSeq S M₁ M_c (n + 1) Y`, which for `Y ⊂ Ω_{n+1}` is the minimal sequence of `Y` of the order `n + 1`
(`localisedSeq_of_subset`, `localisedSeq_univ`), the same over `S` and over its walk sequence (`minimalSeq_walkSeq`, by
`rfl`). The charts are carried along this equation of sequences (`supportChart_transport`, `restrict_heq`), with their
critical configurations and transformations `w_B` (`chart_heq_critical`), and `critical_grid_chart` relates the carried
charts: `((𝐔'^Y)^{w'_B})(τb) = ((𝐔^Y)^{w_B})(b)` at the bonds `b` of `Y` (`critical_grid_space`).
* `critical_grid_space`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The critical pairs of the charts of corresponding configurations on the sequences localised to `Y`** (see the
module documentation). -/
theorem critical_grid_space [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (Q : PairSetting hG G.S), Q.P.Good →
    ∀ (hmcM : Q.mc ≤ G.S.mM) (hmcM' : Q.mc ≤ G.S'.mM) (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
      (hm : G.n + 1 ≤ G.T.k) (hm' : G.n + 1 ≤ G.T'.k) (hmc : Q.mc ≤ G.T.mT) (hmc' : Q.mc ≤ G.T'.mT)
      (hm₁ : Q.P.m₁ ≤ Q.mc)
      (Yc : Set (Tor (ellT G.T.L G.T.mT))) (Yc' : Set (Tor (ellT G.T'.L G.T'.mT))) (hYΩ : Yc ⊆ G.S.Ω (G.n + 1))
      (hYΩ' : Yc' ⊆ G.S'.Ω (G.n + 1)),
    ∀ (_hZX : (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁))
        ⁻¹' Yc) ⊆ G.X) (_hZZ : G.τ.map '' (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁
            (retained_base_cells hm₁)) ⁻¹' Yc) = (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm'
                hmc') Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc'))
      (_hΩ : ∀ i, 1 ≤ i → i ≤ (G.n + 1) → G.T'.ef ⁻¹' minimalDomain G.T' Q.P.m₁ Q.mc Yc' i =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Yc i))
      (_hΩX : ∀ i, 1 ≤ i → i ≤ (G.n + 1) → G.T.ef ⁻¹' minimalDomain G.T Q.P.m₁ Q.mc Yc i ⊆ G.X)
      (_hmM : (G.n + 1) ≤ G.T.mM + G.n + 1) (_hsm : 2 * G.S.L ^ (G.n + 1) < SequenceAverages.N0 G.T)
      (_hsm' : 2 * G.S.L ^ (G.n + 1) < SequenceAverages.N0 G.T')
      (_hsz : 24 * G.S.L ^ ((G.n + 1) + 1) < SequenceAverages.N0 G.T)
      (_hsz' : 24 * G.S.L ^ ((G.n + 1) + 1) < SequenceAverages.N0 G.T')
      (_hrad : ∀ j ≤ (G.n + 1), 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc)) j 0 + 1) <
          SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc)) j 0 + 1) < SequenceAverages.N0 G.T')
      (_hrad3 : ∀ j ≤ (G.n + 1), 2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc)) j 3 + 1) <
          SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc)) j 3 + 1) < SequenceAverages.N0 G.T')
      (_hr : ∀ j < (G.n + 1), 2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) <
        SequenceAverages.N0 G.T ∧
        2 * (radL (SequenceAverages.hS G.T) j (4 * SequenceAverages.hS G.T + 1) + 1) < SequenceAverages.N0 G.T')
      (_hMesh : (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L * Q.P.R₂ * (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L ^ Q.P.m₁ ≤
          (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L ^ (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).mM) (_hϱ : Q.P.ϱ ≤ (((minimalSeq
              G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).R * (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L ^ (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm
                  hmc).mM : ℕ) : ℝ))
      (_hTor : 10 * (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L ^ (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).mM < (minimalSeq G.T
          Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).L ^ (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc).mT) (_hTor' : 10 * (minimalSeq G.T' Q.P.m₁ Q.mc Yc'
              (G.n + 1) hm' hmc').L ^ (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc').mM < (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc').L
                  ^ (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc').mT)
      (_hWide : RetainedSupportWideCollar (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ Q.P.R₂ Yc) (_hWide' :
          RetainedSupportWideCollar (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc') Q.P.m₁ Q.P.R₂ Yc')
      (Ux Vx : Config N (SequenceAverages.N0 G.S)) (Ux' Vx' : Config N (SequenceAverages.N0 G.S'))
      (hUx : ∀ x ∈ G.X, ∀ μ, Ux' (G.τ.σ μ) (G.τ.map x) = Ux μ x) (hVx : ∀ x ∈ G.X, ∀ μ, Vx' (G.τ.σ μ) (G.τ.map x) = Vx μ x)
      (d : SupportChart hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P Q.m₁_le Yc (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) ⁻¹' Yc) Ux)
        (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) ⁻¹' Yc) Vx))
      (d' : SupportChart hG (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') (Q.P.recast G.hL) Q.m₁_le Yc' (restrictSupport (retainedBaseReblock (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q.m₁_le)) ⁻¹' Yc') Ux')
        (restrictSupport (retainedBaseReblock (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q.m₁_le)) ⁻¹' Yc') Vx')),
      ∀ {ε₁ : ℝ}, 0 ≤ ε₁ → C * (Q.P.C_d * ε₁) ≤ min Q.P.aV1 r → (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * (Q.P.C_d * ε₁))) ≤ c →
      SupportedRegularData (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) (supportData hG (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P hm₁ Yc (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Ux)) ε₁ →
      ‖supportDeviation hG (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P hm₁ Yc (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Ux) (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Vx)‖ < Q.P.C_d * ε₁ →
      (∀ c, supportDeviation hG (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P hm₁ Yc (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Ux) (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Vx) c ∈ Gg.lieC) →
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Yc) μ →
        (d'.critical.gauge d'.wB) (G.τ.σ μ) (G.τ.map x) = (d.critical.gauge d.wB) μ x := by
  obtain ⟨c, C, r, hc, hC, hr, H⟩ := critical_grid_chart Gg hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC, hr, ?_⟩
  intro G hGh Q hP hmcM hmcM' hRS hRS' hm hm' hmc hmc' hm₁ Yc Yc' hYΩ hYΩ' hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz'
    hrad hrad3 hr' hMesh hϱ hTor hTor' hWide hWide' Ux Vx Ux' Vx' hUx hVx d d' ε₁ hε₁ hCa hcs hdata hdev0 hBl μ x hx
  -- the sequences localised to `Y` are the minimal sequences of `Y`
  have e : (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) = minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc :=
    ((localisedSeq_of_subset G.S G.n hm Q.P.m₁ Q.mc Yc hmcM hRS hYΩ).trans
      (localisedSeq_univ G.S G.n hm Q.P.m₁ Q.mc Yc hmcM hRS)).trans
      (minimalSeq_walkSeq G.S G.n G.mw G.hmw G.hC Q.P.m₁ Q.mc (G.n + 1) Yc hm hmc).symm
  have e' : (localisedSeq G.S' Q.P.m₁ Q.mc (G.n + 1) Yc' G.hn' hmcM' hRS') =
      minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc' :=
    ((localisedSeq_of_subset G.S' G.n hm' Q.P.m₁ Q.mc Yc' hmcM' hRS' hYΩ').trans
      (localisedSeq_univ G.S' G.n hm' Q.P.m₁ Q.mc Yc' hmcM' hRS')).trans
      (minimalSeq_walkSeq G.S' G.n G.mw G.hmw' G.hC' Q.P.m₁ Q.mc (G.n + 1) Yc' hm' hmc').symm
  -- the charts, carried to the minimal sequences
  obtain ⟨d₁, hd₁⟩ := supportChart_transport (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl
    (hm₂ := hm₁) (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl)
    (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl) d
  obtain ⟨d₁', hd₁'⟩ := supportChart_transport (hG := hG) e' (P₁ := Q.P.recast G.hL) (P₂ := Q.P.recast G.hL) HEq.rfl
    (Y₁ := Yc') (Y₂ := Yc') HEq.rfl (hm₂ := hm₁)
    (restrict_heq (hG := hG) e' (P₁ := Q.P.recast G.hL) (P₂ := Q.P.recast G.hL) HEq.rfl (Y₁ := Yc') (Y₂ := Yc') HEq.rfl
      HEq.rfl)
    (restrict_heq (hG := hG) e' (P₁ := Q.P.recast G.hL) (P₂ := Q.P.recast G.hL) HEq.rfl (Y₁ := Yc') (Y₂ := Yc') HEq.rfl
      HEq.rfl) d'
  obtain ⟨hc1, hw1, -⟩ := chart_heq_critical e HEq.rfl HEq.rfl
    (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl)
    (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl) d d₁ hd₁
  obtain ⟨hc1', hw1', -⟩ := chart_heq_critical e' HEq.rfl HEq.rfl
    (restrict_heq (hG := hG) e' (P₁ := Q.P.recast G.hL) (P₂ := Q.P.recast G.hL) HEq.rfl (Y₁ := Yc') (Y₂ := Yc') HEq.rfl
      HEq.rfl)
    (restrict_heq (hG := hG) e' (P₁ := Q.P.recast G.hL) (P₂ := Q.P.recast G.hL) HEq.rfl (Y₁ := Yc') (Y₂ := Yc') HEq.rfl
      HEq.rfl) d' d₁' hd₁'
  have hH := H G hGh Q.P hP hm hm' hmc hmc' Yc Yc' hm₁ hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz' hrad hrad3 hr' hMesh hϱ hTor
    hTor' hWide hWide' (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Ux) (restrictSupport (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc Yc (G.n + 1) hm hmc) Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc) Vx)
    (restrictSupport (retainedBaseReblock (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc') Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc') Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc') Ux') (restrictSupport (retainedBaseReblock (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc') Q.P.m₁ hm₁ (retained_base_cells hm₁)) (SeqDom.ef (retainedBaseReblock (minimalSeq G.T' Q.P.m₁ Q.mc Yc' (G.n + 1) hm' hmc') Q.P.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Yc') Vx')
    (fun μ x hx => (support_config_value_on _ _ Ux' (G.τ.σ μ) _ (hZZ ▸ G.bondsOf_map hZX hx)).trans
      ((hUx x (hZX hx.1) μ).trans (support_config_value_on _ _ Ux μ x hx).symm))
    (fun μ x hx => (support_config_value_on _ _ Vx' (G.τ.σ μ) _ (hZZ ▸ G.bondsOf_map hZX hx)).trans
      ((hVx x (hZX hx.1) μ).trans (support_config_value_on _ _ Vx μ x hx).symm)) d₁ d₁' hε₁ hCa hcs hdata hdev0 hBl μ x hx
  have e1 : d₁.critical = d.critical := eq_of_heq hc1
  have e2 : d₁.wB = d.wB := eq_of_heq hw1
  have e3 : d₁'.critical = d'.critical := eq_of_heq hc1'
  have e4 : d₁'.wB = d'.wB := eq_of_heq hw1'
  rw [← e1, ← e2, ← e3, ← e4]
  exact hH

end GridMaps
end CoreLean
