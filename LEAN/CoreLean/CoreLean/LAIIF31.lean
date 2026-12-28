module

public import CoreLean.LAPairDef
public import CoreLean.LACubeB
public import CoreLean.LAA2Final
public import CoreLean.LAIIF30
public import CoreLean.GridDG38A
public import CoreLean.LAIIF10
public import CoreLean.LAIIF21

@[expose] public section

/-! # The critical pairs of the charts of the potentials of the space, with the admissible `ε₁` of the chart

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. `critical_grid_space` takes an `ε₁` with the
data of the restriction regular, the deviation smaller than `C_dε₁` and in `𝔤^c`, on the minimal sequence of `Y`. Here
`ε₁` is that of the chart `d` itself: the chart carried to the minimal sequence (`supportChart_transport`) has the same
data, its `ε₁` is admissible (`range_of_admissible`, with the choices `C·C_d·a_{V1}' ⩽ C_d'·min(a_{V1}, r)` and
`L²B₃C·C_d·a_{V1}' ⩽ c·C_d'` of the constants of `P` after those of `critical_grid_chart`), and the deviation in `𝔤^c` is
carried along the equation of sequences (`dev_lieC_heq`) (`critical_grid_space_chart`). In the grid setting the
critical pair of the chart of the transported representative is the transported critical pair gauged by
`v = w'^{−1}_B w_t` (`critical_transported`); its statement at the constants is the definition
`CriticalTransportedStatement`, so that the existence statement stays small where the constants are chosen.
* `dev_lieC_heq`, `critical_grid_space_chart`, `CriticalTransportedStatement`, `critical_transported`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages LatticePaths RetainedSmallField SequenceIndex Blocks RetainedGauge
  RetainedUnit MultiscaleAverages RetainedVariational SequenceOperators WalkLocal BlockPaths PairConcrete
  RetainedAxialRepresentative

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `Good` depends only on the numbers of the constants and on `L`. -/
theorem good_of_same [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {L L₀ : ℕ} {P : DerivedConstants hG L}
    {P₀ : DerivedConstants hG L₀} (hP₀ : P₀.Good) (hL : L = L₀) (h : P.SameNumbers P₀) : P.Good := by
  subst hL
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  unfold DerivedConstants.Good
  rw [h1, h2, h3, h4, h5, h6]
  exact hP₀

namespace WGrid

/-- **The cells of `Y` and of `τ(Y)` correspond** in the form of `cubesOf` with the block side `L^{m_M+n}a₀` of the first
setting (`cells_image`). -/
theorem cubes_image {G : WGrid} (hmM : G.S'.mM = G.S.mM) (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ)) :
    G.T'.ef ⁻¹' cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) ↑(Y.image G.cellMap) =
      G.τ.map '' (G.T.ef ⁻¹' cubesOf G.T (piSide (S := G.T) G.S.mM G.n) ↑Y) := by
  have hcells := cells_image hmM hmn hR.lat hR.deepP hsmP hsmP'
  have hside' : piSide (S := G.T') G.S'.mM G.n = piSide (S := G.T') G.S.mM G.n := by rw [hmM]
  have e := hcells.symm
  rw [hside'] at e
  exact e

/-- `centreYc` of `τ(Y)` with the block side of the first setting. -/
theorem centreYc_image_eq {G : WGrid} (hmM : G.S'.mM = G.S.mM) (Y : Finset (Tor (ellT G.T.L G.T.mT))) :
    centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) =
      cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) ↑(Y.image G.cellMap) := by
  unfold centreYc
  rw [hmM]
  rfl

/-- **`minimal_geometry` for the cells of `Y` and of `τ(Y)`** at the order `n + 1` (the domains of the minimal sequences
correspond and lie in `X̂`, the supports have wide collars). -/
theorem minimal_geometry_centre {G : WGrid} {m₁ mc R₂ : ℕ} (hmM : G.S'.mM = G.S.mM)
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T) (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hm : G.n + 1 ≤ G.T.k) (hm' : G.n + 1 ≤ G.T'.k) (hmc : mc ≤ G.T.mT) (hmc' : mc ≤ G.T'.mT)
    (hmcM : mc + 1 ≤ G.S.mM) (hSz : GridSizesA G G.S.mM mc (G.n + 1) m₁)
    (hMesh : G.S.L * R₂ * G.S.L ^ m₁ ≤ G.S.L ^ mc) (ha : G.S.mM ≤ G.T.mT) (ha' : G.S.mM ≤ G.T'.mT) :
    (∀ i, 1 ≤ i → i ≤ G.n + 1 →
      G.T'.ef ⁻¹' minimalDomain G.T' m₁ mc (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) i =
        G.τ.map '' (G.T.ef ⁻¹' minimalDomain G.T m₁ mc (centreYc G.S G.n G.mw G.hmw G.hC Y) i)) ∧
    (∀ i, 1 ≤ i → i ≤ G.n + 1 → G.T.ef ⁻¹' minimalDomain G.T m₁ mc (centreYc G.S G.n G.mw G.hmw G.hC Y) i ⊆ G.X) ∧
    RetainedSupportWideCollar (minimalSeq G.T m₁ mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1) hm hmc) m₁ R₂
      (centreYc G.S G.n G.mw G.hmw G.hC Y) ∧
    RetainedSupportWideCollar (minimalSeq G.T' m₁ mc (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      (G.n + 1) hm' hmc') m₁ R₂ (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
  obtain ⟨hZ, hZe⟩ := G.S.L_odd.pow (n := G.S.mM + G.n)
  have hC' : (↑(Y.image G.cellMap) : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆
      Lat (ellT G.T'.L G.T'.mT) (piSide (S := G.T') G.S.mM G.n) := fun c hc => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
    exact G.cellMap_lat hvd hdN hdN' (hR.lat d hd) (hR.good d hd).2
  have hg := G.minimal_geometry (m₁ := m₁) (R₂ := R₂) (ha_le := ha) (ha_le' := ha')
    (hvd := vdA hvd (by omega : mc + (G.n + 1) ≤ G.S.mM + G.n)) hm hm' hmc hmc' (by omega) le_rfl hmcM
    (C := ↑Y) (C' := ↑(Y.image G.cellMap)) hZe.symm hSz.hm0 hSz.hm0' hSz.hszD hSz.hszD' hMesh (fun c hc => hR.lat c hc)
    hC' (ySites_X hR.marg11) (cubes_image hmM hmn hR hsmP hsmP')
  rw [centreYc_image_eq hmM Y]
  exact hg

end WGrid

/-- The deviation of the restrictions lies in `𝔤^c` along an equation of sequences. -/
theorem dev_lieC_heq [NeZero N] {Gg : GaugeGroup N} {hG : Gg.LieInput} {T₁ T₂ : SeqDom} (h : T₁ = T₂)
    {P₁ : DerivedConstants hG T₁.L} {P₂ : DerivedConstants hG T₂.L} (hP : HEq P₁ P₂)
    {hm₁ : P₁.m₁ ≤ T₁.mM} {hm₂ : P₂.m₁ ≤ T₂.mM}
    {Y₁ : Set (Tor (ellT T₁.L T₁.mT))} {Y₂ : Set (Tor (ellT T₂.L T₂.mT))} (hY : HEq Y₁ Y₂)
    {U₁ V₁ : SupportedConfig (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁))
      (SeqDom.ef (retainedBaseReblock T₁ P₁.m₁ hm₁ (retained_base_cells hm₁)) ⁻¹' Y₁) N}
    {U₂ V₂ : SupportedConfig (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂))
      (SeqDom.ef (retainedBaseReblock T₂ P₂.m₁ hm₂ (retained_base_cells hm₂)) ⁻¹' Y₂) N}
    (hU : HEq U₁ U₂) (hV : HEq V₁ V₂) (h1 : ∀ c, supportDeviation hG T₁ P₁ hm₁ Y₁ U₁ V₁ c ∈ Gg.lieC) :
    ∀ c, supportDeviation hG T₂ P₂ hm₂ Y₂ U₂ V₂ c ∈ Gg.lieC := by
  subst h
  cases eq_of_heq hP
  cases eq_of_heq hY
  cases eq_of_heq hU
  cases eq_of_heq hV
  exact h1

/-- **`critical_grid_space` at the `ε₁` of the chart of the first setting** (see the module documentation). -/
theorem critical_grid_space_chart [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧
    ∀ (G : WGrid), hS G.T = h → ∀ (Q : PairSetting hG G.S), Q.P.Good →
    ∀ (hmcM : Q.mc ≤ G.S.mM) (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R) (Q' : PairSetting hG G.S')
      (hmM₀ : G.S'.mM = G.S.mM) (_hQ' : Q' = Q.transport G.S' G.hL hmM₀ (hmcM.trans (hmM₀.symm.le.trans G.S'.mM_le)))
      (hmcM' : Q'.mc ≤ G.S'.mM)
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
      (d' : SupportChart hG (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q'.P Q'.m₁_le Yc' (restrictSupport (retainedBaseReblock (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q'.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q'.m₁_le)) ⁻¹' Yc') Ux')
        (restrictSupport (retainedBaseReblock (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q'.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq G.S' Q'.P.m₁ Q'.mc (G.n + 1) Yc' G.hn' hmcM' hRS')) Q'.m₁_le)) ⁻¹' Yc') Vx')),
      C * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * Q.P.C_d * Q.P.aV1')) ≤ c * Q.P.C_d' →
      (∀ c, supportDeviation hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P Q.m₁_le Yc (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) ⁻¹' Yc) Ux)
        (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) Yc G.hn hmcM hRS)) Q.m₁_le)) ⁻¹' Yc) Vx) c ∈ Gg.lieC) →
      ∀ μ x, x ∈ bondsOf (G.T.ef ⁻¹' Yc) μ →
        (d'.critical.gauge d'.wB) (G.τ.σ μ) (G.τ.map x) = (d.critical.gauge d.wB) μ x := by
  obtain ⟨c, C, r, hc, hC, hr, H⟩ := critical_grid_space Gg hG hGc hconn h hh
  refine ⟨c, C, r, hc, hC, hr, ?_⟩
  intro G hGh Q hP hmcM hRS hRS' Q' hmM₀ hQ' hmcM' hm hm' hmc hmc' hm₁ Yc Yc' hYΩ hYΩ' hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz'
    hrad hrad3 hr' hMesh hϱ hTor hTor' hWide hWide' Ux Vx Ux' Vx' hUx hVx d d' hPC1 hPC2 hBl
  subst hQ'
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
  have hB₃0 : 0 ≤ Q.P.B₃ := by have := hP.2.2.2.2.2.1; linarith
  have hR := range_of_admissible (L := (G.T.L : ℝ)) Q.P.one_le_C_d Q.P.C_d'_pos hC d₁.admissible hB₃0 hPC1 hPC2
  have hBl₁ := dev_lieC_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl (hm₂ := hm₁)
    (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl)
    (restrict_heq (hG := hG) e (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Yc) (Y₂ := Yc) HEq.rfl HEq.rfl) hBl
  exact H G hGh Q hP hmcM hmcM' hRS hRS' hm hm' hmc hmc' hm₁ Yc Yc' hYΩ hYΩ' hZX hZZ hΩ hΩX hmM hsm hsm' hsz hsz'
    hrad hrad3 hr' hMesh hϱ hTor hTor' hWide hWide' Ux Vx Ux' Vx' hUx hVx d d' d₁.nonneg hR.1 hR.2 d₁.data d₁.small hBl₁

namespace WGrid

/-- The statement of `critical_transported` at the constants `c`, `C`, `r`. -/
def CriticalTransportedStatement [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (h : ℕ) (c C r : ℝ) : Prop :=
    ∀ (G : WGrid), hS G.T = h → ∀ (Q : PairSetting hG G.S), Q.P.Good →
    ∀ (Q' : PairSetting hG G.S') (hmM : G.S'.mM = G.S.mM) (hmc : Q.mc ≤ G.S.mM) (hmc' : Q'.mc ≤ G.S'.mM)
      (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
      (_hQ' : Q' = Q.transport G.S' G.hL hmM (hmc.trans (hmM.symm.le.trans G.S'.mM_le)))
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hYR : YRegion G Y)
      (hYO : (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.S.Ω (G.n + 1)) (hYO' : (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) ⊆ G.S'.Ω (G.n + 1))
      (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
      (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁) (hMeshQ : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc)
      (hϱ27 : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ)) (hTorQ : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT)
      (hTorQ' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT) (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM),
      C * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 r →
      (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (C * Q.P.C_d * Q.P.aV1')) ≤ c * Q.P.C_d' →
    ∀ {Z : Set (Tor (ellT G.T.L G.T.mT))} {Z' : Set (Tor (ellT G.T'.L G.T'.mT))} (hZq : fineSet G.T Z ⊆ G.X)
      (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z') (q : PairOn (N := N) G.T Z) {α₀ α₁ : ℝ}
      (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q α₀ α₁)
      (c' : SpaceChoice hG G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) (pairPush hZq hZq' q) α₀ α₁),
      c'.Ux = (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1 →
      (∀ b, supportDeviation hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P Q.m₁_le (centreYc G.S G.n G.mw G.hmw G.hC Y)
        (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) (supportedConfigValue G.S (fineSet G.S Z) c.Ux))
        (restrictSupport (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS)) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS)) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) (pairConfig G.S q)) b ∈ Gg.lieC) →
      (∀ z, (c'.chart.wB z)⁻¹ * G.unitT c.chart.wB z ∈ Gg.complexified) →
      (∀ b : supportBondSet G.T' (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))), (RetainedUnit.chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) b.val.1 b.val.2 =
        ((G.cfgT (RetainedUnit.chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)).gauge (fun y => (c'.chart.wB y)⁻¹ * G.unitT c.chart.wB y)) b.val.1 b.val.2) ∧
      (∀ μ x, IsInteriorBond G.T' (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) μ x →
        current (PairConcrete.aC G.T') hG (RetainedUnit.chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) μ x =
          Ad ((c'.chart.wB x)⁻¹ * G.unitT c.chart.wB x) (current (PairConcrete.aC G.T') hG (G.cfgT (RetainedUnit.chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) μ x))

/-- **The critical pair of the chart of the transported representative is the transported critical pair gauged by
`v = w'^{−1}_B w_t`**, on the bonds of `τ(Y)`, with the currents related by `Ad_v` on its interior bonds: the inputs
`hcrit`, `hcur` of `VpairQ_fourth_concrete4` in the second setting at the transported critical data
(`critical_grid_space_chart` with the configurations of the representative and of the pair corresponding by
`pairConfig_push`, the geometry of `minimal_geometry_centre`, then `grid_v_config`, `grid_v_current`). -/
theorem critical_transported [NeZero N] (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ (c C r : ℝ), 0 < c ∧ 1 ≤ C ∧ 0 < r ∧ CriticalTransportedStatement Gg hG h c C r := by
  have hCG := critical_grid_space_chart Gg hG hGc hconn h hh
  refine ⟨hCG.choose, hCG.choose_spec.choose, hCG.choose_spec.choose_spec.choose,
    hCG.choose_spec.choose_spec.choose_spec.1, hCG.choose_spec.choose_spec.choose_spec.2.1,
    hCG.choose_spec.choose_spec.choose_spec.2.2.1, ?_⟩
  intro G hSh Q hP Q' hmM hmc hmc' hRS hRS' hQ' hmn Y hYR hYO hYO' hsmP hsmP' hvd hdN hdN' hSz hMeshQ hϱ27 hTorQ hTorQ'
    hMQ hPC1 hPC2 Z Z' hZq hZq' q α₀ α₁ c c' hc'U hBl hvc
  have hYX := ySites_X hYR.marg11
  have hcells := cells_image hmM hmn hYR.lat hYR.deepP hsmP hsmP'
  have hmcM1 : Q.mc + 1 ≤ G.S.mM := by
    by_contra hcon
    have h1 : G.S.L ^ G.S.mM ≤ G.S.L ^ Q.mc := Nat.pow_le_pow_right G.S.Lpos (by omega)
    have h2 : G.S.L ^ Q.mc < 2 * (27 + G.S.L) * G.S.L ^ Q.mc :=
      lt_mul_of_one_lt_left (pow_pos G.S.Lpos _) (by omega)
    exact lt_irrefl _ ((h2.trans_le hMQ).trans_le h1)
  have hm' : G.n + 1 ≤ G.T'.k := by rw [show G.T'.k = G.S'.k from rfl, G.hk]; exact G.hjk
  have hmcT : Q.mc ≤ G.T.mT := hmc.trans G.S.mM_le
  have hmcT' : Q.mc ≤ G.T'.mT := hmc.trans (hmM.symm.le.trans G.S'.mM_le)
  have hgeo := minimal_geometry_centre (m₁ := Q.P.m₁) (R₂ := Q.P.R₂) hmM hmn hYR hsmP hsmP' hvd hdN hdN' G.hjk hm'
    hmcT hmcT' hmcM1 hSz hMeshQ G.S.mM_le (hmM.symm.le.trans G.S'.mM_le)
  have hTorQ'' : 10 * G.S'.L ^ Q.mc < G.S'.L ^ G.T'.mT := by rw [G.hL]; exact hTorQ'
  have hcg := hCG.choose_spec.choose_spec.choose_spec.2.2.2 G hSh Q hP hmc hRS hRS' Q' hmM hQ' hmc' G.hjk hm' hmcT
    hmcT' Q.m₁_le _ _ hYO hYO' hYX hcells hgeo.1 hgeo.2.1 (by omega) hSz.hsm hSz.hsm' hSz.hsz hSz.hsz' hSz.hrad
    hSz.hrad3 hSz.hr hMeshQ hϱ27 hTorQ hTorQ'' hgeo.2.2.1 hgeo.2.2.2 _ _ _ _
    (fun x hx μ => by rw [hc'U]; exact pairConfig_push hZq hZq' _ hx μ)
    (fun x hx μ => pairConfig_push hZq hZq' q hx μ) c.chart c'.chart hPC1 hPC2 hBl
  exact ⟨fun b => grid_v_config hYX hcells c.chart.critical c.chart.wB c'.chart.critical _ (fun y => c'.chart.wB y)
      (G.unitT c.chart.wB) hcg (fun μ x hx => cfgT_map _ (hYX hx.1) μ) (fun x hx => unitT_map _ (hYX hx)) b.val.1 b.val.2
      b.property,
    fun μ x hb => grid_v_current hG hYX hcells c.chart.critical c.chart.wB c'.chart.critical _
      (fun y => c'.chart.wB y) (G.unitT c.chart.wB) hcg (fun μ x hx => cfgT_map _ (hYX hx.1) μ)
      (fun x hx => unitT_map _ (hYX hx)) hvc μ x hb⟩

end WGrid

end GridMaps
end CoreLean
