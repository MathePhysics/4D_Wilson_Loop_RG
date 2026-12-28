module

public import CoreLean.LAKCube17
public import CoreLean.LAKCube18

@[expose] public section

/-! # The hypothesis `hKC` of `VpairQ_grid_crit3` at the critical pair of a chart of `lem:layer-pair`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: `hKC_grid_cube` with
`U_c`, `U₀`, `F` the critical configuration, the real part, and the form of a chart `d` of `lem:layer-pair` at the
restriction to `Y`, the representatives of the cubes and their derived configurations from `lem:layer-pair`(iv)
(`cube_inputs_layer`), the gauge constants `(2C_dl(α_{l,0} + α_{l,1}), C_dlα_{l,1})`, and the four smallness conditions
from `L^{m_M}(α_{l,0} + α_{l,1}) ⩽ δ`, `η ⩽ δ'` (`kcube_smallness`) (`hKC_grid_layer`).
* `hKC_grid_layer`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp RetainedGauge RetainedVariational
  PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WGrid

/-- **`hKC` of `VpairQ_grid_crit3` at the critical pair of a chart of `lem:layer-pair`** (see the module
documentation). -/
theorem hKC_grid_layer {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct c₀ cdl Cdl : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < c₀ ∧ 0 < cdl ∧ 0 < Cdl ∧
    cdl = (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀).choose ∧ Cdl = (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀).choose_spec.choose ∧
    ∀ (G : WGrid) [G.DirFixed] (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L) (hn1 : 1 ≤ G.n)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) (Q' : PairSetting hG G.S')
      (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb) (hmc : Q.mc ≤ G.S.mM)
      {αt₀ αt₁ : ℝ} (hα₀ : 0 < αt₀) (hα₁ : 0 < αt₁) (hα₀a : αt₀ ≤ a) (hα₁a : αt₁ ≤ a)
      {αl₀ αl₁ : ℝ} (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsml : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cdl)
      {α₀ α₁ : ℝ} (hα₀e : α₀ = 2 * Cdl * (αl₀ + αl₁)) (hα₁e : α₁ = Cdl * αl₁)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j αt₀ αt₁ E₀ κ)
        (T' : OldFamily (S := G.S') Q' j αt₀ αt₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
      (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
      (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
      (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
      (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S'))
      -- the charts of the cubes and their gauges
      (ch : ∀ c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
        CubeChart Q G.n G.hjk c.1)
      (ch' : ∀ c : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        CubeChart Q' G.n hjk' c.1)
      (hgw : ∀ c q U A', (gg (Fin.last G.n) c).w q U A' = (ch c).w q U)
      (hgh : ∀ c q U A', (gg (Fin.last G.n) c).h q U A' = (ch c).h q)
      (hgw' : ∀ c q U A', (gg' (Fin.last G.n) c).w q U A' = (ch' c).w q U)
      (hgh' : ∀ c q U A', (gg' (Fin.last G.n) c).h q U A' = (ch' c).h q)
      {C₁₇ η : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hη : 0 < η)
      (hx : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min (c₀ / (3 * Cdl)) (min (1 / (48 * Cdl * (C₁₇ + 1)))
        (1 / (4 * Cct * Cdl * (C₁₇ + 1)))))
      (hηs : η ≤ 1 / (2 * Cct)) (hNtm : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min αt₀ αt₁)
      -- the gauges of the cubes at every representative (`cube_terms_v_box`, `VpairQ_fourth_concrete4`)
      (hdec : ∀ (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) q U A',
        CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 G.S) → Matˣ, (∀ x, wr x ∈ Gg.carrier) ∧
          ∀ x ∈ fineSet G.S (cube0 G.S G.n c.1), (gg (Fin.last G.n) c).w q U A' x = wr x * wc x ∧
            ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁)))
      (hb : ∀ (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) q U' A',
        CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ q U' A' →
        sp G.S.L G.S.k (G.n + 1) * sup1On G.S (cube4 G.S G.n c.1) ((gg (Fin.last G.n) c).h q U' A') ≤
          C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀ ∧
        sp G.S.L G.S.k (G.n + 1) ^ 2 * supGradOn G.S (cube4 G.S G.n c.1) (fun _ _ => 1)
          ((gg (Fin.last G.n) c).h q U' A') ≤ C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀ ∧
        ((∃ g' : Site (SequenceAverages.N0 G.S) → Matˣ,
            (∀ y : BPt (derivedSeq G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le (cube0 G.S G.n c.1)),
              g' (crd G.S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n c.1)) μ →
              cubeDerived Q G.n G.hjk c.1 q U' μ x = (pairConfig G.S q).gauge g' μ x) →
          ∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n c.1)) μ →
            (pairConfig G.S q).gauge (cubeTheta (gg (Fin.last G.n) c) q U' A') μ x =
              expU ((Complex.I * aC G.S) • (gg (Fin.last G.n) c).h q U' A' μ x))),
      -- the chart of `lem:layer-pair` at the critical pair: `U_c`, `U₀`, `F` are its critical configuration, real part, and form
    ∀ (U V : SupportedConfig (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
          G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
            (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) N)
      (A' : supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
          G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
            (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) → Mat),
      (∀ b, U b ∈ Gg.carrier) → (∀ b, A' b ∈ Gg.lieC) → V = supportMove U A' →
      (∀ i ≤ G.n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue _ _ U) μ ν x : Mat) - 1) ≤ αl₀ * (a0 G.S / sp G.S.L G.S.k i) ^ 2) →
      (∀ i ≤ G.n + 1, ∀ b, b.val ∈ supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
          (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
            G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
              (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹'
            (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) →
        sp G.S.L G.S.k i * ‖A' b‖ ≤ αl₁) →
    ∀ (d : SupportChart hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27)
        Q.P Q.m₁_le (centreYc G.S G.n G.mw G.hmw G.hC Y) U V),
      Uc = d.critical → U₀ = supportedConfigValue _ _ d.U₀ → Fc = d.field →
      -- the data of the second setting are those of the first, carried (`cubeRep_transported`)
    ∀ (hUcX : ∀ y ∈ G.X, ∀ μ, Uc' μ (G.τ.map y) = Uc μ y) (hU₀X : ∀ y ∈ G.X, ∀ μ, U₀' μ (G.τ.map y) = U₀ μ y)
      (hFX : ∀ y ∈ G.X, ∀ μ, Fc' μ (G.τ.map y) = Fc μ y)
      (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
        G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
      (hdd : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        DerivedHypotheses G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1)))
      (hdp : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1 - 1)) 2
          (cube0 G.S' G.n c'.1))) μ ν x →
        hs ((plaq (derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1))) μ ν x : Mat) - 1) ≤
          α₀ * (SequenceAverages.a0 G.S' / sp G.S'.L G.S'.k (G.n + 1)) ^ 2)
      (hdc : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        ∀ μ x, x ∈ bondsOf (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1 - 1)) 2
          (cube0 G.S' G.n c'.1))) μ →
        sp G.S'.L G.S'.k (G.n + 1) ^ 3 * ‖current (PairConcrete.aC G.S') hG (derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1)
          hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1))) μ x‖ ≤ α₀),
    ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
      ∀ H H', cubePK Gg hG G Q Uc η c H → G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))))) H H' →
      KCube Q' OD' E' β' (Fin.last G.n) c' cZ'
          ((gg' (Fin.last G.n) c').h (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (cubeTheta (gg' (Fin.last G.n) c') (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (formProj hG H') =
        KCube Q OD E β (Fin.last G.n) c cZ
          ((gg (Fin.last G.n) c).h (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (cubeTheta (gg (Fin.last G.n) c) (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (formProj hG H) := by
  obtain ⟨a, Cct, c₀, ha, hCct, hc₀, hK⟩ := hKC_grid_cube (hG := hG) hGc hconn hN R₀ (by omega) P₀ hP₀
  obtain ⟨cdl, Cdl, hcdlE, hCdlE, hcdl, hCdl, hIL⟩ := cube_inputs_layer Gg hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨a, Cct, c₀, cdl, Cdl, ha, hCct, hc₀, hcdl, hCdl, hcdlE, hCdlE, ?_⟩
  intro G _ hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s Y hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd hmc αt₀ αt₁ hα₀ hα₁ hα₀a hα₁a αl₀ αl₁ hαl₀ hαl₁ hsml α₀ α₁ hα₀e hα₁e E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg'
    Uc U₀ Fc Uc' U₀' Fc' ch ch' hgw hgh hgw' hgh' C₁₇ η hC₁₇ hη hx hηs hNtm hdec hb U V A' hUG hA'l hV hPl hA0 d hUc hU₀
    hFc hUcX hU₀X hFX hT2 hdd hdp hdc
  subst hα₀e hα₁e hUc hU₀ hFc
  obtain ⟨hs1, hs2, hs3⟩ := kcube_smallness hc₀ hCct hCdl hC₁₇ (by positivity) hαl₀.le hαl₁.le hx
    hηs
  have hYc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.S.L G.S.mT))), fun c hc => hR.lat c hc, rfl⟩
  have h0' : ∀ c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
      cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
      cube0 G.S G.n c.1 ⊆ tildeNeg G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) :=
    fun c h0 => by rw [GridMaps.gridSide_eq_piSide]; exact h0
  exact hK G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd hα₀ hα₁ hα₀a hα₁a (by positivity) (by positivity) hs1 E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg' _ _ _ Uc' U₀'
    Fc' ch ch' hgw hgh hgw' hgh' hC₁₇ hs2 hη hs3 hNtm hdec hb
    (fun c h0 => (hIL G.S G.n Q hSL hSame hϱ G.hn hΩ2 hR27 hmc hM _ hYc αl₀ αl₁ hαl₀ hαl₁ hsml U V A' hUG hA'l hV hPl
      hA0 d c.1 c.2 (h0' c h0)).1)
    (fun c h0 => (hIL G.S G.n Q hSL hSame hϱ G.hn hΩ2 hR27 hmc hM _ hYc αl₀ αl₁ hαl₀ hαl₁ hsml U V A' hUG hA'l hV hPl
      hA0 d c.1 c.2 (h0' c h0)).2)
    hUcX hU₀X hFX hT2 hdd hdp hdc

end WGrid
end GridMaps
end CoreLean
