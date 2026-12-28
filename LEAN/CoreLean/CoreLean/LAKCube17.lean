module

public import CoreLean.LAFourthConcrete4
public import CoreLean.LAKCube16
public import CoreLean.LAIIF32
public import CoreLean.LAIIF23
public import CoreLean.LAIIF37

@[expose] public section

/-! # The hypothesis `hKC` of `VpairQ_grid_crit3` from the data of the cubes at the critical pairs

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: `hKC_grid` with its
hypotheses on the cubes (`hcube`, `hcube'`) derived from the data at which `VpairQ_fourth_concrete4` is formed
(`hKC_grid_cube`).
* Setting 1, for a cube `□ ∈ F3(Y₀)`: `□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg`, `enl2Cells Y₀ = Y`); the representative
  (`hq`) and the derived configuration (`hder`) of the restriction of the critical pair, which `lem:layer-pair`(iv) gives
  (`cube_inputs_layer`); the bounds of the gauge at every representative (`hdec`, `hb`, as in `VpairQ_fourth_concrete4`),
  whose last clause gives `e^{ia₀𝔥} = 𝐔₀^w` at the restriction (`critPair_derived`); `‖B''(q)‖ < C_dε_cube` and
  `B''(q) ∈ 𝔤^c` (`cube_h_rep`).
* Setting 2: the representative at the carried data (`cubeRep_transported`, with the condition (iv) of the second
  setting `hdd`, `hdp`, `hdc` as its hypotheses), and the pair configurations carried on `X̂` (`currentPair_push`,
  `pairConfig_push`).
* `cube_inputs_layer`, `hKC_grid_cube`. -/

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

/-- **`hKC` of `VpairQ_grid_crit3` from the data of the cubes at the critical pairs** (see the module documentation). -/
theorem hKC_grid_cube {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct c₀ : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < c₀ ∧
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
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb)
      {αt₀ αt₁ : ℝ} (hα₀ : 0 < αt₀) (hα₁ : 0 < αt₁) (hα₀a : αt₀ ≤ a) (hα₁a : αt₁ ≤ a)
      {α₀ α₁ : ℝ} (hαg₀ : 0 ≤ α₀) (hαg₁ : 0 ≤ α₁) (hsmα : (G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁) ≤ c₀)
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
      {C₁₇ η : ℝ} (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁))) ≤ 1) (hη : 0 < η)
      (hC1 : Cct * (η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀) ≤ 1)
      (hC2 : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min αt₀ αt₁)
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
              expU ((Complex.I * aC G.S) • (gg (Fin.last G.n) c).h q U' A' μ x)))
      -- the representatives of the cubes in `Y^{∼−2}` at the critical pair (`lem:layer-pair`(iv), `cube_inputs_layer`)
      (hq : ∀ c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
        cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
        CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ (cubeCritQ hG G.S G.n Uc c.1)
          (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1))
      (hder : ∀ c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
        cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∃ g' : Site (SequenceAverages.N0 G.S) → Matˣ,
          (∀ y : BPt (derivedSeq G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le (cube0 G.S G.n c.1)), g' (crd G.S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n c.1)) μ →
            derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) G.hjk Q.mc_le Q.m₁_le (cube0 G.S G.n c.1) U₀ Uc μ x =
              (Uc.gauge g') μ x)
      -- the data of the second setting are those of the first, carried (`cubeRep_transported`)
      (hUcX : ∀ y ∈ G.X, ∀ μ, Uc' μ (G.τ.map y) = Uc μ y) (hU₀X : ∀ y ∈ G.X, ∀ μ, U₀' μ (G.τ.map y) = U₀ μ y)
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
  obtain ⟨a, Cct, c₀, ha, hCct, hc₀, hK⟩ := hKC_grid (hG := hG) hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀B, CB, hc₀B, hCB, hRep⟩ := cube_h_rep Gg hG hGc hN R₀ P₀ hP₀
  refine ⟨a, Cct, min c₀ c₀B, ha, hCct, lt_min hc₀ hc₀B, ?_⟩
  intro G _ hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s Y hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd αt₀ αt₁ hα₀ hα₁ hα₀a hα₁a α₀ α₁ hαg₀ hαg₁ hsmα E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg' Uc U₀ Fc Uc' U₀' Fc'
    ch ch' hgw hgh hgw' hgh' C₁₇ η hC₁₇ h16 hη hC1 hC2 hdec hb hq hder hUcX hU₀X hFX hT2 hdd hdp hdc
  subst hQ'
  refine hK G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS _ rfl hSL hSame
    hϱ hM hβd hα₀ hα₁ hα₀a hα₁a hαg₀ hαg₁ (hsmα.trans (min_le_left _ _)) E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg' Uc U₀
    Fc Uc' U₀' Fc' ch ch' hgw hgh hgw' hgh' hC₁₇ h16 hη hC1 hC2 ?_ ?_
  · -- the cubes of setting 1
    intro Y₀ hY₀ c hc
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    obtain ⟨-, hsub⟩ := Finset.mem_filter.1 hc
    have h0 : cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2
        (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
      have h := cube0_sub_tildeNeg G.S G.n G.mw G.hmw G.hC hmn (by have := G.hjk; omega) c.1 Y₀ hY₀L hsub
      rw [henl] at h
      exact h
    have hqc := hq c h0
    obtain ⟨h1, h2, hg⟩ := hb c _ _ _ hqc
    obtain ⟨-, -, hBl, -, -, hBs, -⟩ := hRep (min c₀ c₀B) (lt_min hc₀ hc₀B) (min_le_right _ _) G.S Q hSL hSame hϱ hM
      hTM G.n G.hjk c.1 (ch c) hαg₀ hαg₁ hsmα _ _ _ hqc
    exact ⟨hqc, hdec c, h1, h2, hg (critPair_derived Q G.n G.hjk c.1 U₀ Uc _ (hder c h0)), hBs, hBl⟩
  · -- the image cubes
    intro Y₀ hY₀ c c' hc e
    have hY₀Y := enl_sub hmn hY₀
    have hR₀ := YRegion.mono hR hY₀Y
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    obtain ⟨hsub, hkX, hc'⟩ := consMap3_last hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
      hR₀ c c' hc e
    obtain ⟨c'1, hc'1⟩ := c'
    simp only at hc'
    subst hc'
    have hd := deep_of_F3 hmn hR₀ c.1 hsub
    obtain ⟨hWX, hWW⟩ := cube0_map hmM hvd hdN hdN' hTM hTM' c.1 hd hkX
    have hP1 : (1 : ℤ) ≤ ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    have hbox : ∀ x ∈ fineSet G.T (cube0 G.S G.n c.1), ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) →
        ofs x w ∈ G.X ∧ ∀ μ, Uc' (G.τ.σ μ) (G.τ.map (ofs x w)) = Uc μ (ofs x w) := fun x hx w hw => by
      have hxw : ofs x w ∈ G.X := deep_of_hat hmn hR₀ hsub hx w fun ν => (hw ν).trans (by linarith only [hP1])
      exact ⟨hxw, fun μ => by rw [G.σ_fix μ]; exact hUcX _ hxw μ⟩
    have e1 := currentPair_push hG hWX hWW Uc Uc' hbox
    have hU : ∀ y ∈ G.X, ∀ ν, pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX)) ν (G.τ.map y) =
        pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1) ν y := fun y hy ν => by
      show pairConfig G.T' (restrictPair G.T' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)) Uc' (current (aC G.T') hG Uc')) ν (G.τ.map y) = _
      rw [e1]
      have e := pairConfig_push hWX hWW (restrictPair G.T (cube0 G.S G.n c.1) Uc (current (aC G.T) hG Uc)) hy ν
      rw [G.σ_fix ν] at e
      exact e
    -- `□₀` and `□'₀` as unions of cubes of an odd side
    have hY : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (stepCube G.S G.n c.1) := by
      obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S G.n c.1
      rw [e]
      exact isCubeUnion_scaleCube G.S (gridSide_pos G.S G.S.mM G.n) y hy
    have hU1 : IsCubeUnion G.T (piSide (S := G.T) G.S.mM G.n) (cube0 G.S G.n c.1) := isCubeUnion_tildeIter G.S hY 5
    have hY' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n) (stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)) := by
      obtain ⟨y, hy, e⟩ := isScaleCube_stepCube G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)
      rw [e]
      exact isCubeUnion_scaleCube G.S' (gridSide_pos G.S' G.S'.mM G.n) y hy
    have hU1' : IsCubeUnion G.T' (piSide (S := G.T') G.S.mM G.n) (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)) := by
      obtain ⟨C₀, hC₀, e₀⟩ := isCubeUnion_tildeIter G.S' hY' 5
      have hs : gridSide G.S' (G.S'.L ^ G.S'.mM) G.n = piSide (S := G.T') G.S.mM G.n := gridSide_eq_piSideT' hmM G.n
      refine ⟨C₀, by rw [← hs]; exact hC₀, ?_⟩
      show cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX) = cubesOf G.T' (piSide (S := G.T') G.S.mM G.n) C₀
      rw [← hs]
      exact e₀
    obtain ⟨C, hC, hCe⟩ := hU1
    obtain ⟨C', hC', hCe'⟩ := hU1'
    have hodd := piSide_odd (S := G.T) G.S.mM G.n
    have hodd' := piSide_odd (S := G.T') G.S.mM G.n
    have eL : 2 * (G.T'.L ^ (G.S.mM + G.n) / 2) + 1 = 2 * (G.T.L ^ (G.S.mM + G.n) / 2) + 1 := by
      rw [show G.T'.L = G.S.L from G.hL]
      rfl
    rw [eL] at hodd'
    rw [hodd] at hC hCe
    rw [hodd'] at hC' hCe'
    have hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T := by
      have := sixtyP_lt hTM; have := pow_succ_le_P (G := G)
      have : 1 ≤ G.S.L ^ (G.n + 1) := Nat.one_le_pow _ _ G.S.Lpos
      show 4 * (G.S.L ^ (G.n + 1) + 2) < _
      omega
    have hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T' := by
      have := sixtyP_lt' hmM hTM'; have := pow_succ_le_P (G := G)
      have : 1 ≤ G.S.L ^ (G.n + 1) := Nat.one_le_pow _ _ G.S.Lpos
      show 4 * (G.S.L ^ (G.n + 1) + 2) < _
      omega
    obtain ⟨-, -, hqc⟩ : True ∧ True ∧ CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁
        (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1) := by
      refine ⟨trivial, trivial, hq c ?_⟩
      have h := cube0_sub_tildeNeg G.S G.n G.mw G.hmw G.hC hmn (by have := G.hjk; omega) c.1 Y₀ hY₀L hsub
      rw [henl] at h
      exact h
    -- `□₀ ⊂ Y^{∼−2}`, so `□'₀ ⊂ τ(Y)^{∼−2}` (`cube_img_two`)
    have hc0' := cube_img_two hmM hvd hdN hdN' hTM hTM' (by rw [hmM]; exact hmn') hT2 c.1 hd hkX (by
      have h := cube0_sub_tildeNeg G.S G.n G.mw G.hmw G.hC hmn (by have := G.hjk; omega) c.1 Y₀ hY₀L hsub
      rw [henl] at h
      exact h)
    have hq' := cubeRep_transported (Q := Q) (Q' := Q.transport G.S' G.hL hmM hmcS) (α₀ := α₀) (α₁ := α₁) rfl hC hC'
      hCe hCe' hWX hWW G.hjk hjk' hNj hNj' Uc U₀ Fc Uc' U₀' Fc' hbox (fun μ x hx => by rw [G.σ_fix μ]; exact hU₀X x (hWX hx.1) μ)
      (fun μ x hx => by rw [G.σ_fix μ]; exact hFX x (hWX hx.1) μ) hqc (hdd ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩ hc0') (hdp ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩ hc0')
      (hdc ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩ hc0')
    exact ⟨hq', hU⟩

end WGrid
end GridMaps
end CoreLean
