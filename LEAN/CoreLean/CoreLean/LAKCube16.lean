module

public import CoreLean.CubeAsm2
public import CoreLean.LAKCube12
public import CoreLean.LAKCube15
public import CoreLean.LAA2Final
public import CoreLean.LAIIF6

@[expose] public section

/-! # The identity of the functions of corresponding cubes in the form asked by `VpairQ_grid_crit3`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the constituents of the third kind: `KCube_cube_grid_chart` at the
data of the critical pairs, in the form of the hypothesis `hKC` of `VpairQ_grid_crit3` with the predicate
`PK = cubePK` (`hKC_grid`).
* `cubeCritQ`, `cubeCritU`, `cubeCritA`: the pair, the configuration, and the form of the cube `□`, the restrictions to `□₀` of the
  critical configuration `U_c` with its current, of the minimal configuration `U₀`, and of the form `F`.
* `cubePK c H`: `CubeFieldSmall` of `H` on `□^{∼4}` at the configuration of `cubeCritQ` and the exponent `β_d` of the setting,
  at the number `η` (the conclusion of `crit_fieldBounds` at `H = fieldQ(…)(p)`).
* `hKC_grid`: the constants `αt₀`, `αt₁` of the regular terms and `α₀`, `α₁` of the gauges of the cubes are separate. The smallness of the gauge of the cube (`CubeGaugeSmall`, with `γ₀ = C₁₇L^{m_M}α₀`) and `Θ' ∈ G^c` in the
  second setting are derived from `cube_terms_setting` and `cube_theta_Gc` at the hypotheses of `cube_terms_v_box`
  (`CubePairRep`, the decomposition of `w`, the bounds of `𝔥`, the gauge relation); `𝔥' ∈ 𝔤^c` from the gauge;
  `formProj H = H` for `H ∈ 𝔤^c`; the carried forms from `Carried`; the image cube from `consMap3_last`; the region
  `Y₀ ⊂ Y` (`enl_sub`).
The setting of a step (`def:step-setting`, BALABAN_CORE.tex l. 7566: `R ⩾ 27`, `Ω_j = ∅` for `j > n + 1`) and
`L ⩾ 28` from the section of the localisation on (l. 7307) give `hR27`, `hΩ2`, `hL15`.
* `cubeCritQ`, `cubeCritU`, `cubeCritA`, `cubePK`, `hKC_grid`. -/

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

/-- The pair of a cube: the restriction to `□₀` of `U_c` with its current. -/
abbrev cubeCritQ {Gg : GaugeGroup N} (hG : Gg.LieInput) (S : SeqDom) (n : ℕ) (Uc : Config N (SequenceAverages.N0 S))
    (k : Fin 4 → Fin (stepQ S n)) : PairOn (N := N) S (cube0 S n k) :=
  restrictPair S (cube0 S n k) Uc (current (PairConcrete.aC S) hG Uc)

/-- The configuration of a cube: the restriction of `U₀` to the fine sites of `□₀`. -/
abbrev cubeCritU (S : SeqDom) (n : ℕ) (U₀ : Config N (SequenceAverages.N0 S)) (k : Fin 4 → Fin (stepQ S n)) :
    SupportedConfig S (fineSet S (cube0 S n k)) N :=
  RetainedVariational.restrictSupport S (fineSet S (cube0 S n k)) U₀

/-- The form of a cube: the restriction of `F` to `□₀`. -/
abbrev cubeCritA (S : SeqDom) (n : ℕ) (Fc : Form1 N (SequenceAverages.N0 S)) (k : Fin 4 → Fin (stepQ S n)) :
    XBonds S (cube0 S n k) → Mat :=
  restrictForm S (cube0 S n k) Fc

namespace WGrid

/-- **The predicate `PK` of `VpairQ_grid_crit3`**: `CubeFieldSmall` at the configuration of the pair of the cube, the
exponent `β_d` of the setting, and the number `η`. -/
def cubePK (Gg : GaugeGroup N) (hG : Gg.LieInput) (G : WGrid) (Q : PairSetting hG G.S)
    (Uc : Config N (SequenceAverages.N0 G.S)) (η : ℝ)
    (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k})
    (H : Form1 N (SequenceAverages.N0 G.S)) : Prop :=
  CubeFieldSmall Gg G.S G.n c.1 (pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1)) Q.βd η H

/-- **The hypothesis `hKC` of `VpairQ_grid_crit3` with `PK = cubePK`** (see the module documentation). -/
theorem hKC_grid {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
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
      -- the cubes of the fourth term: the hypotheses of `cube_terms_v_box` at the data of the critical pair
      (hcube : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y))
        (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}),
        (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
        CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1)
            (cubeCritA G.S G.n Fc c.1) ∧
          (∀ q U A', CubePairRep Q (G.n + 1) G.hjk (cube0 G.S G.n c.1) α₀ α₁ q U A' →
            ∃ wr wc : Site (SequenceAverages.N0 G.S) → Matˣ, (∀ x, wr x ∈ Gg.carrier) ∧
              ∀ x ∈ fineSet G.S (cube0 G.S G.n c.1), (gg (Fin.last G.n) c).w q U A' x = wr x * wc x ∧
                ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁))) ∧
          sp G.S.L G.S.k (G.n + 1) * sup1On G.S (cube4 G.S G.n c.1)
              ((gg (Fin.last G.n) c).h (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1)) ≤
            C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀ ∧
          sp G.S.L G.S.k (G.n + 1) ^ 2 * supGradOn G.S (cube4 G.S G.n c.1) (fun _ _ => 1)
              ((gg (Fin.last G.n) c).h (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1)) ≤
            C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀ ∧
          (∀ μ x, x ∈ bondsOf (fineSet G.S (cube0 G.S G.n c.1)) μ →
            (pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1)).gauge
                (cubeTheta (gg (Fin.last G.n) c) (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1)
                  (cubeCritA G.S G.n Fc c.1)) μ x =
              expU ((Complex.I * aC G.S) • (gg (Fin.last G.n) c).h (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1)
                (cubeCritA G.S G.n Fc c.1) μ x)) ∧
          ‖CubeChart.B Q G.n G.hjk c.1 (cubeCritQ hG G.S G.n Uc c.1)‖ < Q.P.C_d * cubeEps G.S Q ∧
          (∀ d, CubeChart.B Q G.n G.hjk c.1 (cubeCritQ hG G.S G.n Uc c.1) d ∈ Gg.lieC))
      (hcube' : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y))
        (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k})
        (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}),
        (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
        consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
          (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
        CubePairRep Q' (G.n + 1) hjk' (cube0 G.S' G.n c'.1) α₀ α₁ (cubeCritQ hG G.S' G.n Uc' c'.1)
            (cubeCritU G.S' G.n U₀' c'.1) (cubeCritA G.S' G.n Fc' c'.1) ∧
          ∀ y ∈ G.X, ∀ ν, pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1) ν (G.τ.map y) =
            pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1) ν y),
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
  obtain ⟨a, Cct, ha, hCct, hK⟩ := KCube_cube_grid_chart (hG := hG) hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting Gg hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀T, hc₀T, hTG⟩ := cube_theta_Gc Gg hG hGc hconn hN R₀ P₀ hP₀
  refine ⟨a, Cct, min c₀S c₀T, ha, hCct, lt_min hc₀S hc₀T, ?_⟩
  intro G _ hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s Y hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd αt₀ αt₁ hα₀ hα₁ hα₀a hα₁a α₀ α₁ hαg₀ hαg₁ hsmα E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg' Uc U₀ Fc Uc' U₀' Fc' ch ch' hgw hgh
    hgw' hgh' C₁₇ η hC₁₇ h16 hη hC1 hC2 hcube hcube'
  subst hQ'
  intro Y₀ hY₀ c c' hc e H H' hPK hC
  have hY₀Y := enl_sub hmn hY₀
  have hR₀ := YRegion.mono hR hY₀Y
  obtain ⟨hsub, hkX, hc'⟩ := consMap3_last hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
    hR₀ c c' hc e
  obtain ⟨hq, hdec, hh1, hh2, hgauge, hB, hBl⟩ := hcube Y₀ hY₀ c hc
  obtain ⟨hq', hU⟩ := hcube' Y₀ hY₀ c c' hc e
  obtain ⟨c'1, hc'1⟩ := c'
  simp only at hc'
  subst hc'
  -- the forms
  have hFS : CubeFieldSmall Gg G.S G.n c.1 (pairConfig G.S (cubeCritQ hG G.S G.n Uc c.1)) Q.βd η H := hPK
  rw [formProj_of_mem hG hFS.1]
  have hH : ∀ y ∈ G.X, ∀ ν, formProj hG H' ν (G.τ.map y) = H ν y := fun y hy ν => by
    have e := hC.1 y hy ν
    rw [G.σ_fix ν] at e
    rw [formProj_apply, e]
    exact lieCProj_coe hG (hFS.1 ν y)
  -- the gauge of the cube in the first setting
  have hM6 : 6 ≤ G.S.L ^ G.S.mM := by
    have h1 := G.hMw
    have := Nat.one_le_pow (G.mw + 1) G.S.L G.S.Lpos
    omega
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet G.S Q hSL hSame hϱ hM hTM hM6 G.n G.hjk hn1 c.1 (ch c) hαg₀ hαg₁
    (hsmα.trans (min_le_left _ _)) C₁₇ (gg (Fin.last G.n) c) (hgw c) hC₁₇ h16 hdec _ _ _ hq hh1 hh2 hgauge H η hFS.2
  have hspn := Lattices.sp_pos (k := G.S.k) G.S.Lpos G.n
  have hγ : sp G.S.L G.S.k G.n * sup1On G.S (cube4 G.S G.n c.1)
      ((gg (Fin.last G.n) c).h (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1)) ≤
      C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀ :=
    (mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono G.S (Nat.le_succ G.n))
      (supOn_nonneg fun _ => norm_nonneg _)).trans hh1
  have hGS : CubeGaugeSmall Gg G.S G.n c.1
      (cubeTheta (gg (Fin.last G.n) c) (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1))
      ((gg (Fin.last G.n) c).h (cubeCritQ hG G.S G.n Uc c.1) (cubeCritU G.S G.n U₀ c.1) (cubeCritA G.S G.n Fc c.1))
      (C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀) :=
    ⟨hΘC, hΘK, (gg (Fin.last G.n) c).lie _ _ _ hq, hγ⟩
  -- the gauge of the image cube
  have hSL' : G.S'.L = R₀.L := G.hL.trans hSL
  have hM' : 2 * (27 + G.S'.L) * G.S'.L ^ Q.mc ≤ G.S'.L ^ G.S'.mM := by rw [G.hL, hmM]; exact hM
  have hsm' : (G.S'.L : ℝ) ^ G.S'.mM * (α₀ + α₁) ≤ min c₀S c₀T := by
    rw [show G.S'.L = G.S.L from G.hL, hmM]; exact hsmα
  have hΘC' : ∀ x ∈ fineSet G.S' (cube0 G.S' G.n (imgIdx hmM hvd hdN hdN' c.1 hkX)),
      cubeTheta (gg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX))
        (cubeCritU G.S' G.n U₀' (imgIdx hmM hvd hdN hdN' c.1 hkX)) (cubeCritA G.S' G.n Fc' (imgIdx hmM hvd hdN hdN' c.1 hkX)) x ∈
        Gg.complexified := fun x _ =>
    hTG (min c₀S c₀T) (lt_min hc₀S hc₀T) (min_le_right _ _) G.S' (Q.transport G.S' G.hL hmM hmcS) hSL' hSame hϱ hM'
      hTM' G.n hjk' _ (ch' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) hαg₀ hαg₁ hsm' (gg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) (hgw' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) _ _ _ hq' x
  have hE₀ : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y₀) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z := fun j X z hMj hXY =>
    hE j X z hMj fun x hx => by
      obtain ⟨d, hd, hxd⟩ := Set.mem_iUnion₂.1 (hXY x hx)
      exact Set.mem_iUnion₂.2 ⟨d, hY₀Y hd, hxd⟩
  exact hK G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s hR₀ c.1 c.2 hsub hkX hc'1 OD OD' hNt hR27 hΩ2 hL15
    Q hmcS hSL hSame hϱ hM hβd hα₀ hα₁ hα₀a hα₁a E E' 𝒟 hE₀ hreg cZ cZ' hβ (ch c) (ch' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩)
    (cubeCritQ hG G.S G.n Uc c.1) (cubeCritQ hG G.S' G.n Uc' (imgIdx hmM hvd hdN hdN' c.1 hkX)) hU hB hBl
    (gg (Fin.last G.n) c) (gg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) (hgw c) (hgw' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩) (hgh c) (hgh' ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩)
    (cubeCritU G.S G.n U₀ c.1) (cubeCritU G.S' G.n U₀' (imgIdx hmM hvd hdN hdN' c.1 hkX))
    (cubeCritA G.S G.n Fc c.1) (cubeCritA G.S' G.n Fc' (imgIdx hmM hvd hdN hdN' c.1 hkX)) H (formProj hG H') hH
    hFS hGS hΘC' (fun μ x => (gg' (Fin.last G.n) ⟨imgIdx hmM hvd hdN hdN' c.1 hkX, hc'1⟩).lie _ _ _ hq' μ x) (formProj_mem hG H') hη hC1 hC2

end WGrid
end GridMaps
end CoreLean
