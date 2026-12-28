module

public import CoreLean.LAIIFC6
public import CoreLean.LAIIFC10
public import CoreLean.LATransBound
public import CoreLean.LADirectAgree
public import CoreLean.LAIIF28
public import CoreLean.LAIIF38
public import CoreLean.LAIIF33
public import CoreLean.LAIIF16
public import CoreLean.LAIIFC2
public import CoreLean.LAIIFC7
public import CoreLean.LAIIFC11
public import CoreLean.LAIIFC14

@[expose] public section

/-! # The comparison at the transported critical data with the rows and the fields of the cubes discharged

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, step (c) of the proof of
`eq:potentials-transported`: `VpairQ_grid_crit3R` at critical quadruples `(U_Y, 0, 0, p(U_Y))`, with its hypotheses on
the rows of the lifts and on the holomorphy of the functions of the cubes of the step discharged
(`VpairQ_grid_crit3R_KR`). The neighbourhood `O` of `0` is the set of the `B` with small rows (`rowSmall_nhds`), on which
the rows of the lifts are bounded (`rowsBounds_gridR`); the functions of the cubes are holomorphic at the fields of the
lifts in each setting by `critKf_analyticAt_F3`, the rows bounded on the local domains in each setting
(`RowsLocalBound`, the lifts lying in `Y^{∼−2}` by `ySigma_sub_cells` and `centre_sub_tildeNeg_enl2`), and
`hKan_grid` gives the two hypotheses of `VpairQ_grid_crit3R`. The functions of the constituents of the first kind are
holomorphic at the fields of the lifts by `consKfP_analyticAt_F12`, with the fixed points of the lifts (`hH1`, `hH2`) as
hypotheses; the field bounds of the
cubes are `crit_fieldBounds`, and the functions of corresponding cubes agree by `hKC_grid_gauge`. The constants are those
of `rowsBounds_gridR`, `critKf_analyticAt_F3`, `consKfP_analyticAt_F12` and `hKC_grid_gauge`. The conclusion is read at
quadruples `qa`, `qb` and a form `ATb` given by equations (in the application, the quadruples of the representatives
and the transported form), with the restrictions of the pair taken in `G.S`, `G.S'`.
* `VpairQ_grid_crit3R_KR`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp BlockFormDirichlet RetainedVariational

variable {G : WGrid} {N : ℕ} [NeZero N] {GG : GaugeGroup N}

/-- **`VpairQ_grid_crit3R` with the rows and the fields of the cubes discharged** (see the module documentation). -/
theorem VpairQ_grid_crit3R_KR (hG : GG.LieInput)
    (hGc : IsClosed GG.mats)
    (hN : 1 ≤ N)
    (hconn : IsConnected (GG.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (h28 : 28 ≤ 2 * hS G.S' + 1)
    {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
    (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    {c₄ κ κ' Bc a₅ : ℝ}
    (ha₅ : 0 < a₅)
    (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    {κp βp Bp δ θ ccube cE γ : ℝ}
    {RX : ℕ}
    {c₁₂ C₁₉ : ℝ}
    (hκ : 0 < κp)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κp βp Bp δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n))
    (hbset : ∀ (μ : Fin 4) (z : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k G.n)),
      upN (hS G.T) G.T.mT G.T.k G.n z ∈ G.X →
        (((μ, z) : Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n) ∈ bset ↔
          ((G.τ.σ μ, G.τn z) : Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n) ∈ bset'))
    (hcset : ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS G.T) G.T.mT G.T.k (G.n + 1)))
      (y' : Site (MultiscaleAverages.nn (hS G.T') G.T'.mT G.T'.k (G.n + 1))),
      upN (hS G.T) G.T.mT G.T.k G.n (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) ∈ G.X →
      MultiscaleAverages.up (hS G.T') G.T'.mT G.T'.k G.n y' = G.τn (MultiscaleAverages.up (hS G.T) G.T.mT G.T.k G.n y) →
        (((μ, y) : Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n) ∈ cset ↔
          ((G.τ.σ μ, y') : Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n) ∈ cset'))
    (rM g : ℝ)
    (hrM : 0 < rM)
    (h : ℕ) (hh28 : 28 ≤ 2 * h + 1) (hSh : hS G.S = h)
    (cb Cb cF aF CctF : ℝ) (hcbE : cb = (rowsBounds_gridR (GG := GG) hGc hN h hh28 rM hrM).choose) (hCbE : Cb = (rowsBounds_gridR (GG := GG) hGc hN h hh28 rM hrM).choose_spec.choose)
    (hcFE : cF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose) (haFE : aF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose_spec.choose)
    (hCctFE : CctF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose_spec.choose_spec.choose)
    (a₆ c₁₅ : ℝ) (ha₆E : a₆ = (consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀).choose) (hc₁₅E : c₁₅ = (consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀).choose_spec.choose)
    (cdl Cdl aK CctK c₀K : ℝ) (hcdlE : cdl = (RetainedSmallField.layerPair_ItoV_R GG hG hGc hconn R₀ hR₀ P₀ hP₀).choose) (hCdlE : Cdl = (RetainedSmallField.layerPair_ItoV_R GG hG hGc hconn R₀ hR₀ P₀ hP₀).choose_spec.choose)
    (haKE : aK = (hKC_grid_gauge (Gg := GG) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose) (hCctKE : CctK = (hKC_grid_gauge (Gg := GG) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose_spec.choose)
    (hc₀KE : c₀K = (hKC_grid_gauge (Gg := GG) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose_spec.choose_spec.choose)
    (hc₁₂ : 0 < c₁₂)
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l)
    (hR8' : 8 ≤ G.S'.R)
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆
      QSmall GG (vgHoloConst GG hGc hN (hS G.S') h28 rM hrM) 9 q)
    (hloc' : IsLocalDomains GG (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp))
    (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (U : Config N (SequenceAverages.N0 G.T))
    (v : Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T))
    (hv : LieCQuad GG v)
    (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (U' : Config N (SequenceAverages.N0 G.T'))
    (v' : Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') ×
      Form0 N (SequenceAverages.N0 G.T') × Form1 N (SequenceAverages.N0 G.T'))
    (hv' : LieCQuad GG v')
    (hs' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    {R : Set (Site (SequenceAverages.N0 G.T))}
    {Y : Finset (Tor (ellT G.T.L G.T.mT))}
    (hΦ : G.QuadCorrR (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) R (Quad.move U v) (Quad.move U' v'))
    (hR : YRegion G Y)
    (hRY : ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ ⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c →
      ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ 4) → ofs x w ∈ R)
    (hadmQ : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c)) (Quad.move U v))
    (hadm𝔔 : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c))
      (Quad.move U v))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (OD : OldTermData G.S G.n)
    (OD' : OldTermData G.S' G.n)
    (hNt : OD'.Nt = OD.Nt)
    (T : Finset (OldTerm G.S))
    (T' : Finset (OldTerm G.S'))
    (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD)
    (hT' : ∀ τ, τ ∈ T' ↔ τ.Mem OD')
    (Q : PairSetting hG G.S)
    (Q' : PairSetting hG G.S')
    (E : ℕ → TermFamily (N := N) G.S)
    (E' : ℕ → TermFamily (N := N) G.S')
    {αr₀ αr₁ : ℝ}
    (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
    (hE : G.τ.σ = 1 → ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (β β' : ℕ → ℝ)
    (hβ : ∀ j, β' j = β j)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Form1 N (SequenceAverages.N0 G.S))
    (Θc : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Form1 N (SequenceAverages.N0 G.S'))
    (Θc' : ∀ (m : Fin (G.n + 1)) (_ : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {Zq : Set (Tor (ellT G.T.L G.T.mT))}
    {Zq' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hZq : fineSet G.T Zq ⊆ G.X)
    (hZq' : G.τ.map '' fineSet G.T Zq = fineSet G.T' Zq')
    (q : PairOn (N := N) G.T Zq)
    (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (UY : Config N (SequenceAverages.N0 G.T))
    (UY' : Config N (SequenceAverages.N0 G.T'))
    (hΦY : G.QuadCorr (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)) (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY')))
    (hadmQY : WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
      (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)))
    (hadmQY' : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY')))
    (hadm𝔔Y : WalkFamilies.Admissible G.hD RW 𝔔 (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)))
    {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
    (U₀ : Config N (SequenceAverages.N0 G.S))
    (Fc : Form1 N (SequenceAverages.N0 G.S))
    (U₀' : Config N (SequenceAverages.N0 G.S'))
    (Fc' : Form1 N (SequenceAverages.N0 G.S'))
    (AT : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    -- the critical quadruples and the fields of the cubes (`critKf_analyticAt_F3` in the two settings)
    (hJ : ∀ μ x, current (PairConcrete.aC G.T) hG UY μ x ∈ GG.lieC)
    (hJ' : ∀ μ x, current (PairConcrete.aC G.T') hG UY' μ x ∈ GG.lieC)
    (hUY : UY = AverageHolo.moveC U₀ (PairConcrete.aC G.S • Fc))
    (hUY' : UY' = AverageHolo.moveC U₀' (PairConcrete.aC G.S' • Fc'))
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 G.T)),
      (∀ b ∈ γ', G.T.ef b.site ∈ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 1 (centreYc G.S G.n G.mw G.hmw G.hC Y) ∧
        G.T.ef b.plus ∈ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 1 (centreYc G.S G.n G.mw G.hmw G.hC Y)) →
      γ'.length ≤ G.T.L ^ G.n → ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hAdY' : ∀ γ' : List (Bond (SequenceAverages.N0 G.T')),
      (∀ b ∈ γ', G.T'.ef b.site ∈ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 1 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) ∧
        G.T'.ef b.plus ∈ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 1 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) →
      γ'.length ≤ G.T'.L ^ G.n → ∀ Z : Matrix (Fin N) (Fin N) ℂ, ‖Ad (UY'.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ G.T.L) (hLT' : 2 ≤ G.T'.L) (h27T : 27 ≤ G.T.R) (h27T' : 27 ≤ G.T'.R) (hθ : 0 < θ)
    (hr : G.T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ))
    (hr' : G.T'.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T'.R * G.T'.L ^ G.T'.mM : ℕ) : ℝ))
    (hc1 : 0 ≤ G.T.toContSeq.c1 (1 / 2) (θ / 2)) (hc1' : 0 ≤ G.T'.toContSeq.c1 (1 / 2) (θ / 2))
    (hL9 : 9 ≤ G.T.L) (hL9' : 9 ≤ G.T'.L) (hβ0 : 0 ≤ βp)
    (hN0 : 4 * G.T.L ^ G.n < SequenceAverages.N0 G.T) (hN0' : 4 * G.T'.L ^ G.n < SequenceAverages.N0 G.T')
    (hN4 : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T) (hN4' : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
    (hjY : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y →
      G.n ≤ (G.T.toDomSeq).sc x ∧ 1 ≤ (G.T.toDomSeq).sc x)
    (hjY' : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T'), G.T'.ef x ∈ centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) →
      G.n ≤ (G.T'.toDomSeq).sc x ∧ 1 ≤ (G.T'.toDomSeq).sc x)
    (hRMS : 2 * G.S.L ≤ G.S.R * G.S.L ^ G.S.mM) (hRMS' : 2 * G.S'.L ≤ G.S'.R * G.S'.L ^ G.S'.mM)
    (hRMT : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRMT' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    (hcO : ∀ c ∈ cset, c ∈ cO G.S G.n) (hbO : ∀ b ∈ bset, b ∈ bO G.S G.n) (hbO' : ∀ b ∈ bset', b ∈ bO G.S' G.n)
    {η : ℝ} (hη : 0 < η)
    {cdR CbR x : ℝ} (hRL : RowsLocalBound GG hG h rM cdR CbR) (hCbR : 0 ≤ CbR) (hccR : ccube ≤ cdR)
    (hxA : ‖(g : ℂ) • A‖ ≤ x) (hxT : ‖(g : ℂ) • AT‖ ≤ x)
    (hd1R : (1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x ≤ a7 (hS G.S) rM)
    (hηB : 20 * C₁₉ * G.T.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
      (‖(GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
        ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x + 2 * Lr (hS G.S) ^ (3 : ℕ) *
          (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x) ^ (2 : ℕ)))) ≤ η)
    (hSL : G.S.L = R₀.L) (hSL' : G.S'.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hSame' : Q'.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hϱ' : Q'.P.ϱ ≤ Q'.layer.ϱb)
    (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
    (hMQ' : 2 * (27 + G.S'.L) * G.S'.L ^ Q'.mc ≤ G.S'.L ^ G.S'.mM)
    (hβd : Q.βd ≤ Q.P.βb) (hβd' : Q'.βd ≤ Q'.P.βb) (hM6 : 6 ≤ G.S.L ^ G.S.mM) (hM6' : 6 ≤ G.S'.L ^ G.S'.mM)
    (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hΩ2' : G.S'.Ω (G.n + 2) = ∅)
    (hLS : 15 ≤ G.S.L) (hLS' : 15 ≤ G.S'.L) (hββ : βp = Q.βd) (hββ' : βp = Q'.βd)
    (hα₀g : 0 ≤ α₀) (hα₁g : 0 ≤ α₁) (hsmF : (G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁) ≤ cF)
    (hsmF' : (G.S'.L : ℝ) ^ G.S'.mM * (α₀ + α₁) ≤ cF) (C₁₇ : ℝ) (hC₁₇ : 0 ≤ C₁₇)
    (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * (α₀ + α₁))) ≤ 1)
    (h16' : 16 * (C₁₇ * ((G.S'.L : ℝ) ^ G.S'.mM * (α₀ + α₁))) ≤ 1)
    (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
    (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
    -- the cubes of the step in `Y^{∼−2}` and in `τ(Y)^{∼−2}` (`lem:layer-pair`(iv), `cube_inputs_grid`)
    (hqd : ∀ k : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k},
      cube0 G.S G.n k.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) →
      CubePairRep Q (G.n + 1) (Nat.succ_le_of_lt G.hn) (cube0 G.S G.n k.1) α₀ α₁
          (restrictPair G.S (cube0 G.S G.n k.1) UY (current (PairConcrete.aC G.S) hG UY))
          (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S G.n k.1)) U₀)
          (restrictForm G.S (cube0 G.S G.n k.1) Fc) ∧
        ∃ g' : Site (SequenceAverages.N0 G.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y : BPt (derivedSeq G.S hG Q.P Q.mc (G.n + 1) (Nat.succ_le_of_lt G.hn) Q.mc_le
              (cube0 G.S G.n k.1)), g' (crd G.S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S (cube0 G.S G.n k.1)) μ →
            derivedMinimiser G.S hG Q.P Q.mc (G.n + 1) (Nat.succ_le_of_lt G.hn) Q.mc_le Q.m₁_le
              (cube0 G.S G.n k.1) U₀ UY μ x = (UY.gauge g') μ x)
    (hqd' : ∀ k : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
      cube0 G.S' G.n k.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
      CubePairRep Q' (G.n + 1) (Nat.succ_le_of_lt G.hn') (cube0 G.S' G.n k.1) α₀ α₁
          (restrictPair G.S' (cube0 G.S' G.n k.1) UY' (current (PairConcrete.aC G.S') hG UY'))
          (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' G.n k.1)) U₀')
          (restrictForm G.S' (cube0 G.S' G.n k.1) Fc') ∧
        ∃ g' : Site (SequenceAverages.N0 G.S') → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y : BPt (derivedSeq G.S' hG Q'.P Q'.mc (G.n + 1) (Nat.succ_le_of_lt G.hn') Q'.mc_le
              (cube0 G.S' G.n k.1)), g' (crd G.S' 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S' (cube0 G.S' G.n k.1)) μ →
            derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1) (Nat.succ_le_of_lt G.hn') Q'.mc_le Q'.m₁_le
              (cube0 G.S' G.n k.1) U₀' UY' μ x = (UY'.gauge g') μ x)
    -- the old terms are regular terms
    {E₀ κr : ℝ} (hαr₀ : 0 < αr₀) (hαr₁ : 0 < αr₁) (hαr₀a : αr₀ ≤ aF) (hαr₁a : αr₁ ≤ aF)
    (TR : ∀ j : ℕ, OldFamily (S := G.S) Q j αr₀ αr₁ E₀ κr) (hET : ∀ j, E j = (TR j).E)
    (h𝒟 : ∀ j X, (TR j).dom.set X ⊆ 𝒟 j X)
    (TR' : ∀ j : ℕ, OldFamily (S := G.S') Q' j αr₀ αr₁ E₀ κr) (hET' : ∀ j, E' j = (TR' j).E)
    (hC1 : CctF * (2 * η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * α₀) ≤ 1)
    (hC2 : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min αr₀ αr₁)
    (hC1' : CctF * (2 * η + C₁₇ * (G.S'.L : ℝ) ^ G.S'.mM * α₀) ≤ 1)
    (hC2' : 1 ≤ (G.S'.L : ℝ) ^ OD'.Nt * min αr₀ αr₁)
    -- the functions of the constituents of the first kind at the fields of the lifts (`consKfP_analyticAt_F12` in the
    -- two settings, at the representatives of the spaces of `Zq ⊃ Y` and of `Zq' ⊃ τ(Y)`)
    (hβ1 : βp ≤ 1) (hN2n : 2 * (G.S.L ^ G.n + 2) < SequenceAverages.N0 G.S)
    (hN2n' : 2 * (G.S'.L ^ G.n + 2) < SequenceAverages.N0 G.S') (hnk : G.n + 1 ≤ G.S.k) (hnk' : G.n + 1 ≤ G.S'.k)
    (hML2 : G.S.L ^ 2 ≤ G.S.L ^ G.S.mM) (hML2' : G.S'.L ^ 2 ≤ G.S'.L ^ G.S'.mM) (hβd0 : 0 ≤ Q.βd) (hβd0' : 0 ≤ Q'.βd)
    (hαr₀6 : αr₀ ≤ a₆) (hαr₁6 : αr₁ ≤ a₆) (hα88 : αr₁ / 2 ≤ 1 / 88)
    {ηh : ℝ} (hηh0 : 0 < ηh) (hηhα : ηh ≤ c₁₅ * min αr₀ αr₁ / 3) (hηh : 2 * η < ηh)
    (hZqa : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Zq)
    (hYZa : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Zq)
    (Uxa : SupportedConfig G.S (fineSet G.S Zq) N) (A'a : XBonds G.S Zq → Matrix (Fin N) (Fin N) ℂ)
    {α₀' α₁' : ℝ} (hα₀'0 : 0 ≤ α₀') (hα₁'0 : 0 ≤ α₁') (h6a : 6 * α₀' ≤ G.S.L * αr₀) (h2a : 2 * α₁' ≤ G.S.L * αr₁)
    (hrepa : PairSpaceRep Q (G.n + 1) Zq α₀' α₁' α₀' q Uxa A'a)
    (harga : ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
      (restrictPairTo G.S Zq X q, restrictRealTo G.S Zq X Uxa) ∈ (TR j).dom.arg X)
    (hUGa : ∀ μ x, U μ x ∈ GG.carrier)
    (hUZa : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S Zq) μ →
      U μ x = supportedConfigValue G.S (fineSet G.S Zq) Uxa μ x)
    (hAZa : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S Zq) μ → v.1 μ x = formValue G.S Zq A'a μ x)
    (hZqb : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Zq')
    (hYZb : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Zq')
    (Uxb : SupportedConfig G.S' (fineSet G.S' Zq') N) (A'b : XBonds G.S' Zq' → Matrix (Fin N) (Fin N) ℂ)
    (h6b : 6 * α₀' ≤ G.S'.L * αr₀) (h2b : 2 * α₁' ≤ G.S'.L * αr₁)
    (hrepb : PairSpaceRep Q' (G.n + 1) Zq' α₀' α₁' α₀' (pairPush hZq hZq' q) Uxb A'b)
    (hargb : ∀ j X z, (OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X ⊆ Y.image G.cellMap →
      (restrictPairTo G.S' Zq' X (pairPush hZq hZq' q), restrictRealTo G.S' Zq' X Uxb) ∈ (TR' j).dom.arg X)
    (hUGb : ∀ μ x, U' μ x ∈ GG.carrier)
    (hUZb : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S' Zq') μ →
      U' μ x = supportedConfigValue G.S' (fineSet G.S' Zq') Uxb μ x)
    (hAZb : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet G.S' Zq') μ → v'.1 μ x = formValue G.S' Zq' A'b μ x)
    -- the fixed points and the summability of the walk sums at every lift (`pf_lift_half` in the two settings)
    {β₂ θ₂ γ₂ C₇ : ℝ}
    (hH1 : ∀ (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))),
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ paramCubes (S := G.T) G.S.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T)) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T) G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      (∃ D, RetainedTripleSetFixedPointsAtD (S := G.T) hG
        (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) G.S.mM G.n Yc
          ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωH ι) •
        KH ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ ν : retainedTripleSetRows (S := G.T) (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) →
          Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ω0 ι) •
        K0 ι (Quad.move U₁ v₁) (extRows (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) ν)) ∧
      (∀ g : retainedTripleFineSpace (S := G.T) hG (ZSigma G.hD G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))),
        Summable fun ι => walkParam G.S.mM G.n Yc (extendParam σ t) (ωT ι) • KT ι (Quad.move U₁ v₁) (0, 0, g.val)))
    (hH2 : ∀ (Yc : Set (Tor (ellT G.T'.L G.T'.mT))) (σ : Finset (Tor (ellT G.T'.L G.T'.mT))),
      (σ : Set (Tor (ellT G.T'.L G.T'.mT))) ⊆ paramCubes (S := G.T') G.S'.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T')) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T') × Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
        Form1 N (SequenceAverages.N0 G.T'))),
      LieCQuad GG v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp)
        (YSigma (S := G.T') G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κp) →
      ∃ D', RetainedTripleSetFixedPointsAtD (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
          Yc ωH' KH' ω0' K0' ωT' KT' (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D')
    -- the functions of corresponding cubes agree (`hKC_grid_gauge`, at the chart `d` of `lem:layer-pair`)
    (hmcS : Q.mc ≤ G.S'.mT) (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS) (hmc : Q.mc ≤ G.S.mM)
    (hαr₀K : αr₀ ≤ aK) (hαr₁K : αr₁ ≤ aK) {αl₀ αl₁ : ℝ} (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁)
    (hsml : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cdl) (hα₀e : α₀ = 2 * Cdl * (αl₀ + αl₁)) (hα₁e : α₁ = Cdl * αl₁)
    (hx : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min (c₀K / (3 * Cdl)) (min (1 / (48 * Cdl * (C₁₇ + 1)))
      (1 / (4 * CctK * Cdl * (C₁₇ + 1)))))
    (hηs : η ≤ 1 / (2 * CctK))
    (Uch Vch : SupportedConfig (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) N) (A'ch : supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) → Matrix (Fin N) (Fin N) ℂ)
    (hUGc : ∀ b, Uch b ∈ GG.carrier) (hA'c : ∀ b, A'ch b ∈ GG.lieC) (hVc : Vch = supportMove Uch A'ch)
    (hPlc : ∀ i ≤ G.n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) μ ν x →
      CoreLean.hs ((plaq (supportedConfigValue _ _ Uch) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        αl₀ * (SequenceAverages.a0 G.S / sp G.S.L G.S.k i) ^ 2)
    (hA0c : ∀ i ≤ G.n + 1, ∀ b, b.val ∈ supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) → sp G.S.L G.S.k i * ‖A'ch b‖ ≤ αl₁)
    (d : SupportChart hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hRS) Q.P Q.m₁_le (centreYc G.S G.n G.mw G.hmw G.hC Y) Uch Vch)
    (hUd : UY = d.critical) (hU₀d : U₀ = supportedConfigValue _ _ d.U₀) (hFd : Fc = d.field)
    (hUcX : ∀ y ∈ G.X, ∀ μ, UY' (G.τ.σ μ) (G.τ.map y) = UY μ y)
    (hU₀X : ∀ y ∈ G.X, ∀ μ, U₀' (G.τ.σ μ) (G.τ.map y) = U₀ μ y)
    (hFX : ∀ y ∈ G.X, ∀ μ, Fc' (G.τ.σ μ) (G.τ.map y) = Fc μ y)
    -- the functions of corresponding cubes agree also for permuted directions
    (hKσ : 1 ≤ G.n → G.τ.σ = 1 ∨ G.CubeFnsAgree hG hmM hvd hdN hdN' hTM hTM' hmn hMs hMs' Y OD OD' Q Q' E E' β β' cZ cZ'
      gg gg' UY U₀ Fc UY' U₀' Fc' η)
    -- the functions of corresponding constituents of the first kind agree also for permuted directions
    (hK1σ : G.τ.σ = 1 ∨ G.DirectFnsAgree hG hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') Y OD T E E'
      hZq hZq' q U Q.βd (2 * η))
    -- the rows of the lifts (`rowsBounds_gridR`)
    (hlev : ∀ l, 4 * hS G.S + 4 ≤ MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k l) (hR8 : 8 ≤ G.S.R)
    (hR2 : 2 * G.S.L ≤ G.T.R) (hR2' : 2 * G.S'.L ≤ G.T'.R)
    (hRMr : 2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ))
    (hRMr' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ))
    (hML : G.S.L ^ (3 : ℕ) ≤ G.S.L ^ G.mw) (hML' : G.S'.L ^ (3 : ℕ) ≤ G.S'.L ^ G.mw)
    (h𝔔b : ∀ q, QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG cb 9 q)
    (h𝔔b' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX γ βp q 0 ⊆ QSmall GG cb 9 q)
    (hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    (hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T)
    (hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T')
    (hYRR : G.T.ef ⁻¹' (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) ⊆ R)
    (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
      G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
    (hT2X : G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ G.X)
    -- the averages near the field are good (for permuted directions)
    {εg : ℝ} (hεg : 0 < εg) (hAg : ‖(g : ℂ) • A‖ ≤ εg)
    (hgO : G.GaugeGood Y cset bset rM g (Quad.move U v).U
      {B : Form1 N
    (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) | (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7
    (hS G.S) rM ∧ Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂ ∧ ‖(g : ℂ) • B‖ ≤ εg})
    (hAs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS G.S) rM ∧
      Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • A‖ ≤ c₁₂)
    (hATs : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • AT‖ ≤ a7 (hS G.S) rM ∧
      Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • AT‖ ≤ c₁₂)
    -- the quadruples and the transported form in the form in which they are read
    {qa qb : _} (hqa : qa = Quad.move U' v') (hqb : qb = Quad.move U v) {ATb : _} (hATb : ATb = G.transportNL AT) :

    VpairQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn' cset' bset' rM g
        qa (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY')) (consK12 OD' T') (consK3top G.S' G.n) (consCc G.S' G.n G.mw G.hmw' G.hC' hmn')
        (consKfP hG Q' OD' E' β' cZ' (fun X => restrictPairTo G.S' Zq' X (pairPush hZq hZq' q))
        (pairConfig G.S' (pairPush hZq hZq' q)) hc' Θc') (critKf G.hn' Q' OD' E' β' cZ' gg' UY' U₀' Fc') (Y.image G.cellMap) (G.transportNL A) ATb =
      VpairQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g
        qb (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)) (consK12 OD T) (consK3top G.S G.n) (consCc G.S G.n G.mw G.hmw G.hC hmn)
        (consKfP hG Q OD E β cZ (fun X => restrictPairTo G.S Zq X q) (pairConfig G.S q) hc Θc) (critKf G.hn Q OD E β cZ gg UY U₀ Fc) Y A AT := by
  subst hqa hqb hATb
  subst hcFE haFE hCctFE ha₆E hc₁₅E
  have hRBS := LAc.choose2' (rowsBounds_gridR (GG := GG) hGc hN h hh28 rM hrM) hcbE hCbE
  have hO1 := rowSmall_nhds (n := MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) hG (hS G.S) (rM := rM)
    (Cb := Cb) (κ := κp) (g := g) (a7_pos (h := hS G.S) hrM) hc₁₂
  have hO : {B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) | (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7
      (hS G.S) rM ∧ Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂ ∧ ‖(g : ℂ) • B‖ ≤ εg} ∈ 𝓝 0 := by
    have h2 : ∀ᶠ B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) in 𝓝 0, ‖(g : ℂ) • B‖ < εg :=
      (by fun_prop : Continuous fun B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) => ‖(g : ℂ) • B‖).continuousAt.eventually_lt
        continuousAt_const (by simpa using hεg)
    filter_upwards [hO1, h2] with B h1 h2
    exact ⟨h1.1, h1.2, h2.le⟩
  have hRBo := hRBS.2.2 G hSh hG hmM hvd hdN hdN' hmn hmn' hTM hTM' hR hlev hR2 hRMr hML hR8 hlev' hR2' hRMr' hML'
    hR8' cset bset cset' bset' hcO hcO' h𝔔b h𝔔b' hsmP hsmP' hsmw hsmw' _ _ _ _ hΦ hYRR hadmQ _ _ _ _ hΦY hadmQY OD T
    κp c₁₂ g A AT {B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) | (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7 (hS G.S) rM ∧ Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂ ∧ ‖(g : ℂ) • B‖ ≤ εg} hAs hATs (fun _ hB => ⟨hB.1, hB.2.1⟩)
  have hadmY1 := hadmQY
  rw [critQuad_move] at hadmY1
  -- the rows in the two settings on the local domains (`RowsLocalBound`), at most `Bb`
  have ehS : hS G.S' = hS G.S := congrArg (fun L => (L - 1) / 2) (show G.S'.L = G.S.L from G.hL)
  have hSh' : hS G.S' = h := ehS.trans hSh
  have hx0 : 0 ≤ x := (norm_nonneg _).trans hxA
  have hBb0 := rowsSize_nonneg hG (hS G.S) rM hCbR hx0
  have hb2 : 0 ≤ 2 * Lr (hS G.S) ^ (3 : ℕ) := mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) 3)
  have hbd : 0 ≤ 1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR := add_nonneg zero_le_one (mul_nonneg hb2 hCbR)
  have hCul : 0 ≤ Cul (hS G.S) rM := div_nonneg (by norm_num) (sq_nonneg _)
  have hmono : ∀ y : ℝ, 0 ≤ y → y ≤ x → (‖(GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
        ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * y + 2 * Lr (hS G.S) ^ (3 : ℕ) *
          (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * y) ^ (2 : ℕ)))) ≤
      (‖(GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
        ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x + 2 * Lr (hS G.S) ^ (3 : ℕ) *
          (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x) ^ (2 : ℕ)))) := fun y hy hyx => by
    have h1 := small_mono_three (norm_nonneg ((GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG))) hbd hb2 hCul zero_le_one
      hy hyx
    rwa [one_mul, one_mul] at h1
  have hxA' : ‖(g : ℂ) • G.transportNL A‖ ≤ x := by
    rw [norm_smul] at hxA ⊢
    exact (mul_le_mul_of_nonneg_left (norm_transportNL_le A) (norm_nonneg _)).trans hxA
  have hxT' : ‖(g : ℂ) • G.transportNL AT‖ ≤ x := by
    rw [norm_smul] at hxT ⊢
    exact (mul_le_mul_of_nonneg_left (norm_transportNL_le AT) (norm_nonneg _)).trans hxT
  have hmono' : ∀ y : ℝ, 0 ≤ y → y ≤ x → (‖(GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
        ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * CbR) * y + 2 * Lr (hS G.S') ^ (3 : ℕ) *
          (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * CbR) * y) ^ (2 : ℕ)))) ≤
      (‖(GG.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
        ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x + 2 * Lr (hS G.S) ^ (3 : ℕ) *
          (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * x) ^ (2 : ℕ)))) := by rw [ehS]; exact hmono
  have hd1y : ∀ y : ℝ, y ≤ x → (1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * y ≤ a7 (hS G.S) rM := fun y hy =>
    (mul_le_mul_of_nonneg_left hy hbd).trans hd1R
  have hd1y' : ∀ y : ℝ, y ≤ x → (1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * CbR) * y ≤ a7 (hS G.S') rM := by rw [ehS]; exact hd1y
  have hadmQ' := admissible_cells_pushR hmM hmn hR hsmP hsmP' hsmw hsmw' hΦ hYRR hadmQ
  have hRA := fun {Yc σ : Set (Tor (ellT G.T.L G.T.mT))} (hYs : YSigma (S := G.T) G.S.mM G.n Yc σ ⊆ _) b =>
    (layerNorm_ge _ _ b).trans ((hRL G.S G.n G.mw G.hmw G.hC hSh G.hn G.hD hlev hR2 hRMr hML hR8 hccR U v
      (hadmQ.mono hYs) cset bset hcO g A (hd1y _ hxA)).trans (hmono _ (norm_nonneg _) hxA))
  have hRA' := fun {Yc σ : Set (Tor (ellT G.T'.L G.T'.mT))} (hYs : YSigma (S := G.T') G.S'.mM G.n Yc σ ⊆ _) b =>
    (layerNorm_ge _ _ b).trans ((hRL G.S' G.n G.mw G.hmw' G.hC' hSh' G.hn' G.hD' hlev' hR2' hRMr' hML' hR8' hccR U' v'
      (hadmQ'.mono hYs) cset' bset' hcO' g (G.transportNL A) (hd1y' _ hxA')).trans (hmono' _ (norm_nonneg _) hxA'))
  have hRb := fun {Yc σ : Set (Tor (ellT G.T.L G.T.mT))} (hYs : YSigma (S := G.T) G.S.mM G.n Yc σ ⊆ _) b =>
    (layerNorm_ge _ _ b).trans ((hRL G.S G.n G.mw G.hmw G.hC hSh G.hn G.hD hlev hR2 hRMr hML hR8 hccR UY _
      (hadmQY.mono hYs) cset bset hcO g AT (hd1y _ hxT)).trans (hmono _ (norm_nonneg _) hxT))
  have hRb' := fun {Yc σ : Set (Tor (ellT G.T'.L G.T'.mT))} (hYs : YSigma (S := G.T') G.S'.mM G.n Yc σ ⊆ _) b =>
    (layerNorm_ge _ _ b).trans ((hRL G.S' G.n G.mw G.hmw' G.hC' hSh' G.hn' G.hD' hlev' hR2' hRMr' hML' hR8' hccR UY' _
      (hadmQY'.mono hYs) cset' bset' hcO' g (G.transportNL AT) (hd1y' _ hxT')).trans (hmono' _ (norm_nonneg _) hxT'))
  -- the fields of the lifts at the cubes are small (`crit_fieldBounds`), and the functions of corresponding cubes
  -- agree (`hKC_grid_gauge`; the cubes of the second setting by `cube_img_two`)
  have hPKp : ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter
      (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y))
      (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}),
      (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      ∀ w ∈ openPoly (Real.exp κp), cubePK GG hG G Q UY η c (fieldQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT
        (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
        (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))
        (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn
          (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))
          (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))
        cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)) AT
        (extendSig (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn
          (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))
          (Y₀ \ consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) w)) := by
    intro Y₀ hY₀ c hk w hw
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have hY₀L := Finset.mem_powerset.1 hpow
    have hsub' : hatCells G.S G.n G.mw G.hmw G.hC hmn (cube0 G.S G.n c.1) ⊆ Y₀ := (Finset.mem_filter.1 hk).2
    have hk0 : cube0 G.S G.n c.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
      have h := cube0_sub_tildeNeg G.S G.n G.mw G.hmw G.hC hmn (Nat.le_of_lt G.hn) c.1 Y₀ hY₀L hsub'
      rw [henl] at h
      exact h
    have hY₀Y : centreYc G.S G.n G.mw G.hmw G.hC Y₀ ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
      have h := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ hY₀L
      rw [henl] at h
      exact h
    have hYs := (ySigma_sub_cells (T := G.T) G.S.mM G.n hsub' ((finT_liftF_sub (T := G.T)
      (σ₀ := centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (hatCells G.S G.n G.mw G.hmw G.hC hmn (cube0 G.S G.n c.1)))
      (σ := Y₀ \ hatCells G.S G.n G.mw G.hmw G.hC hmn (cube0 G.S G.n c.1))).trans
      Finset.sdiff_subset)).trans (Set.preimage_mono hY₀Y)
    -- the rows of the lift at the cube, with `consCc` of the cube written as its cells
    have h𝔟c := hRBo.2.2.2.2.1 Y₀ hY₀ _ hk
    rw [show consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) =
      hatCells G.S G.n G.mw G.hmw G.hC hmn (cube0 G.S G.n c.1) from rfl] at h𝔟c
    obtain ⟨hlie, hFB⟩ := crit_fieldBounds G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn cset bset rM g G.hn Y (fun _ => hPF _) UY hJ hadmY1 AT
      hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN0 hN4 (hjY (one_le_of_mem_consK3top (Finset.mem_filter.1 hk).1)) hAdY hBb0
      hηB c hk0 _ hYs h𝔟c
      (fun c h => rowsQ_support G.S G.n G.mw G.hmw G.hC G.hn hRMS hRMT hG cset bset hcO hbO rM g _ _ c h)
      (hRb hYs) _
      (fun i => norm_extendSig_lt _ (Real.exp_pos κp) hw i)
    rw [hββ] at hFB
    exact ⟨hlie, hFB⟩
  obtain ⟨cdl₃, Cdl₃, -, -, -, -, -, hcdl₃, hCdl₃, HKS⟩ := LAc.choose5_3' (hKC_grid_gauge (Gg := GG) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀) haKE hCctKE hc₀KE
  have eC : Cdl = Cdl₃ := hCdlE.trans hCdl₃.symm
  subst eC
  have hKCp := fun hn : 1 ≤ G.n => (hKσ hn).elim (fun hσ => by
    haveI : G.DirFixed := ⟨hσ⟩
    exact HKS G hmM hvd hdN hdN' hTM hTM' hmn (by rw [← hmM]; exact hmn') hMs hMs' h3s hR OD OD'
      hNt hRS hΩ2 hLS hn Q hmcS Q' hQ' hSL hSame hϱ hMQ hβd hmc hαr₀ hαr₁ hαr₀K hαr₁K hαl₀ hαl₁
      (hsml.trans_eq (hcdlE.trans hcdl₃.symm)) hα₀e hα₁e E E' 𝒟 (hE hσ)
      (fun j _ _ => ⟨E₀, κr, TR j, TR' j, hET j, hET' j, h𝒟 j⟩) β β' hβ cZ cZ' gg gg' UY U₀ Fc UY' U₀' Fc' hC₁₇ hη
      hx hηs hC2 hgg hgg' Uch Vch A'ch hUGc hA'c hVc hPlc hA0c d hUd hU₀d hFd (fun y hy μ => (congrArg (fun a => UY' a (G.τ.map y)) (G.σ_fix μ)).symm.trans (hUcX y hy μ))
      (fun y hy μ => (congrArg (fun a => U₀' a (G.τ.map y)) (G.σ_fix μ)).symm.trans (hU₀X y hy μ))
      (fun y hy μ => (congrArg (fun a => Fc' a (G.τ.map y)) (G.σ_fix μ)).symm.trans (hFX y hy μ)) hT2
      (fun c' h0 => (hqd' c' h0).1.derived_def) (fun c' h0 => (hqd' c' h0).1.derived_plaq)
      (fun c' h0 => (hqd' c' h0).1.derived_current)) (fun h => h)
  -- the inputs of the lifts (`hin_gridR`)
  have hIN := hin_gridR hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hmM hvd hdN hdN' hmn hmn' hTM hTM' hPF cset bset
    cset' bset' rM g hc₁₂ U v hv hs U' v' hv' hs' hΦ hYRR hR hadmQ OD T A hRBo.1 hRBo.2.2.1 UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)
    (critQuad_lieCQuad hG _ _ hJ) (fun _ _ _ => neg_zero.symm) UY' ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY') (critQuad_lieCQuad hG _ _ hJ')
    (fun _ _ _ => neg_zero.symm) hΦY hadmQY AT hRBo.2.2.2.2.1 hsmP hsmP' hsmw hsmw' hH1 hH2
  have hηB2 := hηB
  rw [← c1_T'_eq G (1 / 2) (θ / 2)] at hηB2
  -- the holomorphy of the functions of the constituents of the first kind (`consKfP_analyticAt_F12`, `hKan₁_grid`)
  have HF := (consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀).choose_spec.choose_spec.2.2
  have hG1 := HF G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmn
    cset bset rM g U v A Y (fun _ => hPF _) hv hs hadmQ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hβ1 hRMS hRMT hcO hbO
    hBb0 hηB hN4 hN2n Q hSL hSame hϱ hMQ hnk hRS hΩ2
    hML2 hβd0 hββ OD T hT E β cZ (pairConfig G.T q) hc Θc hαr₀ hαr₁ hαr₀6 hαr₁6 hα88 TR hET hηh0 hηhα hηh hZqa hYZa
    q Uxa A'a hα₀'0 hα₁'0 h6a h2a hrepa harga hUGa hUZa hAZa
  have hG2 := HF G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    a₅ hmn' cset' bset' rM g U' v' (G.transportNL A) (Y.image G.cellMap) (fun _ => hPF' _) hv' hs' hadmQ' hC₁₉ hLT'
    h27T' hθ hr' hc1' hL9' hβ0 hβ1 hRMS' hRMT' hcO' hbO' hBb0
    hηB2 hN4' hN2n' Q' hSL' hSame' hϱ' hMQ' hnk' hRS' hΩ2' hML2' hβd0' hββ' OD' T' hT' E' β' cZ'
    (pairConfig G.T' (pairPush hZq hZq' q)) hc' Θc' hαr₀ hαr₁ hαr₀6 hαr₁6 hα88 TR' hET' hηh0 hηhα hηh hZqb hYZb
    (pairPush hZq hZq' q) Uxb A'b hα₀'0 hα₁'0 h6b h2b hrepb hargb hUGb hUZb hAZb
  have hK1 := hKan₁_grid hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hmM hvd hdN hdN' hmn hmn' hTM hTM' cset bset cset'
    bset' rM g U v U' v' hR hMs hMs' h3s OD OD' hNt T T' hT hT' Q Q' E E' β β' cZ cZ' hc Θc hc' Θc' hZq hZq' q A
    (fun k hk hnp Cc hCc h𝔟 p hp => (hG1 k hk hnp Cc hCc h𝔟
      (hRA (ySigma_sub_cells (T := G.T) G.S.mM G.n (hCc ▸ (Finset.mem_filter.1 hk).2)
        (finT_liftF_sub.trans Finset.sdiff_subset))) p hp).1)
    (fun k hk hnp Cc hCc h𝔟 p hp => (hG2 k hk hnp Cc hCc h𝔟
      (hRA' (ySigma_sub_cells (T := G.T') G.S'.mM G.n (hCc ▸ (Finset.mem_filter.1 hk).2)
        (finT_liftF_sub.trans Finset.sdiff_subset))) p hp).1)
    hRBo.1 hRBo.2.1
  -- the functions of the constituents agree at the fields of the lifts: the moved pairs lie in the spaces of the terms
  have hKKp := fun (k : ConsIdx G.S G.n) (hk : k ∈ F12 G.S G.n G.mw G.hmw G.hC hmn OD T Y)
      (p : centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn k) → ℂ)
      (hp : ∀ i, ‖p i‖ < Real.exp κp) (H' : Form1 N (SequenceAverages.N0 G.T')) hH' => hK1σ.elim (fun hσ =>
    consKfP_consMap_Y hmM hvd hdN hdN' hmn (by rw [← hmM]; exact hmn') hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
      h3s hG hR OD OD' hNt T hT Q Q' E E' 𝒟 (hE hσ) β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq'
      q hk _ H' hH' fun j X z i he t ht =>
        have ⟨_, hV⟩ := ((hG1 k hk (fun j' z' i' h => absurd (he.symm.trans h) (by simp)) _ rfl
          (hRBo.1 k hk) (hRA (ySigma_sub_cells (T := G.T) G.S.mM G.n (Finset.mem_filter.1 hk).2
            (finT_liftF_sub.trans Finset.sdiff_subset))) p hp).2.2 j X z i he).1
        (hV t ht).mono fun _ hm => h𝒟 j X ((TR j).dom.over_set X _ _ hm))
    (fun hD => consKfP_consMap_D hmM hvd hdN hdN' hmn (by rw [← hmM]; exact hmn') hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM')
      h3s hG hR OD OD' hNt T hT Q Q' E E' β β' hβ cZ cZ' hc Θc hc' Θc' hZq hZq'
      q hk _ H' hH' U Q.βd (2 * η) hD fun j X z i he => (hG1 k hk (fun j' z' i' h => absurd (he.symm.trans h) (by simp)) _ rfl
        (hRBo.1 k hk) (hRA (ySigma_sub_cells (T := G.T) G.S.mM G.n (Finset.mem_filter.1 hk).2
          (finT_liftF_sub.trans Finset.sdiff_subset))) p hp).2.2 j X z i he |>.2)
  -- the holomorphy of the functions of the cubes at the fields of the lifts (`critKf_analyticAt_F3`, `hKan_grid`)
  have hF3S := (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose_spec.choose_spec.choose_spec.2.2.2
  have hadmY2 := hadmQY'
  rw [critQuad_move] at hadmY2
  have hKF1 := hF3S G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
    hmn cset bset rM g G.hn Y (fun _ => hPF _) UY hJ hadmY1 AT hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN0 hN4 hjY hAdY hRMS
    hRMT hcO hbO hη hBb0 hηB Q hSL hSame hϱ hMQ hβd hTM
    hM6 hRS hΩ2 hLS hββ OD E β cZ hα₀g hα₁g hsmF C₁₇ hC₁₇ h16 gg (fun k => hgg (Fin.last G.n) k) U₀ Fc hUY hqd hαr₀ hαr₁ hαr₀a hαr₁a TR hET hC1
    hC2
  have hKF2 := hF3S G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    a₅ hmn' cset' bset' rM g G.hn' (Y.image G.cellMap) (fun _ => hPF' _) UY' hJ' hadmY2 (G.transportNL AT) hC₁₉ hLT'
    h27T' hθ hr' hc1' hL9' hβ0 hN0' hN4' hjY' hAdY' hRMS' hRMT' hcO' hbO' hη
    hBb0 hηB2 Q' hSL' hSame' hϱ' hMQ' hβd' hTM' hM6' hRS'
    hΩ2' hLS' hββ' OD' E' β' cZ' hα₀g hα₁g hsmF' C₁₇ hC₁₇ h16' gg' (fun k => hgg' (Fin.last G.n) k) U₀' Fc' hUY' hqd' hαr₀ hαr₁ hαr₀a hαr₁a TR'
    hET' hC1' hC2'
  have hKan2 := hKan_grid hG ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' hmM hvd hdN hdN' hmn hmn' hTM hTM' cset bset
    cset' bset' rM g hR hMs hMs' OD OD' Q Q' E E' β β' cZ cZ' gg gg' UY U₀ UY' U₀' AT UY ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)), RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)
    UY' ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')), RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY') Fc Fc'
    (fun Y₀ hY₀ k hk Cc hCc h𝔟 p hp => (hKF1 Y₀ hY₀ k hk Cc hCc h𝔟 (hRb (by
      obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
      refine (ySigma_sub_cells (T := G.T) G.S.mM G.n (hCc ▸ (Finset.mem_filter.1 hk).2)
        (finT_liftF_sub.trans Finset.sdiff_subset)).trans fun x hx => ?_
      have h1 := centre_sub_tildeNeg_enl2 G.S G.n G.mw G.hmw G.hC hmn Y₀ (Finset.mem_powerset.1 hpow) hx
      rw [henl] at h1
      exact h1)) p hp).1)
    (fun Y₀ hY₀ k hk Cc hCc h𝔟 p hp => (hKF2 Y₀ hY₀ k hk Cc hCc h𝔟 (hRb' (by
      obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
      refine (ySigma_sub_cells (T := G.T') G.S'.mM G.n (hCc ▸ (Finset.mem_filter.1 hk).2)
        (finT_liftF_sub.trans Finset.sdiff_subset)).trans fun x hx => ?_
      have h1 := centre_sub_tildeNeg_enl2 G.S' G.n G.mw G.hmw' G.hC' hmn' Y₀ (Finset.mem_powerset.1 hpow) hx
      rw [henl] at h1
      exact h1)) p hp).1)
    hRBo.2.2.2.2.1 hRBo.2.2.2.2.2
  exact VpairQ_grid_crit3R (hG := hG) (hGc := hGc) (hN := hN) (h28 := h28) (RW := RW) (IH := IH) (I0 := I0) (IT
    := IT) (IH' := IH') (I0' := I0') (IT' := IT') (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT
    := KT) (ωH' := ωH') (KH' := KH') (ω0' := ω0') (K0' := K0') (ωT' := ωT') (KT' := KT') (𝔔 := 𝔔) (hFH := hFH)
    (hF0 := hF0) (hFT := hFT) (hmM := hmM) (hvd := hvd) (hdN := hdN) (hdN' := hdN') (hmn := hmn) (hmn' :=
    hmn') (hXcell := hXcell) (hsz := hsz) (hTM := hTM) (hsz' := hsz') (hTM' := hTM') (c₄ := c₄) (κ := κ) (κ'
    := κ') (Bc := Bc) (a₅ := a₅) (ha₅ := ha₅) (h4 := h4) (κp := κp) (βp := βp) (Bp := Bp) (δ := δ) (θ := θ)
    (ccube := ccube) (cE := cE) (γ := γ) (RX := RX) (c₁₂ := c₁₂) (C₁₉ := C₁₉) (hκ := hκ) (hPF := hPF) (hPF' :=
    hPF') (cset := cset) (bset := bset) (cset' := cset') (bset' := bset') (hbset := hbset) (hcset := hcset)
    (rM := rM) (g := g) (hrM := hrM) (hc₁₂ := hc₁₂) (hlev' := hlev') (hR8' := hR8') (h𝔔' := h𝔔') (hloc' :=
    hloc') (hcO' := hcO') (hRn := hRn) (hRn' := hRn') (U := U) (v := v) (hv := hv) (hs := hs) (U' := U') (v'
    := v') (hv' := hv') (hs' := hs') (R := R) (hΦ := hΦ) (Y := Y) (hR := hR) (hRY := hRY) (hadmQ := hadmQ)
    (hadm𝔔 := hadm𝔔) (hMs := hMs) (hMs' := hMs') (h3s := h3s) (OD := OD) (OD' := OD') (hNt := hNt) (T := T)
    (T' := T') (hT := hT) (hT' := hT') (Q := Q) (Q' := Q') (E := E) (E' := E') (β := β) (β' := β')
    (hβ := hβ) (cZ := cZ) (cZ' := cZ') (hc := hc) (Θc := Θc) (hc' := hc') (Θc' := Θc') (Zq := Zq) (Zq' := Zq')
    (hZq := hZq) (hZq' := hZq') (q := q) (A := A) (hO2 := hO2) (hDP := hDP) (O := {B : Form1 N
    (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) | (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7
    (hS G.S) rM ∧ Real.exp (112 * κp) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂ ∧ ‖(g : ℂ) • B‖ ≤ εg}) (hO := hO) (hA := ⟨hAs.1, hAs.2, hAg⟩) (hgO := hgO)
    (h𝔟K := hRBo.1) (h𝔟K' := hRBo.2.1) (hKK := hKKp) (hKan₁ := hK1.1) (hKan₁' := hK1.2) (hinK := hIN.2.1) (h𝔟S :=
    hRBo.2.2.1) (h𝔟S' := hRBo.2.2.2.1) (hinS := hIN.2.2) (UY := UY) (vY := ((0 : Form1 N (SequenceAverages.N0
    G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)), (0 : Form0 N (SequenceAverages.N0 G.T)),
    RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) UY)) (hvY := critQuad_lieCQuad
    hG _ _ hJ) (hsY := fun _ _ _ => neg_zero.symm) (UY' := UY') (vY' := ((0 : Form1 N (SequenceAverages.N0
    G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')), (0 : Form0 N (SequenceAverages.N0 G.T')),
    RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) UY'))
    (hvY' := critQuad_lieCQuad hG _ _ hJ') (hsY' := fun _ _ _ => neg_zero.symm) (hΦY := hΦY) (hadmQY :=
    hadmQY) (hadmQY' := hadmQY') (hadm𝔔Y := hadm𝔔Y) (α₀ := α₀) (α₁ := α₁) (gg := gg) (gg' := gg') (Uc := UY)
    (U₀ := U₀) (Fc := Fc) (Uc' := UY') (U₀' := U₀') (Fc' := Fc') (AT := AT) (PK := cubePK GG hG G Q
    UY η) (hPK := hPKp) (hKC := fun Y₀ hY₀ c c' hk => hKCp (one_le_of_mem_consK3top (Finset.mem_filter.1 hk).1) Y₀ hY₀ c c' hk) (h𝔟 := hRBo.2.2.2.2.1) (h𝔟' := hRBo.2.2.2.2.2) (hKan := hKan2.1) (hKan'
    := hKan2.2) (hin := hIN.1)

end WGrid
end GridMaps
end CoreLean
