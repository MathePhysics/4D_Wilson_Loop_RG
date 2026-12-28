module

public import CoreLean.OldFamilyFull
public import CoreLean.LAConstsT
public import CoreLean.LAIIF20
public import CoreLean.LAIIF39

@[expose] public section

/-! # The comparison of the two settings at the transported critical data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps (l. 11620), the step (c) of the proof of
`eq:potentials-transported`: the potential of the second setting at the transported representative `c'` of `τ_*q`,
with the transported critical data of the chart of the representative `c` of `q`, equals the potential of the first
setting at `c` and its chart. The quadruples of the two settings correspond (`QuadCorrR` on the fine sites of `X`,
`QuadCorr` for the critical quadruples), and `VpairQ_grid_crit3R_KR` compares the two potentials; the quadruples of the
representatives are their moves (`repQuad_eq_move`), and the transport of `A^T` is `(τ_*A)^{T_t}` (`transA_map`).
* `VspaceDef_grid_c`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps
namespace WGrid

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp BlockFormDirichlet RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem VspaceDef_grid_c (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM)
    (cb Cb : ℝ) (hcbE : cb = (rowsBounds_gridR (GG := Gg) hGc hN h h28 rM hrM).choose)
    (hCbE : Cb = (rowsBounds_gridR (GG := Gg) hGc hN h h28 rM hrM).choose_spec.choose)
    (cq Cq rq : ℝ) (hcqE : cq = LAc.ch3_1 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (hCqE : Cq = LAc.ch3_2 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (hrqE : rq = LAc.ch3_3 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (cF aF CctF : ℝ) (hcFE : cF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose)
    (haFE : aF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose_spec.choose)
    (hCctFE : CctF = (critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀).choose_spec.choose_spec.choose)
    (a₆ c₁₅ : ℝ) (ha₆E : a₆ = (consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀).choose) (hc₁₅E : c₁₅ = (consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀).choose_spec.choose)
    (aK CctK c₀K : ℝ) (haKE : aK = (hKC_grid_gauge (Gg := Gg) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose) (hCctKE : CctK = (hKC_grid_gauge (Gg := Gg) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose_spec.choose)
    (hc₀KE : c₀K = (hKC_grid_gauge (Gg := Gg) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀).choose_spec.choose_spec.choose)
    (ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj : ℝ)
    (hctE : ct = LAc.ctA Gg hG hGc hconn R₀ P₀ hP₀)
    (hcGE : cG = LAc.cG Gg hG hGc hconn R₀ P₀ hP₀)
    (hcdlE : cdl = LAc.cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hCdlE : Cdl = LAc.Cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hcdl₂E : cdl₂ = LAc.cdl₂ Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hCdl₂E : Cdl₂ = LAc.Cdl₂ Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hc5E : c5' = LAc.c5 Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hB2E : B2' = LAc.B2 Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hϱsE : ϱs = LAc.ϱs Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (hCjE : Cj = LAc.Cj Gg hG hGc hconn R₀ hR₀ P₀ hP₀)
    (G : WGrid) (hSh : hS G.S = h) (hSh' : hS G.S' = h) {αl₀ αl₁ : ℝ} {RW : ℕ}
    {IH I0 IT IH' I0' IT' : Type}
    (ωH : IH → RWalk G.hD RW)
    (KH : IH → Quad G.T N → (LBond G.T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ω0 : I0 → RWalk G.hD RW)
    (K0 : I0 → Quad G.T N → (LBond G.T → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωT : IT → RWalk G.hD RW)
    (KT : IT → Quad G.T N → (Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
      Form1 N (SequenceAverages.N0 G.T)) →L[ℂ] Form1 N (SequenceAverages.N0 G.T))
    (ωH' : IH' → RWalk G.hD' RW)
    (KH' : IH' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ω0' : I0' → RWalk G.hD' RW)
    (K0' : I0' → Quad G.T' N → (LBond G.T' → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    (ωT' : IT' → RWalk G.hD' RW)
    (KT' : IT' → Quad G.T' N → (Form2 N (SequenceAverages.N0 G.T') × Form0 N (SequenceAverages.N0 G.T') ×
      Form1 N (SequenceAverages.N0 G.T')) →L[ℂ] Form1 N (SequenceAverages.N0 G.T'))
    {c₄ κ κ' Bc a₅ : ℝ}
    (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S'.mM + G.n ≤ G.T'.mT + G.T'.k)
    (cset : Finset (Fin 4 × CoarseL (hS G.S) G.S.mT G.S.k G.n))
    (bset : Finset (Fin 4 × FineL (hS G.S) G.S.mT G.S.k G.n))
    (cset' : Finset (Fin 4 × CoarseL (hS G.S') G.S'.mT G.S'.k G.n))
    (bset' : Finset (Fin 4 × FineL (hS G.S') G.S'.mT G.S'.k G.n)) (g : ℝ)
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l)
     (hR8' : 8 ≤ G.S'.R)
     (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 < c₁₂)
    (hPF : ∀ Yc, PFConclusions hG G.S.mM G.n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (hPF' : ∀ Yc, PFConclusions hG G.S'.mM G.n Yc κ₁ β B δ θ ccube cE γ RX ωH' KH' ω0' K0' ωT' KT' c₁₂ C₁₉
      (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅)
    (Y : Finset (Tor (ellT G.T.L G.T.mT))) (A : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n))
    -- the old terms and the cubes of the step, in the two settings
    (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
    (hSL : G.S.L = R₀.L) (hSL' : G.S'.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hSame' : Q'.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hϱ' : Q'.P.ϱ ≤ Q'.layer.ϱb)
    (hMQ : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM)
    (hMQ' : 2 * (27 + G.S'.L) * G.S'.L ^ Q'.mc ≤ G.S'.L ^ G.S'.mM)
    (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
    (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hΩ2' : G.S'.Ω (G.n + 2) = ∅) (hLS : 15 ≤ G.S.L) 
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n)
    (Tc : Finset (OldTerm G.S)) (Tc' : Finset (OldTerm G.S')) (hTc : ∀ τ, τ ∈ Tc ↔ τ.Mem OD)
    (hTc' : ∀ τ, τ ∈ Tc' ↔ τ.Mem OD')
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S') (βo βo' : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    -- the gauges of the cubes are gauges of `prop:cube-gauge`
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁)
        (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁)
        (baseSite G.S' m k.1))
    -- the old terms are regular terms
    {α₀ α₁ E₀ κr : ℝ}
    (T : ∀ j : ℕ, OldFamily (S := G.S) Q j α₀ α₁ E₀ κr) 
    (T' : ∀ j : ℕ, OldFamily (S := G.S') Q' j α₀ α₁ E₀ κr)
    (hββ : β = Q.βd)    
    -- the smallness of the function `A` in the two settings
    (hmc : Q.mc ≤ G.S.mM) (hmc' : Q'.mc ≤ G.S'.mM)
    (hYL : Y ⊆ (lat_piSide_finite (S := G.T) hmn).toFinset)
    (hYO : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ G.S.Ω (G.n + 1))
    (hYO' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ G.S'.Ω (G.n + 1))
    (hMw : Q.layer.Mw = (G.S.L : ℝ) ^ G.mw)
    (hRW : Q.layer.RW = RW)
    (hϱs : ϱs ≤ (G.S.L : ℝ) ^ G.mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    -- the pair and its transport
    (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hZq : fineSet G.T Z ⊆ G.X) (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z')
    (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z)
    (hYZ' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Z')
    (q : PairOn (N := N) G.T Z)
    (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁)
    (hz1 : ((2 * RW + 20) * G.S.L * (G.S.L : ℝ) ^ G.mw + 2 * (G.S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (G.S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (G.S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * G.S.L * (G.S.L : ℝ) ^ G.mw +
      2 * (G.S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) + (G.S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hsmG : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cG)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT G.S.L G.S.mT = Mz * sz)
    (haz : SequenceAverages.a0 G.S ≤ sz)
    (hYc : IsCubeUnion G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y))
    (hYZt : tilde G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ Z)
    (hRWM : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hRWM' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hZΩ : Z ⊆ G.S.Ω (G.n + 1)) 
    (hZc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z)
    (hsa1 : 4 * (G.S.L : ℝ) ^ G.S.mM * Q.Br * αl₀ + 2 * αl₁ < G.S.L * cGam')
     (hsa2 : 7 * αl₀ < γ)
    -- the data of the transported representative (`spaceChoice_push_spec`)
    -- the setting data of the comparison at the transported critical data (`VpairQ_grid_crit3R`)
    (hFH : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β) (fun ω => ω.X) (fun ω => ω.X) ωH KH ωH' KH')
    (hF0 : FamTransport G.τ G.hk G.transportD (G.transportF1L G.X) (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β) (fun ω => ω.X) (fun ω => ω.X) ω0 K0 ω0' K0')
    (hFT : FamTransport G.τ G.hk (G.transportSrcL G.X) (G.transportF1L G.X) (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β) (fun ω => ω.X) (fun ω => ω.X)
      ωT KT ωT' KT')
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
    (hXcell : ∀ x ∈ G.X, ∀ c ∈ Lat (ellT G.T.L G.T.mT) (piSide (S := G.T) G.S.mM G.n),
      G.T.ef x ∈ cell (piSide (S := G.T) G.S.mM G.n) c → crd G.T 0 c ∈ G.X)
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
    (h𝔔' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β q 0 ⊆
      QSmall Gg (vgHoloConst Gg hGc hN (hS G.S') (Eq.mpr (congrArg (fun t => 28 ≤ 2 * t + 1) hSh') h28) rM hrM) 9 q)
    (hloc' : IsLocalDomains Gg (QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β))
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
      3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
    (hNt : OD'.Nt = OD.Nt)
    (hE : G.τ.σ = 1 → ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
      (OldTerm.triple j X z : OldTerm G.S).Mem OD →
      (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
      ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
        (p : PairOn (N := N) G.T X), p ∈ (T j).dom.set X →
      E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hYR : YRegion G Y) (hβo : ∀ j, βo' j = βo j) (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius G.T.L c₄ κ κ' Bc)
    -- the forms of the second entry of the representative `c` take their values in `𝔤^c`
    (hcK : ∀ μ ν x, c.K μ ν x ∈ Gg.lieC) (hcψ : ∀ x, c.ψ x ∈ Gg.lieC)
    -- the torus is large against the cells of `Y` and the walks
    (hN6 : 6 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T)
    (hN6' : 6 * G.S.L ^ (G.S.mM + G.n) < SequenceAverages.N0 G.T')
    (hsmw : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsmw' : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T')
    -- the pair setting of the second setting is that of the first (`PairSetting.transport`)
    (hQ' : Q' = Q.transport G.S' G.hL hmM (hmc.trans (hmM.symm.le.trans G.S'.mM_le)))
    -- the sizes of the minimal sequences of the cells of `Y` and of `τ(Y)` (`minimal_geometry`, `derived_grid_maps`)
    (hSz : GridSizesA G G.S.mM Q.mc (G.n + 1) Q.P.m₁) (hMeshQ : G.S.L * Q.P.R₂ * G.S.L ^ Q.P.m₁ ≤ G.S.L ^ Q.mc)
    (hϱ27 : Q.P.ϱ ≤ ((27 * G.S.L ^ Q.mc : ℕ) : ℝ)) (hTorQ : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T.mT)
    (hTorQ' : 10 * G.S.L ^ Q.mc < G.S.L ^ G.T'.mT)
    -- the cubes of the union `Y` are larger than the boxes of the radius `4` of the walks
    (hsz4 : 2 * sp G.S.L G.S.k 1 < sz)
    -- the smallness of the pair for the transports of the charts (`chart_Ad_bound`)
    (hsmT : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ ct)
    (hR2 : 2 * G.S.L ≤ G.T.R) (hR2' : 2 * G.S'.L ≤ G.T'.R)
    (hRMr : 2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ))
    (hRMr' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ))
    (hML : G.S.L ^ (3 : ℕ) ≤ G.S.L ^ G.mw) (hML' : G.S'.L ^ (3 : ℕ) ≤ G.S'.L ^ G.mw) (hR8 : 8 ≤ G.S.R)
    (hlev : ∀ l, 4 * hS G.S + 4 ≤ MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k l)
    (hcO : ∀ c ∈ cset, c ∈ cO G.S G.n)
    (h𝔔b : ∀ q, QXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX γ β q 0 ⊆ QSmall Gg cb 9 q)
    (h𝔔b' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β q 0 ⊆ QSmall Gg cb 9 q)
    (hRB : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * (3 * gFormNorm G.S G.n g A) ≤ a7 (hS G.S) rM ∧
      Real.exp (112 * κ₁) * rowF hG (hS G.S) rM Cb (3 * gFormNorm G.S G.n g A) ≤ c₁₂)
    -- the inputs of `critKf_analyticAt_F3` and `cube_inputs_grid` in the two settings
    (hβd : Q.βd ≤ Q.P.βb)
    (hβd' : Q'.βd ≤ Q'.P.βb)
    (hM6 : 6 ≤ G.S.L ^ G.S.mM)
    (hM6' : 6 ≤ G.S'.L ^ G.S'.mM)
    (hLS' : 15 ≤ G.S'.L)
    (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇)
    (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
    (h16' : 16 * (C₁₇ * ((G.S'.L : ℝ) ^ G.S'.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
    (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
    (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
    (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁)
    (hET : ∀ j, E j = (T j).E)
    (hET' : ∀ j, E' j = (T' j).E)
    (harg : ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
      (restrictPairTo G.S Z X q, restrictRealTo G.S Z X c.Ux) ∈ (T j).dom.arg X)
    (hββ' : β = Q'.βd)
    (η : ℝ)
    (hη : 0 < η)
    (hC₁₉ : 0 ≤ C₁₉)
    (hLT : 2 ≤ G.T.L)
    (hLT' : 2 ≤ G.T'.L)
    (h27T : 27 ≤ G.T.R)
    (h27T' : 27 ≤ G.T'.R)
    (hθ : 0 < θ)
    (hr : G.T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ))
    (hr' : G.T'.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T'.R * G.T'.L ^ G.T'.mM : ℕ) : ℝ))
    (hc1 : 0 ≤ G.T.toContSeq.c1 (1 / 2) (θ / 2))
    (hc1' : 0 ≤ G.T'.toContSeq.c1 (1 / 2) (θ / 2))
    (hL9 : 9 ≤ G.T.L)
    (hL9' : 9 ≤ G.T'.L)
    (hβ0 : 0 ≤ β)
    (hN0 : 4 * G.T.L ^ G.n < SequenceAverages.N0 G.T)
    (hN0' : 4 * G.T'.L ^ G.n < SequenceAverages.N0 G.T')
    (hN4 : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T)
    (hN4' : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
    (hjY : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y →
      G.n ≤ (G.T.toDomSeq).sc x ∧ 1 ≤ (G.T.toDomSeq).sc x)
    (hjY' : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T'), G.T'.ef x ∈ centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) →
      G.n ≤ (G.T'.toDomSeq).sc x ∧ 1 ≤ (G.T'.toDomSeq).sc x)
    (hRMS : 2 * G.S.L ≤ G.S.R * G.S.L ^ G.S.mM)
    (hRMS' : 2 * G.S'.L ≤ G.S'.R * G.S'.L ^ G.S'.mM)
    (hRMT : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (hRMT' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    (hbO : ∀ b ∈ bset, b ∈ bO G.S G.n)
    (hbO' : ∀ b ∈ bset', b ∈ bO G.S' G.n)
    {cdR CbR : ℝ} (hRLd : RowsLocalBound Gg hG h rM cdR CbR) (hCbR : 0 ≤ CbR) (hccR : ccube ≤ cdR)
    (hd1R : (1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * (3 * gFormNorm G.S G.n g A) ≤ a7 (hS G.S) rM)
    (hηB : 20 * C₁₉ * G.T.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S) ^ (3 : ℕ) *
        (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * CbR) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ η)
    (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
    (hPCq1 : Cq * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 rq)
    (hPCq2 : (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (Cq * Q.P.C_d * Q.P.aV1')) ≤
      (WGrid.cubeC Gg hG hGc hconn h (by omega)).1 * Q.P.C_d')
    (hcq0 : (G.S.L : ℝ) ^ 2 * (2 * Cdl * (αl₀ + αl₁)) ≤ cq)
    (hcq1 : (G.S.L : ℝ) * (Cdl * αl₁) ≤ cq)
    (hsmF : (G.S.L : ℝ) ^ G.S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ cF)
    (hsmF' : (G.S'.L : ℝ) ^ G.S'.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ cF) (hα₀F : α₀ ≤ aF) (hα₁F : α₁ ≤ aF)
    (hC1F : CctF * (2 * η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2F : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hC1F' : CctF * (2 * η + C₁₇ * (G.S'.L : ℝ) ^ G.S'.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2F' : 1 ≤ (G.S'.L : ℝ) ^ OD'.Nt * min α₀ α₁)
    (c' : SpaceChoice hG G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      (pairPush hZq hZq' q) αl₀ αl₁)
    (harg' : ∀ j X z, (OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X ⊆ Y.image G.cellMap →
      (restrictPairTo G.S' Z' X (pairPush hZq hZq' q), restrictRealTo G.S' Z' X c'.Ux) ∈ (T' j).dom.arg X)
    (hc'U : c'.Ux = (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1)
    (hc'K : c'.K = (fun μ ν => G.τ.transport (fineSet G.T Z) 0 (c.K (G.τ.σ.symm μ) (G.τ.σ.symm ν))))
    (hc'ψ : c'.ψ = G.τ.transport (fineSet G.T Z) 0 c.ψ) (hc'p : c'.p = (fun μ => G.τ.transport (fineSet G.T Z) 0 (c.p (G.τ.σ.symm μ))))
    -- the holomorphy of the functions of the constituents of the first kind (`consKfP_analyticAt_F12`): the radii, the
    -- size `ηh` of the fields of the lifts, and the bounds of the rows at the quadruples of the representatives
    (hα₀6 : α₀ ≤ a₆) (hα₁6 : α₁ ≤ a₆) (hα88 : α₁ / 2 ≤ 1 / 88) {ηh : ℝ} (hηh0 : 0 < ηh)
    (hηhα : ηh ≤ c₁₅ * min α₀ α₁ / 3) (hηh : 2 * η < ηh)
    (hZc' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Z')
    (h6a : 6 * αl₀ ≤ G.S.L * α₀) (h2a : 2 * αl₁ ≤ G.S.L * α₁)
    -- the fixed points of the lifts in the two settings (`pf_lift_half`)
    {β₂ θ₂ γ₂ C₇ : ℝ}
    (hH1 : ∀ (Yc : Set (Tor (ellT G.T.L G.T.mT))) (σ : Finset (Tor (ellT G.T.L G.T.mT))),
      (σ : Set (Tor (ellT G.T.L G.T.mT))) ⊆ paramCubes (S := G.T) G.S.mM G.n Yc →
      ∀ (U₁ : Config N (SequenceAverages.N0 G.T)) (t : σ → ℂ) (v₁ : (Form1 N (SequenceAverages.N0 G.T) × Form2 N (SequenceAverages.N0 G.T) × Form0 N (SequenceAverages.N0 G.T) ×
        Form1 N (SequenceAverages.N0 G.T))),
      LieCQuad Gg v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD RW (QXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX γ β)
        (YSigma (S := G.T) G.S.mM G.n Yc (σ : Set (Tor (ellT G.T.L G.T.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κ₁) →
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
      LieCQuad Gg v₁ → (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) →
      WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β)
        (YSigma (S := G.T') G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (Quad.move U₁ v₁) →
      (∀ c, ‖t c‖ < Real.exp κ₁) →
      ∃ D', RetainedTripleSetFixedPointsAtD (S := G.T') hG
        (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
        (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
        (fun _ => paramTripleOps hG (ZSigma G.hD' G.S'.mM G.n Yc (σ : Set (Tor (ellT G.T'.L G.T'.mT)))) G.S'.mM G.n
          Yc ωH' KH' ω0' K0' ωT' KT' (extendParam σ t) (Quad.move U₁ v₁)) β₂ Bc θ₂ γ₂ c₄ κ κ' a₅ C₇ D')
    -- the functions of corresponding cubes agree (`hKC_grid_gauge`)
    (hα₀K : α₀ ≤ aK) (hα₁K : α₁ ≤ aK)
    (hx : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min (c₀K / (3 * Cdl)) (min (1 / (48 * Cdl * (C₁₇ + 1)))
      (1 / (4 * CctK * Cdl * (C₁₇ + 1)))))
    (hηs : η ≤ 1 / (2 * CctK))
    -- for permuted directions: the averages of the critical configuration and of the pair are good
    (hgC : G.BgGood (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (hgAx : G.τ.σ = 1 ∨ AxGood (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1)
      G.hjk (hmc.trans G.S.mM_le)) Q.P.m₁ Q.m₁_le (retained_base_cells Q.m₁_le)) (pairConfig G.T q))
    (hgq : G.BgGood (⋃ c ∈ Y, cell (piSide (S := G.T) G.S.mM G.n) c) (pairConfig G.S q))
    (εg : ℝ) (hεg : 0 < εg) (hAg : 3 * gFormNorm G.S G.n g A ≤ εg)
    (hgO : G.GaugeGood Y cset bset rM g (pairConfig G.S q)
      {B : Form1 N (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n) | (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * ‖(g : ℂ) • B‖ ≤ a7
        (hS G.S) rM ∧ Real.exp (112 * κ₁) * rowF hG (hS G.S) rM Cb ‖(g : ℂ) • B‖ ≤ c₁₂ ∧ ‖(g : ℂ) • B‖ ≤ εg})
    -- for permuted directions: the functions of corresponding cubes agree
    (hKσ : 1 ≤ G.n → G.τ.σ = 1 ∨ G.CubeFnsAgree hG hmM hvd hdN hdN' h10 h10' hmn hMs hMs' Y OD OD' Q Q' E E' βo βo' cZ cZ'
      gg gg' (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
      (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
      (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
      (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
      (G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
      (G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) η)
    (hK1σ : G.τ.σ = 1 ∨ G.DirectFnsAgree hG hmM hvd hdN hdN' hmn hMs hMs' (hsm11_of G h10) (hsm11_of' G hmM h10') Y OD Tc E E'
      hZq hZq' q (supportedConfigValue G.S (fineSet G.S Z) c.Ux) Q.βd (2 * η)) :
    VpairQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG
        hmn' cset' bset' rM g (repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hZq hZq' q) c'.Ux c'.K c'.ψ c'.p)
        (Quad.move (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')),
          (0 : Form0 N (SequenceAverages.N0 G.T')),
          (RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)))))
        (consK12 OD' Tc') (consK3top G.S' G.n) (consCc G.S' G.n G.mw G.hmw' G.hC' hmn')
        (consKfP hG Q' OD' E' βo' cZ' (fun X => restrictPairTo G.S' Z' X (pairPush hZq hZq' q))
          (pairConfig G.S' (pairPush hZq hZq' q)) (fun _ _ => 0) (fun _ _ _ => 1))
        (critKf G.hn' Q' OD' E' βo' cZ' gg' (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) (G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) (G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)))
        (Y.image G.cellMap) (G.transportNL A) (transA G.S' G.n (G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y * chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS'
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart y)) (G.transportNL A)) =
      VpairQ G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG hmn
        cset bset rM g (repQuad G.S G.n G.mw G.hmw G.hC q c.Ux c.K c.ψ c.p)
        (Quad.move (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) ((0 : Form1 N (SequenceAverages.N0 G.T)), (0 : Form2 N (SequenceAverages.N0 G.T)),
          (0 : Form0 N (SequenceAverages.N0 G.T)),
          (RetainedUnit.critP G.T hG (G.T.ef ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y)) (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))))
        (consK12 OD Tc) (consK3top G.S G.n) (consCc G.S G.n G.mw G.hmw G.hC hmn)
        (consKfP hG Q OD E βo cZ (fun X => restrictPairTo G.S Z X q) (pairConfig G.S q) (fun _ _ => 0) (fun _ _ _ => 1))
        (critKf G.hn Q OD E βo cZ gg (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
          (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
        Y A (transA G.S G.n (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) A) := by
  have hRBS := LAc.choose2' (rowsBounds_gridR (GG := Gg) hGc hN h h28 rM hrM) hcbE hCbE
  -- `1 ≤ h` from `28 ≤ 2h + 1`
  have h1h : 1 ≤ h := Nat.pos_of_ne_zero fun h0 => absurd (h0 ▸ h28) (by decide)
  have hLA := LAc.choose2' (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀) hcdlE hCdlE
  have hCdl := hLA.2.1
  have hLP := hLA.2.2
  have hCL := (LAc.choose1' (chart_lieC Gg hG hGc hconn R₀ P₀ hP₀) hcGE).2
  -- the restrictions of the representative `c` to `Y` (`rep_layer_hyps_S`) and its chart
  have hYcube : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.S.L G.S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hRL := rep_layer_hyps_S G.S Q G.n G.hn hmc hRS hYZ hαl₀.le c.rep
  have hUG := hRL.1
  have hA'l := hRL.2.1
  have hPl := hRL.2.2.1
  have hA0 := hRL.2.2.2.1
  have hrep := hRL.2.2.2.2
  have hCL1 := hCL G.S G.n Q hSL hSame hϱ G.hn hRS hmc hMQ _ hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG _ _ _ hUG
    hA'l (funext fun b => (hrep b).symm) hPl hA0 c.chart
  have hcritG := hCL1.2.1
  have hLP1 := hLP G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ _ hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_left _ _)) _ _ _ hUG hA'l (funext fun b => (hrep b).symm) hPl hA0
  have hIV := hLP1.2.2.2.1
  -- the admissibility of the critical quadruples and the holonomy bounds (`domain_pair_admissible`)
  have hDPA := (LAc.choose6' (domain_pair_admissible Gg hG hGc hconn R₀ hR₀ P₀ hP₀) hcdl₂E hCdl₂E hc5E hB2E hϱsE
    hCjE).2.2.2.2.2
  have hDP1 := hDPA G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ h10 G.mw RW G.hmw hMw hRW hϱs G.hC G.hM G.hR G.hD
    ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 _ hYcube hYO αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_right _ _)) _ _ _ hUG (fun b => (hrep b).symm) hA'l hPl hA0 c.chart hz1 hz2 hz3 hJγ
  -- the cells of `Y`, their neighbourhoods `Y^{∼−k}`, and their images
  have hmnS : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hZoe := G.S.L_odd.pow (n := G.S.mM + G.n)
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) :=
    by exact_mod_cast Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)) hN6
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) :=
    by exact_mod_cast Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 2 ≤ 6)) hN6'
  have hT1 := centre_tildeNeg_map hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm 1
    (by linarith only [hZoe.choose_spec, hN6]) (by linarith only [hZoe.choose_spec, hN6'])
  have hT2 := centre_tildeNeg_map hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm 2
    (by linarith only [hZoe.choose_spec, hN6]) (by linarith only [hZoe.choose_spec, hN6'])
  have hmM1 : 1 ≤ G.S.mM := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, pow_zero] at hM6; omega
  have hΦY := quadCorr_crit (G := G) hG (ySites_X hYR.marg11) (cells_image hmM hmn hYR.lat hYR.deepP hsmP hsmP').symm
    (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
    (fun x hx w hw => hYR.deep2 x hx w (fun i => le_trans (hw i) (LAc.four_le_two_mul_pow hLS (hmM1.trans (Nat.le_add_right _ _))))) hgC
  -- the admissibility of the quadruple of `c` on the cells of `Y` (`lem:space-admissible`)
  have hSA := space_adm_grid hG c (hSL ▸ hR₀) hΩ2 (RX := RX) hRWM hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hββ hZΩ hZc hαl₀ hαl₁ hsa1 hsa2
    hsz hMz hpz haz hYc hYZt
  have ht0 : 0 ≤ Cdl * αl₁ := mul_nonneg hCdl.le hαl₁.le
  have hJ1 : ∀ μ x, current (PairConcrete.aC G.T) hG (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) μ x ∈ Gg.lieC := fun μ x => current_mem _ hG hcritG μ x
  have hJt := current_cfgT_mem (G := G) hG (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) (fun μ x _ => hcritG μ x)
  -- the two quadruples are in the complexified group, with their second and third entries in the Lie algebra
  have hComplex := AverageHolo.carrier_le_complexified Gg hGc hconn
  have hqG := c.pair_mem_complexified hComplex
  have hqG' := c'.pair_mem_complexified hComplex
  have hcK' : ∀ μ ν x, c'.K μ ν x ∈ Gg.lieC := fun μ ν x => by
    rw [hc'K]
    show G.τ.transport (fineSet G.T Z) 0 (c.K (G.τ.σ.symm μ) (G.τ.σ.symm ν)) x ∈ Gg.lieC
    unfold GridMap.transport
    split_ifs
    · exact hcK _ _ _
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG
  have hcψ' : ∀ x, c'.ψ x ∈ Gg.lieC := fun x => by
    rw [hc'ψ]
    show G.τ.transport (fineSet G.T Z) 0 c.ψ x ∈ Gg.lieC
    unfold GridMap.transport
    split_ifs
    · exact hcψ _
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG
  -- the rows of the lifts are small on a neighbourhood `O` of `0` containing `A` (`rowsBounds_gridR`, `rowSmall_nhds`)
  have hTB := (LAc.choose1' (chart_Ad_bound Gg hG hGc hconn R₀ P₀ hP₀) hctE).2
  have hgA := norm_nonneg ((g : ℂ) • A)
  have hAs := rowSmall_mono hG (hS G.S) hrM hRBS.2.1 hgA (le_mul_of_one_le_left hgA (by norm_num : (1 : ℝ) ≤ 3)) hRB
  have hATn : ‖(g : ℂ) • transA G.S G.n (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) A‖ ≤ 3 * gFormNorm G.S G.n g A :=
    norm_transA_le G.S G.n (fun x W => (hTB G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ _ hYcube αl₀ αl₁ hαl₀ hαl₁
      hsmT q hYZ c x W).1) g A
  have hATs := rowSmall_mono hG (hS G.S) hrM hRBS.2.1 (norm_nonneg _) hATn hRB
  have eU := (congrArg Quad.U (repQuad_eq_move G.S G.n G.mw G.hmw G.hC q c.Ux c.A'X c.rep.rep c.K c.ψ c.p)).symm
  have hΦr := quadCorrR_rep hZq hZq' (c.Ux, c.A'X) c.rep.rep hc'U hc'K hc'ψ hc'p c'.rep.rep
    (Eq.mpr (congrArg (G.BgGood _) eU) hgq)
  -- the holomorphy of the functions of the cubes of the step at the fields of the lifts, in each setting
  -- (`critKf_analyticAt_F3`; the cubes of the second setting by `cube_inputs_grid`), compared by `hKan_grid`
  have hCQS := (LAc.choose3' (cube_inputs_grid Gg hG hGc hconn h h1h R₀ P₀ hP₀) hcqE hCqE hrqE).2.2.2
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by linarith only [hN6]
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by linarith only [hN6']
  have hα₀' : (0 : ℝ) ≤ 2 * Cdl * (αl₀ + αl₁) := mul_nonneg (mul_nonneg zero_le_two hCdl.le) (add_pos hαl₀ hαl₁).le
  have hqd1 := fun (k : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k})
      (h0 : cube0 G.S G.n k.1 ⊆ tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)) =>
    And.intro (hIV (G.n + 1) (Nat.le_add_left 1 G.n) le_rfl (Nat.succ_le_of_lt G.hn) _ (isScaleCube_stepCube G.S G.n k.1) k.2
        (by rw [GridMaps.gridSide_eq_piSide]; exact h0) c.chart).1
      (hIV (G.n + 1) (Nat.le_add_left 1 G.n) le_rfl (Nat.succ_le_of_lt G.hn) _ (isScaleCube_stepCube G.S G.n k.1) k.2
        (by rw [GridMaps.gridSide_eq_piSide]; exact h0) c.chart).2.1
  have hCQ := hCQS G hSh hmM hvd hdN hdN' h10 h10' Q Q' (hmc.trans (hmM.symm.le.trans G.S'.mM_le)) hQ'
    (good_of_same hP₀ hSL hSame) hPCq1 hPCq2 hSz hMeshQ hϱ27 hTorQ hTorQ' hNj hNj' hSL hSame hϱ hMQ hmn hmnS hMs hMs'
    (by exact_mod_cast (show 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T by
      linarith only [sixtyP_lt h10]))
    (by exact_mod_cast (show 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' by
      linarith only [sixtyP_lt' hmM h10']))
    hYR hT2.1 hT2.2 hα₀' (mul_pos hCdl hαl₁) hcq0 hcq1 _ _ _ hqd1
  have hadmQY2 := admissible_tildeNeg_push hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm
    (by linarith only [hZoe.choose_spec, hN6]) (by linarith only [hZoe.choose_spec, hN6']) hsmw hsmw' hΦY
    (adm_crit_move hG 2 hDP1.2.1)
  -- the facts of the representatives read by `consKfP_analyticAt_F12`
  have hUGx : ∀ μ x, supportedConfigValue G.S (fineSet G.S Z) c.Ux μ x ∈ Gg.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact c.rep.real_mem _
    · exact Gg.carrier.one_mem
  have hUGx' : ∀ μ x, supportedConfigValue G.S' (fineSet G.S' Z') c'.Ux μ x ∈ Gg.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact c'.rep.real_mem _
    · exact Gg.carrier.one_mem
  have h6b : 6 * αl₀ ≤ G.S'.L * α₀ := by rw [hSL', ← hSL]; exact h6a
  have h2b : 2 * αl₁ ≤ G.S'.L * α₁ := by rw [hSL', ← hSL]; exact h2a
  have hML2 : G.S.L ^ 2 ≤ G.S.L ^ G.S.mM :=
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hLS) (by decide)).trans
      (hML.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.add_pos_left (by decide) _)
        (Nat.lt_of_lt_of_le (by decide) hLS))).trans hRWM))
  have hML2' : G.S'.L ^ 2 ≤ G.S'.L ^ G.S'.mM :=
    (Nat.pow_le_pow_right (Nat.lt_of_lt_of_le (by decide) hLS') (by decide)).trans
      (hML'.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.add_pos_left (by decide) _)
        (Nat.lt_of_lt_of_le (by decide) hLS'))).trans hRWM'))
  have hN2n : 2 * (G.S.L ^ G.n + 2) < SequenceAverages.N0 G.S := by
    have h4 : 4 * (G.S.L ^ G.n + 2) < SequenceAverages.N0 G.S := hN4
    linarith only [h4]
  have hN2n' : 2 * (G.S'.L ^ G.n + 2) < SequenceAverages.N0 G.S' := by
    have h4 : 4 * (G.S'.L ^ G.n + 2) < SequenceAverages.N0 G.S' := hN4'
    linarith only [h4]
  -- the transports `T_t` of the transported data are carried (`chartTransport_grid`), so `(τ_*A)^{T_t} = τ_*A^T`
  -- (`transA_map`)
  have hTrG := chartTransport_grid Q Q' hmM hmc hmc' hRS hRS' hQ' hmn hYR hYO hYO' hsmP hsmP' hvd hdN hdN' hSz hMeshQ
    hMQ hZq hZq' q c c' hgAx
  -- (c): the comparison at the transported critical data, with the rows of the lifts and the holomorphy of the
  -- functions of the cubes discharged (`VpairQ_grid_crit3R_KR`); the quadruples of the representatives are their
  -- moves (`repQuad_eq_move`)
  exact VpairQ_grid_crit3R_KR (G := G) (hG := hG) (hGc := hGc) (hN := hN) (hconn := hconn) (R₀ := R₀)
    (hR₀ := hR₀) (P₀ := P₀) (hP₀ := hP₀)
    (h28 := (Eq.mpr (congrArg (fun t => 28 ≤ 2 * t + 1) hSh') h28)) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0)
    (ωT := ωT) (KT := KT) (ωH' := ωH') (KH' := KH') (ω0' := ω0') (K0' := K0') (ωT' := ωT') (KT' := KT')
    (𝔔 := QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β) (hFH := hFH) (hF0 := hF0)
    (hFT := hFT) (hmM := hmM) (hvd := hvd) (hdN := hdN) (hdN' := hdN') (hmn := hmn) (hmn' := hmn') (hXcell := hXcell)
    (hsz := hRWM) (hTM := h10) (hsz' := hRWM') (hTM' := h10') (ha₅ := ha₅) (h4 := h4) (hκ := hκ) (hPF := hPF)
    (hPF' := hPF') (cset := cset) (bset := bset) (cset' := cset') (bset' := bset') (hbset := hbset) (hcset := hcset)
    (rM := rM) (g := g) (hrM := hrM) (h := h) (hh28 := h28) (hSh := hSh) (cb := cb) (Cb := Cb) (cF := cF) (aF := aF)
    (CctF := CctF) (hcbE := hcbE) (hCbE := hCbE) (hcFE := hcFE) (haFE := haFE) (hCctFE := hCctFE) (hc₁₂ := hc₁₂)
    (hlev' := hlev') (hR8' := hR8') (h𝔔' := h𝔔') (hloc' := hloc') (hcO' := hcO') (hRn := hRn) (hRn' := hRn')
    (U := supportedConfigValue G.S (fineSet G.S Z) c.Ux)
    (hv := repQuad_lieCQuad hG hComplex G.S G.n G.mw G.hmw G.hC hqG c.rep.real_mem c.rep.form_mem c.div hcK hcψ)
    (hs := fun μ ν x => c.skew ν μ x) (U' := supportedConfigValue G.S' (fineSet G.S' Z') c'.Ux)
    (hv' := repQuad_lieCQuad hG hComplex G.S' G.n G.mw G.hmw' G.hC' hqG' c'.rep.real_mem c'.rep.form_mem c'.div hcK' hcψ')
    (hs' := fun μ ν x => c'.skew ν μ x) (R := fineSet G.T Z) (hΦ := hΦr) (Y := Y) (hR := hYR)
    (hRY := fun x hx w hw => hYZt (mem_tilde_of_near G.S hsz hMz hpz hYc hx ((BlockFormDirichlet.LayerBump.dist_ofs_le G.S x (j := 1) (fun i => by rw [pow_one]; exact LAc.natAbs_le_two_mul (hw i) hLS)).trans_lt hsz4)))
    (hadmQ := hSA.2) (hadm𝔔 := hSA.1) (hMs := hMs) (hMs' := hMs') (h3s := h3s) (OD := OD) (OD' := OD') (hNt := hNt)
    (T := Tc) (T' := Tc') (hT := hTc) (hT' := hTc') (Q := Q) (Q' := Q') (E := E) (E' := E') (𝒟 := fun j X => (T j).dom.set X) (hE := hE) (β := βo)
    (β' := βo') (hβ := hβo) (cZ := cZ) (cZ' := cZ') (hc := fun _ _ => 0) (Θc := fun _ _ _ => 1) (hc' := fun _ _ => 0)
    (Θc' := fun _ _ _ => 1) (hZq := hZq) (hZq' := hZq') (q := q) (A := A) (hO2 := hO2) (hDP := hDP)
    (UY := (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (UY' := G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (hΦY := hΦY) (hadmQY := adm_crit_move hG 2 hDP1.2.1) (hadmQY' := hadmQY2) (hadm𝔔Y := adm_crit_move hG 2 hDP1.1)
    (α₀ := (2 * Cdl * (αl₀ + αl₁))) (α₁ := (Cdl * αl₁)) (gg := gg) (gg' := gg')
    (U₀ := (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (Fc := (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (U₀' := G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (Fc' := G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (AT := transA G.S G.n (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) A)
    (hJ := hJ1) (hJ' := hJt) (hUY := rfl)
    (hUY' := ((congrArg G.cfgT (show (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) = AverageHolo.moveC (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) (PairConcrete.aC G.T • (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) from rfl)).trans (cfgT_moveC _ _)))
    (hAdY := (hol_piSide hDP1.2.2))
    (hAdY' := (fun γ' hγ hlen Z => hol_bound_push hT1.2 _ _ (fun μ x hx _ => cfgT_map _ (hT1.2 hx) μ) (G.S.L ^ G.n) (hol_piSide hDP1.2.2) γ' (fun b hb => by rw [← hT1.1]; exact hγ b hb) (le_of_le_of_eq hlen (by rw [show G.T'.L = G.S.L from G.hL])) Z))
    (hC₁₉ := hC₁₉) (hLT := hLT) (hLT' := hLT') (h27T := h27T) (h27T' := h27T') (hθ := hθ) (hr := hr) (hr' := hr')
    (hc1 := hc1) (hc1' := hc1') (hL9 := hL9) (hL9' := hL9') (hβ0 := hβ0) (hN0 := hN0) (hN0' := hN0') (hN4 := hN4)
    (hN4' := hN4') (hjY := hjY) (hjY' := hjY') (hRMS := hRMS) (hRMS' := hRMS') (hRMT := hRMT) (hRMT' := hRMT')
    (hcO := hcO) (hbO := hbO) (hbO' := hbO') (hη := hη) (hRL := hRLd) (hCbR := hCbR) (hccR := hccR)
    (hxA := le_mul_of_one_le_left hgA (by norm_num : (1 : ℝ) ≤ 3)) (hxT := hATn) (hd1R := hd1R) (hηB := hηB) (hSL := hSL) (hSL' := hSL') (hSame := hSame)
    (hSame' := hSame') (hϱ := hϱ) (hϱ' := hϱ') (hMQ := hMQ) (hMQ' := hMQ') (hβd := hβd) (hβd' := hβd') (hM6 := hM6)
    (hM6' := hM6') (hRS := hRS) (hRS' := hRS') (hΩ2 := hΩ2) (hΩ2' := hΩ2') (hLS := hLS) (hLS' := hLS') (hββ := hββ)
    (hββ' := hββ') (hα₀g := hα₀') (hα₁g := ht0) (hsmF := hsmF) (hsmF' := hsmF') (C₁₇ := C₁₇) (hC₁₇ := hC₁₇)
    (h16 := h16) (h16' := h16') (hgg := hgg) (hgg' := hgg')
    (hqd := hqd1) (hqd' := (fun k h0 => hCQ k h0)) (αr₀ := α₀) (αr₁ := α₁) (hαr₀ := hα₀) (hαr₁ := hα₁) (hαr₀a := hα₀F)
    (hαr₁a := hα₁F) (TR := T) (hET := hET) (h𝒟 := fun _ _ => subset_rfl) (TR' := T') (hET' := hET') (hC1 := hC1F) (hC2 := hC2F) (hC1' := hC1F')
    (hC2' := hC2F') (hlev := hlev) (hR8 := hR8) (hR2 := hR2) (hR2' := hR2') (hRMr := hRMr) (hRMr' := hRMr')
    (hML := hML) (hML' := hML') (h𝔔b := h𝔔b) (h𝔔b' := h𝔔b') (hsmP := hsmP) (hsmP' := hsmP') (hsmw := hsmw)
    (hsmw' := hsmw') (hsm3 := hsm3) (hsm3' := hsm3') (hYRR := (fun x hx => hYZ hx)) (hT2 := hT2.1) (hT2X := hT2.2)
    (hAs := hAs) (hATs := hATs)
    -- the constituents of the first kind (`consKfP_analyticAt_F12`)
    (a₆ := a₆) (c₁₅ := c₁₅) (ha₆E := ha₆E) (hc₁₅E := hc₁₅E) (hβ1 := hβ1.le) (hN2n := hN2n)
    (hN2n' := hN2n') (hnk := Nat.succ_le_of_lt G.hn) (hnk' := Nat.succ_le_of_lt G.hn')
    (hML2 := hML2) (hML2' := hML2') (hβd0 := hββ ▸ hβp.le) (hβd0' := hββ' ▸ hβp.le) (hαr₀6 := hα₀6) (hαr₁6 := hα₁6)
    (hα88 := hα88) (hηh0 := hηh0) (hηhα := hηhα) (hηh := hηh) (Zq := Z) (Zq' := Z')
    (hZqa := hZc) (hYZa := hYZ) (Uxa := c.Ux) (A'a := c.A'X) (α₀' := αl₀) (α₁' := αl₁) (hα₀'0 := hαl₀.le)
    (hα₁'0 := hαl₁.le) (h6a := h6a) (h2a := h2a) (hrepa := c.rep) (harga := harg) (hUGa := hUGx) (hUZa := fun _ _ _ => rfl)
    (hAZa := fun _ _ _ => rfl) (hZqb := hZc') (hYZb := hYZ') (Uxb := c'.Ux) (A'b := c'.A'X) (h6b := h6b) (h2b := h2b)
    (hrepb := c'.rep) (hargb := harg') (hUGb := hUGx') (hUZb := fun _ _ _ => rfl) (hAZb := fun _ _ _ => rfl)
    -- the fixed points of the lifts
    (hH1 := hH1) (hH2 := hH2) (hKσ := hKσ) (hK1σ := hK1σ) (hεg := hεg)
    (hAg := (le_mul_of_one_le_left hgA (by norm_num : (1 : ℝ) ≤ 3)).trans hAg)
    (hgO := Eq.mpr (congrArg (fun U => G.GaugeGood Y cset bset rM g U _) eU) hgO)
    -- the functions of corresponding cubes (`hKC_grid_gauge`)
    (cdl := cdl) (Cdl := Cdl) (aK := aK) (CctK := CctK) (c₀K := c₀K) (hcdlE := hcdlE) (hCdlE := hCdlE) (haKE := haKE)
    (hCctKE := hCctKE) (hc₀KE := hc₀KE) (hmcS := hmc.trans (hmM.symm.le.trans G.S'.mM_le)) (hQ' := hQ') (hmc := hmc)
    (hαr₀K := hα₀K) (hαr₁K := hα₁K) (hαl₀ := hαl₀) (hαl₁ := hαl₁) (hsml := hsmall.trans (min_le_left _ _))
    (hα₀e := rfl) (hα₁e := rfl) (hx := hx) (hηs := hηs) (hUGc := hUG) (hA'c := hA'l)
    (hVc := funext fun b => (hrep b).symm) (hPlc := hPl) (hA0c := hA0) (d := c.chart) (hUd := rfl) (hU₀d := rfl)
    (hFd := rfl) (hUcX := fun _ hy μ => cfgT_map _ hy μ) (hU₀X := fun _ hy μ => cfgT_map _ hy μ)
    (hFX := fun _ hy _ => transportF1_apply_map hy hy)
    (hqa := repQuad_eq_move G.S' G.n G.mw G.hmw' G.hC' _ _ _ c'.rep.rep _ _ _)
    (hqb := repQuad_eq_move G.S G.n G.mw G.hmw G.hC _ _ _ c.rep.rep _ _ _) (hATb := transA_map _ _ hTrG A)


end WGrid
end GridMaps
end CoreLean
