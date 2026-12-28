module

public import CoreLean.LAKCube20
public import CoreLean.LAConstsT
public import CoreLean.LAIIF28
public import CoreLean.LAIIF38
public import CoreLean.LAIIF19
public import CoreLean.LAIIF20
public import CoreLean.LAIIF33

@[expose] public section

/-! # The fourth term of the second setting at the transported critical data

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps (l. 11620), the step (b) of the proof of
`eq:potentials-transported`: in the second setting, at the transported representative `c'` of `τ_*q`, the potential
with the critical data of the chart of `c'` equals the potential with the transported critical data of the chart of
the representative `c` of `q` (`cfgT`, `transportF1`, and the transports `T_t = w_t⁻¹W'`, `w_t = unitT w_B`). This is
the comparison of the fourth terms within one setting (`VpairQ_fourth_concrete4`); its inputs at the transported data
are those of the first setting: the transports are carried on `X̂` (`chartTransport_grid`), so
`‖g(τ_*A)^{T_t}‖ ⩽ ‖gA^T‖ ⩽ 3‖gA‖` (`norm_transA_transport_le`, `chart_Ad_bound`), and the rows of the second setting
at the transported data are bounded by those of the first (`rows_bound_grid`).
* `VspaceDef_grid_b`. -/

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

theorem VspaceDef_grid_b (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM)
    (cA cg Cg rg : ℝ)
    (hcAE : cA = LAc.ch2_1 (layerPair_v_pairV Gg hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos))
    (hcgE : cg = LAc.ch3_1 (critical_transported Gg hG hGc hconn h (by omega)))
    (hCgE : Cg = LAc.ch3_2 (critical_transported Gg hG hGc hconn h (by omega)))
    (hrgE : rg = LAc.ch3_3 (critical_transported Gg hG hGc hconn h (by omega)))
    (cq Cq rq : ℝ) (hcqE : cq = LAc.ch3_1 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (hCqE : Cq = LAc.ch3_2 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (hrqE : rq = LAc.ch3_3 (cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀))
    (ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ)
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
    (hc₀E : c₀ = LAc.c₀ Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (haE : a = LAc.a Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (hCctE : Cct = LAc.Cct Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (hcrE : cr = LAc.cr Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (hCbrE : Cbr = LAc.Cbr Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (hcdE : cd = LAc.cd Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
    (hCbdE : Cbd = LAc.Cbd Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM)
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
    (hlev : ∀ l, 4 * hS G.S + 4 ≤ MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k l)
    (hlev' : ∀ l, 4 * hS G.S' + 4 ≤ MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k l)
    (h3L : 3 * G.S.L ≤ G.S.L ^ G.mw) (h3L' : 3 * G.S'.L ≤ G.S'.L ^ G.mw)
    (hR8 : 8 ≤ G.S.R) (hR8' : 8 ≤ G.S'.R)
    (hcO : ∀ c ∈ cset, c ∈ cO G.S G.n) (hcO' : ∀ c ∈ cset', c ∈ cO G.S' G.n)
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
    (hβd : Q.βd ≤ Q.P.βb) (hβd' : Q'.βd ≤ Q'.P.βb)
    (h10 : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (h10' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
    (hM6 : 6 ≤ G.S.L ^ G.S.mM) (hM6' : 6 ≤ G.S'.L ^ G.S'.mM) (hRS : 27 ≤ G.S.R) (hRS' : 27 ≤ G.S'.R)
    (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hΩ2' : G.S'.Ω (G.n + 2) = ∅) (hLS : 15 ≤ G.S.L) (hLS' : 15 ≤ G.S'.L)
     (hmM1' : 1 ≤ G.S'.mM)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n)
     (Tc' : Finset (OldTerm G.S')) 
    (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S') (βo βo' : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
    (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
    (hsmc : (G.S.L : ℝ) ^ G.S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀)
    (hsmc' : (G.S'.L : ℝ) ^ G.S'.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((G.S.L : ℝ) ^ G.S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
    (h16' : 16 * (C₁₇ * ((G.S'.L : ℝ) ^ G.S'.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)))) ≤ 1)
    -- the gauges of the cubes are gauges of `prop:cube-gauge`
    (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁)
        (baseSite G.S m k.1))
    (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 (2 * Cdl * (αl₀ + αl₁)) (Cdl * αl₁)
        (baseSite G.S' m k.1))
    (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
    -- the old terms are regular terms
    {α₀ α₁ E₀ κr E₀' κr' : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T : ∀ j : ℕ, OldFamily (S := G.S) Q j α₀ α₁ E₀ κr) (hET : ∀ j, E j = (T j).E)
    (T' : ∀ j : ℕ, OldFamily (S := G.S') Q' j α₀ α₁ E₀' κr') (hET' : ∀ j, E' j = (T' j).E)
    (η : ℝ) (hη : 0 < η) (hC1 : Cct * (η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2 : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hC1' : Cct * (η + C₁₇ * (G.S'.L : ℝ) ^ G.S'.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2' : 1 ≤ (G.S'.L : ℝ) ^ OD'.Nt * min α₀ α₁)
    (hββ : β = Q.βd) (hββ' : β = Q'.βd) (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ G.T.L) (hLT' : 2 ≤ G.T'.L)
    (h27T : 27 ≤ G.T.R) (h27T' : 27 ≤ G.T'.R) (hθ : 0 < θ)
    (hr : G.T.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T.R * G.T.L ^ G.T.mM : ℕ) : ℝ))
    (hr' : G.T'.toContSeq.r1 (1 / 2) (θ / 2) ≤ ((G.T'.R * G.T'.L ^ G.T'.mM : ℕ) : ℝ))
    (hc1 : 0 ≤ G.T.toContSeq.c1 (1 / 2) (θ / 2)) (hc1' : 0 ≤ G.T'.toContSeq.c1 (1 / 2) (θ / 2))
    (hL9 : 9 ≤ G.T.L) (hL9' : 9 ≤ G.T'.L) (hβ0 : 0 ≤ β)
     (hN0' : 4 * G.T'.L ^ G.n < SequenceAverages.N0 G.T')
    (hN4 : 4 * (G.T.L ^ G.n + 2) < SequenceAverages.N0 G.T) (hN4' : 4 * (G.T'.L ^ G.n + 2) < SequenceAverages.N0 G.T')
    (hjY : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y →
      G.n ≤ (G.T.toDomSeq).sc x ∧ 1 ≤ (G.T.toDomSeq).sc x)
    (hjY' : 1 ≤ G.n → ∀ x : Site (SequenceAverages.N0 G.T'), G.T'.ef x ∈ centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) →
      G.n ≤ (G.T'.toDomSeq).sc x ∧ 1 ≤ (G.T'.toDomSeq).sc x)
    (hRMS : 2 * G.S.L ≤ G.S.R * G.S.L ^ G.S.mM) (hRMS' : 2 * G.S'.L ≤ G.S'.R * G.S'.L ^ G.S'.mM)
    (hRMT : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRMT' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM)
    (hbO : ∀ b ∈ bset, b ∈ bO G.S G.n) (hbO' : ∀ b ∈ bset', b ∈ bO G.S' G.n)
    (hR2 : 2 * G.S.L ≤ G.T.R) (hR2' : 2 * G.S'.L ≤ G.T'.R)
    (hRMr : 2 * (G.S.L : ℝ) ≤ ((G.T.R * G.S.L ^ G.mw : ℕ) : ℝ))
    (hRMr' : 2 * (G.S'.L : ℝ) ≤ ((G.T'.R * G.S'.L ^ G.mw : ℕ) : ℝ))
    (hML : G.S.L ^ (3 : ℕ) ≤ G.S.L ^ G.mw) (hML' : G.S'.L ^ (3 : ℕ) ≤ G.S'.L ^ G.mw) (hcc : ccube ≤ min cr cd)
    -- the smallness of the function `A` in the two settings
    (hs1A : 16 * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm G.S G.n g A)) ≤ a7 (hS G.S) rM)
    (hs2A : 16 * (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbr) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)) ≤
      a7 (hS G.S) rM)
    (hd1A : (1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A) ≤ a7 (hS G.S) rM)
    (hd2A : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) *
      (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S) ^ (3 : ℕ) * (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) *
        Cbd) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ c₁₂)
    (hd1A' : (1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S' G.n g (G.transportNL A)) ≤ a7 (hS G.S') rM)
    (hd2A' : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) *
      (3 * gFormNorm G.S' G.n g (G.transportNL A)) + 2 * Lr (hS G.S') ^ (3 : ℕ) * (Cul (hS G.S') rM *
        ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S' G.n g (G.transportNL A))) ^ (2 : ℕ)))) ≤ c₁₂)
    (hmc : Q.mc ≤ G.S.mM) (hmc' : Q'.mc ≤ G.S'.mM)
    (hYL : Y ⊆ (lat_piSide_finite (S := G.T) hmn).toFinset)
    (hYL' : Y.image G.cellMap ⊆ (lat_piSide_finite (S := G.T') hmn').toFinset)
    (hYO : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ G.S.Ω (G.n + 1))
    (hYO' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ G.S'.Ω (G.n + 1))
    (hMw : Q.layer.Mw = (G.S.L : ℝ) ^ G.mw) (hMw' : Q'.layer.Mw = (G.S'.L : ℝ) ^ G.mw)
    (hRW : Q.layer.RW = RW) (hRW' : Q'.layer.RW = RW)
    (hϱs : ϱs ≤ (G.S.L : ℝ) ^ G.mw) (hϱs' : ϱs ≤ (G.S'.L : ℝ) ^ G.mw)
    (cGam cGam' : ℝ) (hcG0 : 0 < cGam') (hcG1 : cGam' ≤ cGam) (hcG2 : cGam ≤ cE) (hcE : cE ≤ ccube)
    (hc48 : ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβp : 0 < β) (hβ1 : β < 1)
    (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsmall : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    (hsmall' : (G.S'.L : ℝ) ^ G.S'.mM * (αl₀ + αl₁) ≤ min cdl cdl₂)
    -- the pair and its transport
    (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hZq : fineSet G.T Z ⊆ G.X) (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z')
    (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z)
    (hYZ' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Z')
    (q : PairOn (N := N) G.T Z)
    (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁)
    (hz1 : ((2 * RW + 20) * G.S.L * (G.S.L : ℝ) ^ G.mw + 2 * (G.S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz1' : ((2 * RW + 20) * G.S'.L * (G.S'.L : ℝ) ^ G.mw + 2 * (G.S'.L : ℝ) ^ Q'.P.m₁) * Cdl₂ * (αl₀ + αl₁) ≤ c5')
    (hz2 : 16 * (G.S.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz2' : 16 * (G.S'.L : ℝ) ^ (3 : ℕ) * Cdl₂ * (αl₀ + αl₁) < γ)
    (hz3 : 2 * (G.S.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * G.S.L * (G.S.L : ℝ) ^ G.mw +
      2 * (G.S.L : ℝ) ^ Q.P.m₁) * Cdl₂ * (αl₀ + αl₁) + (G.S.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hz3' : 2 * (G.S'.L : ℝ) ^ (2 : ℕ) * B2' * ((2 * RW + 20) * G.S'.L * (G.S'.L : ℝ) ^ G.mw +
      2 * (G.S'.L : ℝ) ^ Q'.P.m₁) * Cdl₂ * (αl₀ + αl₁) + (G.S'.L : ℝ) ^ (2 : ℕ) * Cdl₂ * αl₁ < cGam')
    (hJγ : Cj * (αl₀ + αl₁) < γ)
    (hAl : ∀ ν z, A ν z ∈ Gg.lieC)
    (hsmG : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cG) (hsmG' : (G.S'.L : ℝ) ^ G.S'.mM * (αl₀ + αl₁) ≤ cG)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT G.S.L G.S.mT = Mz * sz)
    (haz : SequenceAverages.a0 G.S ≤ sz)
    (hYc : IsCubeUnion G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y))
    (hYZt : tilde G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ Z)
    (hsmT : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ ct) (hsmT' : (G.S'.L : ℝ) ^ G.S'.mM * (αl₀ + αl₁) ≤ ct)
    (hRWM : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hZΩ : Z ⊆ G.S.Ω (G.n + 1)) 
    (hZc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z)
    (hsa1 : 4 * (G.S.L : ℝ) ^ G.S.mM * Q.Br * αl₀ + 2 * αl₁ < G.S.L * cGam')
     (hsa2 : 7 * αl₀ < γ)
    -- the data of the transported representative (`spaceChoice_push_spec`)
    -- the setting data of the comparison at the transported critical data (`VpairQ_grid_crit3R`)
    (hmM : G.S'.mM = G.S.mM)
    (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
    (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
    (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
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
    (hRn : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S) G.S.mT G.S.k G.n : ℤ))
    (hRn' : 2 * ((7 * hS G.S + 2 : ℕ) : ℤ) < (MultiscaleAverages.nn (hS G.S') G.S'.mT G.S'.k G.n : ℤ))
    (hDP : (((2 * hS G.T + 1) ^ G.n : ℕ) : ℤ) * ((28 * hS G.S + 7 : ℕ) : ℤ) ≤ 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ))
    (hYR : YRegion G Y)   
    -- the forms of the second entry of the representative `c` take their values in `𝔤^c`
    -- the bounds of the rows at the critical quadruples of the charts
    (hηB : 20 * C₁₉ * G.T.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S) ^ (3 : ℕ) *
        (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ η)
    -- the smallness of the pair for the transformations `w_B` of the charts (`layerPair_v_pairV`; `C_dlα₁ ⩽ 1/128` of
    -- the proof of `lem:layer-pair`(v))
    (hsmA : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cA) (hsmA' : (G.S'.L : ℝ) ^ G.S'.mM * (αl₀ + αl₁) ≤ cA)
    (h128 : 128 * (Cdl * αl₁) ≤ 1)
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
    -- the constants `C_d`, `C_d'`, `a_{V1}`, `a_{V1}'` of `P` against those of `critical_grid_space_chart`
    (hPC1 : Cg * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 rg)
    (hPC2 : (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (Cg * Q.P.C_d * Q.P.aV1')) ≤ cg * Q.P.C_d')
    -- the cubes of the union `Y` are larger than the boxes of the radius `4` of the walks
    -- the transported representative (`spaceChoice_push_spec`)
    (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
    (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
    (hPCq1 : Cq * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 rq)
    (hPCq2 : (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (Cq * Q.P.C_d * Q.P.aV1')) ≤
      (WGrid.cubeC Gg hG hGc hconn h (by omega)).1 * Q.P.C_d')
    (hcq0 : (G.S.L : ℝ) ^ 2 * (2 * Cdl * (αl₀ + αl₁)) ≤ cq) (hcq1 : (G.S.L : ℝ) * (Cdl * αl₁) ≤ cq)
    -- for permuted directions: the averages of the critical configuration and of the pair are good
    (hgC : G.BgGood (tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y))
      (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))
    (hgA : G.τ.σ = 1 ∨ AxGood (retainedBaseReblock (minimalSeq G.T Q.P.m₁ Q.mc (centreYc G.S G.n G.mw G.hmw G.hC Y) (G.n + 1)
      G.hjk (hmc.trans G.S.mM_le)) Q.P.m₁ Q.m₁_le (retained_base_cells Q.m₁_le)) (pairConfig G.T q))
    (c' : SpaceChoice hG G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      (pairPush hZq hZq' q) αl₀ αl₁)
    (hc'U : c'.Ux = (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1) :
    VpairQ G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hG
        hmn' cset' bset' rM g (repQuad G.S' G.n G.mw G.hmw' G.hC' (pairPush hZq hZq' q) c'.Ux c'.K c'.ψ c'.p)
        (Quad.move (chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) ((0 : Form1 N (SequenceAverages.N0 G.T')), (0 : Form2 N (SequenceAverages.N0 G.T')),
          (0 : Form0 N (SequenceAverages.N0 G.T')),
          (RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))) (chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart))))
        (consK12 OD' Tc') (consK3top G.S' G.n) (consCc G.S' G.n G.mw G.hmw' G.hC' hmn')
        (consKfP hG Q' OD' E' βo' cZ' (fun X => restrictPairTo G.S' Z' X (pairPush hZq hZq' q))
          (pairConfig G.S' (pairPush hZq hZq' q)) (fun _ _ => 0) (fun _ _ _ => 1))
        (critKf G.hn' Q' OD' E' βo' cZ' gg' (chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (chartReal G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (chartField G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart))
        (Y.image G.cellMap) (G.transportNL A) (transA G.S' G.n (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (G.transportNL A)) =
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
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart y)) (G.transportNL A)) := by
  -- `1 ≤ h` from `28 ≤ 2h + 1`
  have h1h : 1 ≤ h := Nat.pos_of_ne_zero fun h0 => absurd (h0 ▸ h28) (by decide)
  have hCQS := (LAc.choose3' (cube_inputs_grid Gg hG hGc hconn h h1h R₀ P₀ hP₀) hcqE hCqE hrqE).2.2.2
  have hCGS := (LAc.choose3' (critical_transported Gg hG hGc hconn h h1h) hcgE hCgE hrgE).2.2.2
  obtain ⟨Kp, -, -, hPairA⟩ := LAc.choose2_1' (layerPair_v_pairV Gg hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos) hcAE
  have hAl' := transportNL_mem_lieC (G := G) hG hAl
  have hLA := LAc.choose2' (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀) hcdlE hCdlE
  have hCdl := hLA.2.1
  have hLP := hLA.2.2
  have hCL := (LAc.choose1' (chart_lieC Gg hG hGc hconn R₀ P₀ hP₀) hcGE).2
  -- the restrictions of the representatives to `Y` (`rep_layer_hyps_S`) and their charts
  have hYcube : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) G.n) (centreYc G.S G.n G.mw G.hmw G.hC Y) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y : Set (Tor (ellT G.T.L G.T.mT))) : Set (Tor (ellT G.S.L G.S.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL hc), rfl⟩
  have hYcube' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) G.n)
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) := by
    rw [GridMaps.gridSide_eq_piSide]
    exact ⟨((Y.image G.cellMap : Set (Tor (ellT G.T'.L G.T'.mT))) : Set (Tor (ellT G.S'.L G.S'.mT))),
      fun c hc => (Set.Finite.mem_toFinset _).1 (hYL' hc), rfl⟩
  have hRL := rep_layer_hyps_S G.S Q G.n G.hn hmc hRS hYZ hαl₀.le c.rep
  have hRL' := rep_layer_hyps_S G.S' Q' G.n G.hn' hmc' hRS' hYZ' hαl₀.le c'.rep
  have hUG := hRL.1
  have hA'l := hRL.2.1
  have hPl := hRL.2.2.1
  have hA0 := hRL.2.2.2.1
  have hrep := hRL.2.2.2.2
  have hUG' := hRL'.1
  have hA'l' := hRL'.2.1
  have hPl' := hRL'.2.2.1
  have hA0' := hRL'.2.2.2.1
  have hrep' := hRL'.2.2.2.2
  have hCL1 := hCL G.S G.n Q hSL hSame hϱ G.hn hRS hmc hMQ _ hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG _ _ _ hUG
    hA'l (funext fun b => (hrep b).symm) hPl hA0 c.chart
  have hcritG := hCL1.2.1
  have htrG := hCL1.2.2
  have hCL2 := hCL G.S' G.n Q' hSL' hSame' hϱ' G.hn' hRS' hmc' hMQ' _ hYcube' _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmG'
    _ _ _ hUG' hA'l' (funext fun b => (hrep' b).symm) hPl' hA0' c'.chart
  have hcritG' := hCL2.2.1
  have htrG' := hCL2.2.2
  have hPA1 := hPairA G.S G.n Q hSL hSame hϱ G.hn hRS hmc hMQ _ hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmA _ _ _ hUG hA'l
    (funext fun b => (hrep b).symm) hPl hA0
  have hDA := hPA1.1
  have hlw := (hDA c.chart).1
  have hwc := (hDA c.chart).2.1
  have hDA' := (hPairA G.S' G.n Q' hSL' hSame' hϱ' G.hn' hRS' hmc' hMQ' _ hYcube' _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁ hsmA' _ _ _
    hUG' hA'l' (funext fun b => (hrep' b).symm) hPl' hA0').1
  have hlw' := (hDA' c'.chart).1
  have hwc' := (hDA' c'.chart).2.1
  have hLP1 := hLP G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ _ hYcube _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_left _ _)) _ _ _ hUG hA'l (funext fun b => (hrep b).symm) hPl hA0
  have hIV := hLP1.2.2.2.1
  have hwB := (hLP1.1.2 c.chart).2.2.2.1
  have hLP2 := hLP G.S' G.n Q' hSL' hSame' hϱ' G.hn' hΩ2' hRS' hmc' hMQ' _ hYcube' _ (RetainedSmallField.layerSupport_self _ _) αl₀ αl₁ hαl₀
    hαl₁ (hsmall'.trans (min_le_left _ _)) _ _ _ hUG' hA'l' (funext fun b => (hrep' b).symm) hPl' hA0'
  have hIV' := hLP2.2.2.2.1
  have hwB' := (hLP2.1.2 c'.chart).2.2.2.1
  -- the admissibility of the critical quadruples and the holonomy bounds (`domain_pair_admissible`)
  have hDPA := (LAc.choose6' (domain_pair_admissible Gg hG hGc hconn R₀ hR₀ P₀ hP₀) hcdl₂E hCdl₂E hc5E hB2E hϱsE
    hCjE).2.2.2.2.2
  have hDP1 := hDPA G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ h10 G.mw RW G.hmw hMw hRW hϱs G.hC G.hM G.hR G.hD
    ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 _ hYcube hYO αl₀ αl₁ hαl₀ hαl₁
    (hsmall.trans (min_le_right _ _)) _ _ _ hUG (fun b => (hrep b).symm) hA'l hPl hA0 c.chart hz1 hz2 hz3 hJγ
  have hDP2 := hDPA G.S' G.n Q' hSL' hSame' hϱ' G.hn' hΩ2' hRS' hmc' hMQ' h10' G.mw RW G.hmw' hMw' hRW' hϱs' G.hC' G.hM'
    G.hR' G.hD' ccube cE cGam cGam' γ β RX hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 _ hYcube' hYO' αl₀ αl₁ hαl₀ hαl₁
    (hsmall'.trans (min_le_right _ _)) _ _ _ hUG' (fun b => (hrep' b).symm) hA'l' hPl' hA0' c'.chart hz1' hz2' hz3' hJγ
  -- the cells of `Y`, their neighbourhoods `Y^{∼−k}`, and their images
  have hmnS : G.S.mM + G.n ≤ G.T'.mT + G.T'.k := by rw [← hmM]; exact hmn'
  have hZoe := G.S.L_odd.pow (n := G.S.mM + G.n)
  have hsmP : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast (by omega)
  have hsmP' : 2 * ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast (by omega)
  have hT1 := centre_tildeNeg_map hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm 1
    (by have := hZoe.choose_spec; omega) (by have := hZoe.choose_spec; omega)
  have hT2 := centre_tildeNeg_map hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm 2
    (by have := hZoe.choose_spec; omega) (by have := hZoe.choose_spec; omega)
  have hL2 : 2 ≤ G.S.L ^ (G.S.mM + G.n) := le_trans (by omega : 2 ≤ G.S.L) (Nat.le_self_pow (by omega) _)
  have hΦY := quadCorr_crit (G := G) hG (ySites_X hYR.marg11) (cells_image hmM hmn hYR.lat hYR.deepP hsmP hsmP').symm
    (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
    (fun x hx w hw => hYR.deep2 x hx w (fun i => le_trans (hw i) (by omega))) hgC
  -- the admissibility of the quadruple of `c` on the cells of `Y` (`lem:space-admissible`)
  have hSA := space_adm_grid hG c (hSL ▸ hR₀) hΩ2 (RX := RX) hRWM hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hββ hZΩ hZc hαl₀ hαl₁ hsa1 hsa2
    hsz hMz hpz haz hYc hYZt
  have ht0 : 0 ≤ Cdl * αl₁ := mul_nonneg hCdl.le hαl₁.le
  have hJ1 : ∀ μ x, current (PairConcrete.aC G.T) hG (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) μ x ∈ Gg.lieC := fun μ x => current_mem _ hG hcritG μ x
  have hJt := current_cfgT_mem (G := G) hG (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS
      (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) (fun μ x _ => hcritG μ x)
  have hwtc : ∀ y, G.unitT c.chart.wB y ∈ Gg.complexified :=
    unitT_cases (G := G) c.chart.wB (· ∈ Gg.complexified) Gg.complexified.one_mem hwc
  have hTrc : ∀ y, G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y * (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q'
      G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) y) y ∈ Gg.complexified :=
    fun y => Gg.complexified.mul_mem (Gg.complexified.inv_mem (hwtc y))
      (Gg.complexified.mul_mem (hwc' y) (htrG' y))
  -- the critical pairs of the two charts (`critical_transported`)
  have hCT := hCGS G hSh Q (good_of_same hP₀ hSL hSame) Q' hmM hmc hmc' hRS hRS' hQ' hmn hYR hYO hYO' hsmP hsmP' hvd hdN
    hdN' hSz hMeshQ hϱ27 hTorQ hTorQ' hMQ hPC1 hPC2 hZq hZq' q c c' hc'U hPA1.2.choose_spec.2.2.1
    (fun z => Gg.complexified.mul_mem (Gg.complexified.inv_mem (hwc' z)) (hwtc z))
  have hgv : ∀ y, RetainedSmallField.GoodConst Gg ((c'.chart.wB y)⁻¹ * G.unitT c.chart.wB y) := fun y =>
    goodConst_of_near hG h128
      (unitT_cases (G := G) c.chart.wB (fun w => ‖(w : Mat) - 1‖ ≤ Cdl * αl₁)
        (by rw [Units.val_one, sub_self, norm_zero]; exact ht0) hwB y) (hwB' y)
      (unitT_cases (G := G) c.chart.wB (fun w => (-Complex.I) • LogM (w : Mat) ∈ Gg.lieC)
        (by rw [Units.val_one, CoreLean.LogM_one, smul_zero]; exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) hlw y) (hlw' y)
  -- the transports `T_t` of the transported data are carried (`chartTransport_grid`), so `‖g(τ_*A)^{T_t}‖ ⩽ ‖gA^T‖`
  -- (`norm_transA_transport_le`) `⩽ 3‖gA‖` (`chart_Ad_bound`, `norm_transA_le`)
  have hTrG := chartTransport_grid Q Q' hmM hmc hmc' hRS hRS' hQ' hmn hYR hYO hYO' hsmP hsmP' hvd hdN hdN' hSz hMeshQ
    hMQ hZq hZq' q c c' hgA
  have hTB := (LAc.choose1' (chart_Ad_bound Gg hG hGc hconn R₀ P₀ hP₀) hctE).2
  have hNtA : ‖(g : ℂ) • transA G.S' G.n (G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y *
      chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
        c'.chart y)) (G.transportNL A)‖ ≤ 3 * gFormNorm G.S G.n g A :=
    (norm_transA_transport_le g _ _ (ups_of_map hTrG) A).trans
      (norm_transA_le G.S G.n (fun x W => (hTB G.S G.n Q hSL hSame hϱ G.hn hΩ2 hRS hmc hMQ _ hYcube αl₀ αl₁ hαl₀ hαl₁
        hsmT q hYZ c x W).1) g A)
  have hNtA' : ‖(g : ℂ) • transA G.S' G.n (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS'
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (G.transportNL A)‖ ≤
        3 * gFormNorm G.S' G.n g (G.transportNL A) :=
    norm_transA_le G.S' G.n (fun x W => (hTB G.S' G.n Q' hSL' hSame' hϱ' G.hn' hΩ2' hRS' hmc' hMQ' _ hYcube' αl₀ αl₁
      hαl₀ hαl₁ hsmT' (pairPush hZq hZq' q) hYZ' c' x W).1) g (G.transportNL A)
  have ehS : hS G.S' = hS G.S := hSh'.trans hSh.symm
  have hL0 : (0 : ℝ) ≤ Lr (hS G.S') := Nat.cast_nonneg _
  have hCul : 0 ≤ Cul (hS G.S') rM := div_nonneg (by norm_num) (sq_nonneg _)
  have hP : 0 ≤ lieCProjNorm hG := norm_nonneg _
  -- the constants of `VpairQ_fourth_concrete4`, chosen once
  have hC4 := LAc.choose7' (VpairQ_fourth_concrete4 Gg hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM) hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  have hb2 : 0 ≤ 2 * Lr (hS G.S') ^ (3 : ℕ) := mul_nonneg zero_le_two (pow_nonneg hL0 3)
  have hbr : 0 ≤ 1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbr := add_nonneg zero_le_one (mul_nonneg hb2 hC4.2.2.2.2.1)
  have hbd : 0 ≤ 1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd :=
    add_nonneg zero_le_one (mul_nonneg hb2 hC4.2.2.2.2.2.2.1)
  have he16 : 0 ≤ 16 * Real.exp (112 * κ₁) := mul_nonneg (by norm_num) (Real.exp_pos _).le
  -- the smallness conditions of the first setting, with the numbers `h_S' = h_S` of the second
  have hs1A₂ : 16 * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbr) * (3 * gFormNorm G.S G.n g A)) ≤ a7 (hS G.S') rM := by
    rw [ehS]; exact hs1A
  have hs2A₂ : 16 * (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbr) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)) ≤
      a7 (hS G.S') rM := by
    rw [ehS]; exact hs2A
  have hd1A₂ : (1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A) ≤ a7 (hS G.S') rM := by
    rw [ehS]; exact hd1A
  have hd2A₂ : 16 * Real.exp (112 * κ₁) * ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) *
      (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S') ^ (3 : ℕ) * (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) *
        Cbd) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ c₁₂ := by
    rw [ehS]; exact hd2A
  have hs1t := (small_mono_one hbr (by norm_num : (0 : ℝ) ≤ 16) hNtA).trans hs1A₂
  have hs2t := (small_mono_two hbr hCul (by norm_num : (0 : ℝ) ≤ 16) (norm_nonneg _) hNtA).trans hs2A₂
  have hd1t := (mul_le_mul_of_nonneg_left hNtA hbd).trans hd1A₂
  have hd2t := (small_mono_three hP hbd hb2 hCul he16 (norm_nonneg _) hNtA).trans hd2A₂
  have hd1t' := (mul_le_mul_of_nonneg_left hNtA' hbd).trans hd1A'
  -- `e·Y(x') ⩽ e·Y(3‖gA'‖) ⩽ 16·e·Y(3‖gA'‖) ⩽ c₁₂`, with `Y ⩾ 0`
  have hd2t' := (small_mono_three hP hbd hb2 hCul (Real.exp_pos (112 * κ₁)).le (norm_nonneg _) hNtA').trans
    ((le_mul_of_one_le_left (mul_nonneg (Real.exp_pos _).le (mul_nonneg hP (add_nonneg (mul_nonneg hbd
      (mul_nonneg zero_le_three (norm_nonneg _))) (mul_nonneg hb2 (mul_nonneg hCul (sq_nonneg _))))))
      (by norm_num : (1 : ℝ) ≤ 16)).trans ((mul_assoc _ _ _).symm.trans_le hd2A'))
  -- (b): in the second setting, the critical data of the chart of `c'` replaced by the transported critical data
  -- the transported function `(τ_*A)^{T_t} = τ_*A^T` (`transA_map`)
  have hAT :=
    transA_map (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) (G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y * (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) y)) hTrG A
  -- the rows of the second setting at the transported data are bounded on the local domains (`RowsLocalBound`); the
  -- constant `c₁` depends on `L = L'` only
  have hηB2 : 20 * C₁₉ * G.T'.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S') ^ (3 : ℕ) *
        (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ η := by
    rw [c1_T'_eq G (1 / 2) (θ / 2), ehS]; exact hηB
  have hηB3 := (small_mono_three hP hbd hb2 hCul (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hC₁₉) hc1')
    (Real.exp_pos (112 * κ₁)).le) (norm_nonneg _) hNtA).trans hηB2
  have hsm3 : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T := by linarith only [hN6]
  have hsm3' : 2 * (3 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T' := by linarith only [hN6']
  have hK4 := hC4.2.2.2.2.2.2.2.2
  have hRL := hC4.2.2.2.2.2.2.2.1
  have htr := transT_chart (G.unitT c.chart.wB) (fun y => c'.chart.wB y)
    (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)
  -- the cubes of the step in `τ(Y)^{∼−2}` at the transported data (`cube_inputs_grid`), and in `τ(Y)^{∼−2}` at `c'`
  have hCQ := hCQS G hSh hmM hvd hdN hdN' h10 h10' Q Q' (hmc.trans (hmM.symm.le.trans G.S'.mM_le)) hQ'
    (good_of_same hP₀ hSL hSame) hPCq1 hPCq2 hSz hMeshQ hϱ27 hTorQ hTorQ' hNj hNj' hSL hSame hϱ hMQ hmn hmnS hMs hMs'
    (by exact_mod_cast (by have := sixtyP_lt h10; omega : 2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T))
    (by exact_mod_cast (by have := sixtyP_lt' hmM h10'; omega :
      2 * (11 * G.S.L ^ (G.S.mM + G.n)) < SequenceAverages.N0 G.T'))
    hYR hT2.1 hT2.2 (mul_nonneg (mul_nonneg zero_le_two hCdl.le) (add_pos hαl₀ hαl₁).le) (mul_pos hCdl hαl₁) hcq0
    hcq1 _ _ _ fun k h0 => ⟨(hIV (G.n + 1) (by omega) le_rfl (Nat.succ_le_of_lt G.hn) _ (isScaleCube_stepCube G.S G.n k.1)
      k.2 (by rw [GridMaps.gridSide_eq_piSide]; exact h0) c.chart).1,
      (hIV (G.n + 1) (by omega) le_rfl (Nat.succ_le_of_lt G.hn) _ (isScaleCube_stepCube G.S G.n k.1)
      k.2 (by rw [GridMaps.gridSide_eq_piSide]; exact h0) c.chart).2.1⟩
  have hadmT : WalkFamilies.Admissible G.hD' RW (QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β)
      (G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
      ⟨G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart), 0, 0,
        RetainedUnit.critP G.T' hG (G.T'.ef ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
          (G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart))⟩ := by
    have hh := admissible_tildeNeg_push hmM hmn hmnS hvd hdN hdN' hYR hsmP hsmP' hZoe.choose_spec.symm
      (by have := hZoe.choose_spec; omega) (by have := hZoe.choose_spec; omega) hsmw hsmw' hΦY
      (adm_crit_move hG 2 hDP1.2.1)
    rw [critQuad_move] at hh
    exact hh
  exact hK4 (S := G.S') (n := G.n) (mw := G.mw) (hmw' := G.hmw') (hC := G.hC') (hSh := hSh') (hD := G.hD')
      (ωH := ωH') (KH := KH') (ω0 := ω0') (K0 := K0') (ωT := ωT') (KT := KT')
      (a₃ := retainedLinearisingRadius G.T.L c₄ κ κ' Bc) (a₅ := a₅) (hmn := hmn') (cset := cset') (bset := bset') (g := g)
      (hn := G.hn') (hlev := hlev') (h3L := h3L') (hR8 := hR8') (hcO := hcO') (hκ := hκ) (hc₁₂ := hc₁₂.le)
      (hPF := fun C => hPF' _) (Y := Y.image G.cellMap)
      (hYp := critRegion_self G.S' G.n G.mw G.hmw' G.hC' G.hD' RW G.hn'.le hmM1' hmn' _) (UY := G.cfgT (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) (UY' := (chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)) (Tr := (G.transT (G.unitT c.chart.wB) (fun y => c'.chart.wB y * (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) y))) (Tr' := (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart))
      (v := (fun y => (c'.chart.wB y)⁻¹ * (G.unitT c.chart.wB) y)) (hcrit := hCT.1) (hcur := hCT.2) (hJ := hJt) (hJ' := fun μ x => current_mem _ hG hcritG' μ x) (htr := htr) (hgv := hgv)
      (hadmY := hadmT)
      (hadmY' := adm_crit_mk hG 2 hDP2.2.1) (A := G.transportNL A)
      (q₁ := _) (K₁₂ := consK12 OD' Tc') (K₃ := RetainedSmallField.consK3top G.S' G.n) (hK₃ := RetainedSmallField.consK3top_sub G.S' G.n)
      (Kf₁ := _) (A₁ := G.transportNL A) (Q := Q')
      (hSL := hSL') (hSame := hSame') (hϱ := hϱ') (hMQ := hMQ') (hβd := hβd') (h10 := h10') (hM6 := hM6') (hRS := hRS')
      (hΩ2 := hΩ2') (hLS := hLS') (hmM := hmM1') (OD := OD') (E := E') (βo := βo') (cZ := cZ')
      (hα₀' := mul_nonneg (mul_nonneg zero_le_two hCdl.le) (add_pos hαl₀ hαl₁).le)
      (hα₁' := mul_nonneg hCdl.le hαl₁.le) (hsmc := hsmc') (C₁₇ := C₁₇) (hC₁₇ := hC₁₇) (h16 := h16')
      (cc := fun m k => (hgg' m k).choose) (gg := gg') (hgw := fun m k q U A' => ((hgg' m k).choose_spec.1 q U A').1)
      (hdec := fun m k => (hgg' m k).choose_spec.2.1) (hb := fun m k => (hgg' m k).choose_spec.2.2)
      (U₀ := G.cfgT (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) (U₀' := (chartReal G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)) (F := G.τ.transportF1 G.X (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)) (F' := (chartField G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)) (hUY := G.cfgT_moveC _ _)
      (hUY' := rfl) (hq := fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hCQ k h0).1)
      (hq' := fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hIV' (G.n + 1) (by omega) le_rfl (Nat.succ_le_of_lt G.hn') _
        (isScaleCube_stepCube G.S' G.n k.1) k.2 (by rw [GridMaps.gridSide_eq_piSide]; exact h0) c'.chart).1)
      (hder := fun m k hmk h0 => by have hm := level_of_mem_consK3top hmk; subst hm; exact (hCQ k h0).2) (hα₀ := hα₀) (hα₁ := hα₁) (hα₀a := hα₀a)
      (hα₁a := hα₁a) (T := T') (hET := hET') (η := η) (hη := hη) (hC1 := hC1') (hC2 := hC2') (hββ := hββ')
      (hC₁₉ := hC₁₉) (hLT := hLT') (h27T := h27T') (hθ := hθ) (hr := hr') (hc1 := hc1') (hL9 := hL9') (hβ0 := hβ0)
      (hN := hN0') (hN4 := hN4') (hjm := top_cube_scales G.S' G.n G.mw G.hmw' G.hC' hmn' G.hn' (Y.image G.cellMap) hjY') (hAdK := top_cube_transports G.S' G.n G.mw G.hmw' G.hC' G.hn' (Y.image G.cellMap) _ (fun γ' hγ hlen Z => hol_bound_push hT1.2 _ _ (fun μ x hx _ => cfgT_map _ (hT1.2 hx) μ) (G.S.L ^ G.n)
        (hol_piSide hDP1.2.2) γ'
        (fun b hb => by rw [← hT1.1]; exact hγ b hb) (le_of_le_of_eq hlen (by rw [show G.T'.L = G.S.L from G.hL])) Z)) (hRMS := hRMS') (hRMT := hRMT') (hbO := hbO')
      (hBb0 := rowsSize_nonneg hG (hS G.S') rM hC4.2.2.2.2.2.2.1 (norm_nonneg _)) (hηB := hηB3)
      (hBbR := fun _ _ _ _ _ hYs => hRL.crit G.S' G.n G.mw G.hmw' G.hC' hSh' G.hn' G.hD' hlev' hR2' hRMr' hML' hR8'
        (hcc.trans (min_le_right _ _)) hadmT hYs hcO' hd1t) (hR2 := hR2') (hRMr := hRMr') (hML := hML') (hcc := hcc) (hATl := transA_mem_lieC hG G.S' G.n hTrc hAl') (hs1 := hs1t)
      (hs2 := hs2t) (hd1 := hd1t) (hd1' := hd1t') (hd2 := hd2t) (hd2' := hd2t')

end WGrid
end GridMaps
end CoreLean
