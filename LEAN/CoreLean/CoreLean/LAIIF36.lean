module

public import CoreLean.LAPairDefEq3
public import CoreLean.LAIIF11
public import CoreLean.LAIIF34
public import CoreLean.LAIIF35

@[expose] public section

/-! # `eq:potentials-transported` for the potentials of the space

BALABAN_CORE.tex, `prop:localised-action`(ii), the equation `eq:potentials-transported`, and its proof "(ii): the grid
maps" (l. 11620): the potential of `τ(Y)` at the transported pair `τ_*q` and the transported function `τ_*A` in the
second setting is the potential of `Y` at `q` and `A` in the first, `𝐕'(τ(Y); τ_*q, τ_*A) = 𝐕(Y; q, A)`
(`VspaceDef_grid`). The proof reads the potentials at representatives (`VspaceDef_eq3`, in each setting, the steps (a)
and (d)): in the first setting at a representative `c` of `q` with its chart, in the second at the transported
representative `c'` (`spaceChoice_push_spec`). The step (b) replaces the critical data of the chart of `c'` by the
transported critical data of `c` (`VspaceDef_grid_b`), and the step (c) compares the two settings there
(`VspaceDef_grid_c`).
For a grid map with permuted directions the terms, the cubes, and the averages correspond at the real pairs only,
and the statement has the agreement of these objects and the goodness of the averages among its hypotheses (`hgC` to `hK1σ`,
`lem:permuted-grid-maps`); they are proved in `perm_step_inputs`.
* `VspaceDef_grid`. -/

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

/-- The statement of `VspaceDef_grid` for given constants. -/
def VspaceGrid (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM)
    (cA cq cb Cb cF aF CctF a₆ c₁₅ aK CctK c₀K : ℝ) : Prop :=
    ∀ cg Cg rg cq₁ Cq rq : ℝ,
    cg = LAc.ch3_1 (critical_transported Gg hG hGc hconn h (by omega)) →
    Cg = LAc.ch3_2 (critical_transported Gg hG hGc hconn h (by omega)) →
    rg = LAc.ch3_3 (critical_transported Gg hG hGc hconn h (by omega)) →
    cq₁ = (WGrid.cubeC Gg hG hGc hconn h (by omega)).1 →
    Cq = (WGrid.cubeC Gg hG hGc hconn h (by omega)).2.1 →
    rq = (WGrid.cubeC Gg hG hGc hconn h (by omega)).2.2 →
    ∀ ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd : ℝ,
    ct = LAc.ctA Gg hG hGc hconn R₀ P₀ hP₀ →
    cG = LAc.cG Gg hG hGc hconn R₀ P₀ hP₀ →
    cdl = LAc.cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl = LAc.Cdl Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    cdl₂ = LAc.cdl₂ Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cdl₂ = LAc.Cdl₂ Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c5' = LAc.c5 Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    B2' = LAc.B2 Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    ϱs = LAc.ϱs Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    Cj = LAc.Cj Gg hG hGc hconn R₀ hR₀ P₀ hP₀ →
    c₀ = LAc.c₀ Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    a = LAc.a Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cct = LAc.Cct Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cr = LAc.cr Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbr = LAc.Cbr Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    cd = LAc.cd Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    Cbd = LAc.Cbd Gg hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM →
    ∀ (G : WGrid) (hSh : hS G.S = h) (hSh' : hS G.S' = h) {αl₀ αl₁ : ℝ} {RW : ℕ}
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
    (hmM1 : 1 ≤ G.S.mM) (hmM1' : 1 ≤ G.S'.mM)
    (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n)
    (Tc : Finset (OldTerm G.S)) (Tc' : Finset (OldTerm G.S')) (hTc : ∀ τ, τ ∈ Tc ↔ τ.Mem OD)
    (hTc' : ∀ τ, τ ∈ Tc' ↔ τ.Mem OD')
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
    (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
      IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
    (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
      IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k))
    -- the old terms are regular terms
    {α₀ α₁ E₀ κr : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a)
    (T : ∀ j : ℕ, OldFamily (S := G.S) Q j α₀ α₁ E₀ κr) (hET : ∀ j, E j = (T j).E)
    (T' : ∀ j : ℕ, OldFamily (S := G.S') Q' j α₀ α₁ E₀ κr) (hET' : ∀ j, E' j = (T' j).E)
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
    (hN0 : 4 * G.T.L ^ G.n < SequenceAverages.N0 G.T) (hN0' : 4 * G.T'.L ^ G.n < SequenceAverages.N0 G.T')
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
    (hs1A' : 16 * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbr) * (3 * gFormNorm G.S' G.n g (G.transportNL A))) ≤
      a7 (hS G.S') rM)
    (hs2A' : 16 * (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbr) *
      (3 * gFormNorm G.S' G.n g (G.transportNL A))) ^ (2 : ℕ)) ≤ a7 (hS G.S') rM)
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
    (h6 : 6 * Cdl * αl₁ ≤ 1 / 8)
    -- the pair and its transport
    (Z : Set (Tor (ellT G.T.L G.T.mT))) (Z' : Set (Tor (ellT G.T'.L G.T'.mT)))
    (hZq : fineSet G.T Z ⊆ G.X) (hZq' : G.τ.map '' fineSet G.T Z = fineSet G.T' Z')
    (hYZ : centreYc G.S G.n G.mw G.hmw G.hC Y ⊆ Z)
    (hYZ' : centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap) ⊆ Z')
    (q : PairOn (N := N) G.T Z)
    (c : SpaceChoice hG G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) q αl₀ αl₁)
    (harg : ∀ j X z, (OldTerm.triple j X z).Mem OD → hatCells G.S G.n G.mw G.hmw G.hC hmn X ⊆ Y →
      (restrictPairTo G.S Z X q, restrictRealTo G.S Z X c.Ux) ∈ (T j).dom.arg X)
    (harg' : ∀ j X z, (OldTerm.triple j X z).Mem OD' → hatCells G.S' G.n G.mw G.hmw' G.hC' hmn' X ⊆ Y.image G.cellMap →
      (restrictPairTo G.S' Z' X (pairPush hZq hZq' q), restrictRealTo G.S' Z' X (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1) ∈ (T' j).dom.arg X)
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
    (hSEH : GridMaps.SEProper (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ωH KH)
    (hSE0 : GridMaps.SEProper (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ω0 K0)
    (hSET : GridMaps.SEProper (QGamXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ωT KT)
    (hSEH' : GridMaps.SEProper (QGamXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ωH' KH')
    (hSE0' : GridMaps.SEProper (QGamXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ω0' K0')
    (hSET' : GridMaps.SEProper (QGamXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX cGam RW G.n cGam' γ β)
      (VOk Gg) ωT' KT')
    (hM3 : 3 ≤ G.T.mM) (hM3' : 3 ≤ G.T'.mM)
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT G.S.L G.S.mT = Mz * sz)
    (haz : SequenceAverages.a0 G.S ≤ sz)
    (hYc : IsCubeUnion G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y))
    (hYZt : tilde G.S sz (centreYc G.S G.n G.mw G.hmw G.hC Y) ⊆ Z)
    {sz' : ℝ} {Mz' : ℕ} (hsz' : 0 < sz') (hMz' : 0 < Mz') (hpz' : ellT G.S'.L G.S'.mT = Mz' * sz')
    (haz' : SequenceAverages.a0 G.S' ≤ sz')
    (hYc' : IsCubeUnion G.S' sz' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
    (hYZt' : tilde G.S' sz' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) ⊆ Z')
    (hsmT : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ ct) (hsmT' : (G.S'.L : ℝ) ^ G.S'.mM * (αl₀ + αl₁) ≤ ct)
    (hRWM : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hRWM' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hZΩ : Z ⊆ G.S.Ω (G.n + 1)) (hZΩ' : Z' ⊆ G.S'.Ω (G.n + 1))
    (hZc : IsCubeUnion G.S (gridSide G.S (G.S.L ^ G.S.mM) (G.n + 1)) Z)
    (hZc' : IsCubeUnion G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1)) Z')
    (hsa1 : 4 * (G.S.L : ℝ) ^ G.S.mM * Q.Br * αl₀ + 2 * αl₁ < G.S.L * cGam')
    (hsa1' : 4 * (G.S'.L : ℝ) ^ G.S'.mM * Q'.Br * αl₀ + 2 * αl₁ < G.S'.L * cGam') (hsa2 : 7 * αl₀ < γ)
    -- the data of the transported representative (`spaceChoice_push_spec`)
    (hβQ : Q'.βd = Q.βd) (hBrQ : Q'.Br = Q.Br) {hZh : ℕ} {CZ : Set (Tor (ellT G.T.L G.T.mT))}
    {CZ' : Set (Tor (ellT G.T'.L G.T'.mT))}
    (hCZ : CZ ⊆ Lat (ellT G.T.L G.T.mT) (((2 * hZh + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T))
    (hCZ' : CZ' ⊆ Lat (ellT G.T'.L G.T'.mT) (((2 * hZh + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T'))
    (hZcub : Z = cubesOf G.T (((2 * hZh + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T) CZ)
    (hZcub' : Z' = cubesOf G.T' (((2 * hZh + 1 : ℕ) : ℝ) * SequenceAverages.a0 G.T') CZ')
    (hNj : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T)
    (hNj' : 4 * (G.T.L ^ (G.n + 1) + 2) < SequenceAverages.N0 G.T')
    (hbw' : boxWidth G.S' (G.n + 1) = boxWidth G.S (G.n + 1)) (hbwo : Odd (boxWidth G.S (G.n + 1)))
    (hbwN' : boxWidth G.S (G.n + 1) ∣ SequenceAverages.N0 G.T')
    (hblat : ∀ y ∈ G.X, (∀ μ, boxWidth G.S (G.n + 1) ∣ (G.τ.map y μ).val) → ∀ μ, boxWidth G.S (G.n + 1) ∣ (y μ).val)
    (hbside : ∀ B, boxSide G.S' (G.n + 1) B = boxSide G.S (G.n + 1) B)
    (hderP : DerivedBounds G.S' Q'.P Q'.mc Q'.mc_le Q'.m₁_le (G.n + 1) Z' αl₀
      (supportedConfigValue G.S' (fineSet G.S' Z') (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1)
      (pairConfig G.S' (pairPush hZq hZq' q)))
    (hneP : Nonempty (SupportChart hG (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS') Q'.P Q'.m₁_le (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      (RetainedVariational.restrictSupport (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS')) Q'.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS')) Q'.m₁_le)) ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
        (supportedConfigValue G.S' (fineSet G.S' Z') (pairPush hZq hZq' ((c.Ux, c.A'X) : PairOn (N := N) G.T Z)).1))
      (RetainedVariational.restrictSupport (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS')) Q'.m₁_le)) (SeqDom.ef (retainedBaseReblock (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS') Q'.P.m₁ Q'.m₁_le (retained_base_cells (S := (localisedSeq (univSeq G.S' G.n G.hn') Q'.P.m₁ Q'.mc (G.n + 1) (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) G.hn' hmc' hRS')) Q'.m₁_le)) ⁻¹' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)))
        (pairConfig G.S' (pairPush hZq hZq' q)))))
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
    -- the bounds of the rows at the critical quadruples of the charts
    (hηB : 20 * C₁₉ * G.T.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A) + 2 * Lr (hS G.S) ^ (3 : ℕ) *
        (Cul (hS G.S) rM * ((1 + 2 * Lr (hS G.S) ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S G.n g A)) ^ (2 : ℕ)))) ≤ η)
    (hηB' : 20 * C₁₉ * G.T'.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      ((lieCProjNorm hG) * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S' G.n g (G.transportNL A)) + 2 * Lr (hS G.S') ^ (3 : ℕ) *
        (Cul (hS G.S') rM * ((1 + 2 * Lr (hS G.S') ^ (3 : ℕ) * Cbd) * (3 * gFormNorm G.S' G.n g (G.transportNL A))) ^ (2 : ℕ)))) ≤ η)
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
    -- the constants of `P` against those of the cube inputs at the transported data (`cube_inputs_grid`), and the
    -- radii `2C_dl(α₀ + α₁)`, `C_dlα₁` of the representatives of the cubes against them
    (hPCq1 : Cq * Q.P.C_d * Q.P.aV1' ≤ Q.P.C_d' * min Q.P.aV1 rq)
    (hPCq2 : (G.T.L : ℝ) ^ 2 * (Q.P.B₃ * (Cq * Q.P.C_d * Q.P.aV1')) ≤ cq₁ * Q.P.C_d')
    (hcq0 : (G.S.L : ℝ) ^ 2 * (2 * Cdl * (αl₀ + αl₁)) ≤ cq) (hcq1 : (G.S.L : ℝ) * (Cdl * αl₁) ≤ cq)
    -- the cubes of the union `Y` are larger than the boxes of the radius `4` of the walks
    (hsz4 : 2 * sp G.S.L G.S.k 1 < sz)
    -- the rows of the lifts and the holomorphy of the functions of the constituents (`rowsBounds_gridR`,
    -- `critKf_analyticAt_F3`, `consKfP_analyticAt_F12`, `hKC_grid_gauge`; the step (c))
    (h𝔔b : ∀ q, QXT (hM := G.hM) (hR := G.hR) (N := N) Gg ccube cE RX γ β q 0 ⊆ QSmall Gg cb 9 q)
    (h𝔔b' : ∀ q, QXT (hM := G.hM') (hR := G.hR') (N := N) Gg ccube cE RX γ β q 0 ⊆ QSmall Gg cb 9 q)
    (hRB : (1 + 2 * Lr (hS G.S) ^ 3 * Cb) * (3 * gFormNorm G.S G.n g A) ≤ a7 (hS G.S) rM ∧
      Real.exp (112 * κ₁) * rowF hG (hS G.S) rM Cb (3 * gFormNorm G.S G.n g A) ≤ c₁₂)
    (hsmF : (G.S.L : ℝ) ^ G.S.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ cF)
    (hsmF' : (G.S'.L : ℝ) ^ G.S'.mM * ((2 * Cdl * (αl₀ + αl₁)) + (Cdl * αl₁)) ≤ cF)
    (hα₀F : α₀ ≤ aF) (hα₁F : α₁ ≤ aF)
    (hC1F : CctF * (2 * η + C₁₇ * (G.S.L : ℝ) ^ G.S.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2F : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hC1F' : CctF * (2 * η + C₁₇ * (G.S'.L : ℝ) ^ G.S'.mM * (2 * Cdl * (αl₀ + αl₁))) ≤ 1)
    (hC2F' : 1 ≤ (G.S'.L : ℝ) ^ OD'.Nt * min α₀ α₁)
    (hα₀6 : α₀ ≤ a₆) (hα₁6 : α₁ ≤ a₆)
    (hα88 : α₁ / 2 ≤ 1 / 88)
    {ηh : ℝ}
    (hηh0 : 0 < ηh)
    (hηhα : ηh ≤ c₁₅ * min α₀ α₁ / 3)
    (hηh : 2 * η < ηh)
    (h6a : 6 * αl₀ ≤ G.S.L * α₀) (h2a : 2 * αl₁ ≤ G.S.L * α₁)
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
      hZq hZq' q (supportedConfigValue G.S (fineSet G.S Z) c.Ux) Q.βd (2 * η)),
    VspaceDef G.S' G.n G.mw G.hmw' G.hC' G.hD' ωH' KH' ω0' K0' ωT' KT' (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn' cset' bset' rM g Q' G.hn' hmc' hRS' OD' E' βo' cZ' gg' (consK12 OD' Tc')
        (Y.image G.cellMap) (pairPush hZq hZq' q) αl₀ αl₁ (G.transportNL A) =
      VspaceDef G.S G.n G.mw G.hmw G.hC G.hD ωH KH ω0 K0 ωT KT (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅
        hG hmn cset bset rM g Q G.hn hmc hRS OD E βo cZ gg (consK12 OD Tc) Y q αl₀ αl₁ A

/-- **`eq:potentials-transported` for the potentials of the space** (see the module documentation). -/
theorem VspaceDef_grid (Gg : GaugeGroup N) (hG : Gg.LieInput) (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) :
    ∃ cA cq cb Cb cF aF CctF a₆ c₁₅ aK CctK c₀K : ℝ, 0 < cA ∧ 0 < cq ∧ 0 < cb ∧ 0 ≤ Cb ∧ 0 < cF ∧ 0 < aF ∧ 0 < CctF ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < aK ∧ 0 < CctK ∧ 0 < c₀K ∧
      VspaceGrid Gg hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM cA cq cb Cb cF aF CctF a₆ c₁₅ aK CctK c₀K := by
  have hPA := layerPair_v_pairV Gg hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  have hCG := critical_transported Gg hG hGc hconn h (by omega)
  have hCQ := cube_inputs_grid Gg hG hGc hconn h (by omega) R₀ P₀ hP₀
  have hRBc := rowsBounds_gridR (GG := Gg) hGc hN h h28 rM hrM
  have hF3 := critKf_analyticAt_F3 hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀
  have hF12 := consKfP_analyticAt_F12 hG hGc hconn R₀ P₀ hP₀
  have hKG := hKC_grid_gauge (Gg := Gg) (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀
  have hCGp := LAc.choose3' hCG rfl rfl rfl
  have hCQp := LAc.choose3' hCQ rfl rfl rfl
  refine ⟨LAc.ch2_1 hPA, LAc.ch3_1 hCQ,
    hRBc.choose, hRBc.choose_spec.choose, hF3.choose, hF3.choose_spec.choose, hF3.choose_spec.choose_spec.choose,
    hF12.choose, hF12.choose_spec.choose, hKG.choose, hKG.choose_spec.choose, hKG.choose_spec.choose_spec.choose,
    (LAc.choose2_1' hPA rfl).choose_spec.1, hCQp.1,
    hRBc.choose_spec.choose_spec.1, hRBc.choose_spec.choose_spec.2.1, hF3.choose_spec.choose_spec.choose_spec.1,
    hF3.choose_spec.choose_spec.choose_spec.2.1, hF3.choose_spec.choose_spec.choose_spec.2.2.1,
    hF12.choose_spec.choose_spec.1, hF12.choose_spec.choose_spec.2.1,
    hKG.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1,
    hKG.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1,
    hKG.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1, ?_⟩
  have hCGS := hCG.choose_spec.choose_spec.choose_spec.2.2.2
  have hPairA := hPA.choose_spec.choose_spec.2.2
  rintro cg Cg rg cq₁ Cq rq hcgE hCgE hrgE rfl hCqE hrqE
  replace hCqE := hCqE.trans hCQp.2.1.2.symm
  replace hrqE := hrqE.trans hCQp.2.2.1.2.symm
  intro ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E
    hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  intro G hSh hSh' αl₀ αl₁ RW IH I0 IT IH' I0' IT' ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT' c₄ κ κ' Bc a₅ hmn hmn'
    cset bset cset' bset' g hlev hlev' h3L h3L' hR8 hR8' hcO hcO' κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF hPF'
    Y A Q Q' hSL hSL' hSame hSame' hϱ hϱ' hMQ hMQ' hβd hβd' h10 h10' hM6 hM6' hRS hRS' hΩ2 hΩ2' hLS hLS' hmM1
    hmM1' OD OD' Tc Tc' hTc hTc' E E' βo βo' cZ cZ' hsmc hsmc' C₁₇ hC₁₇ h16 h16' gg gg' hgg hgg' α₀ α₁ E₀ κr hα₀ hα₁
    hα₀a hα₁a T hET T' hET' η hη hC1 hC2 hC1' hC2' hββ hββ' hC₁₉ hLT hLT' h27T h27T' hθ hr hr' hc1 hc1' hL9 hL9'
    hβ0 hN0 hN0' hN4 hN4' hjY hjY' hRMS hRMS' hRMT hRMT' hbO hbO' hR2 hR2' hRMr hRMr' hML hML' hcc hs1A hs2A
    hd1A hd2A hs1A' hs2A' hd1A' hd2A' hmc hmc' hYL hYL' hYO hYO' hMw hMw' hRW hRW' hϱs hϱs' cGam cGam' hcG0
    hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall hsmall' h6 Z Z' hZq hZq' hYZ hYZ' q c harg harg' hz1 hz1' hz2 hz2' hz3
    hz3' hJγ hAl hsmG hsmG' hSEH hSE0 hSET hSEH' hSE0' hSET' hM3 hM3' sz Mz hsz hMz hpz haz hYc hYZt sz' Mz' hsz'
    hMz' hpz' haz' hYc' hYZt' hsmT hsmT' hRWM hRWM' hZΩ hZΩ' hZc hZc' hsa1 hsa1' hsa2 hβQ hBrQ
    hZh CZ CZ' hCZ hCZ' hZcub hZcub' hNj hNj' hbw' hbwo hbwN' hblat hbside hderP hneP hFH hF0 hFT
    hmM hvd hdN hdN' hXcell hbset hcset h𝔔' hloc' hRn hRn' hMs hMs' h3s hNt hE hO2 hDP hYR hβo ha₅ h4 hcK hcψ hηB hηB' hsmA hsmA' h128 hN6 hN6' hsmw hsmw' hQ' hSz hMeshQ hϱ27 hTorQ hTorQ' hPC1 hPC2 hPCq1 hPCq2 hcq0 hcq1 hsz4
    h𝔔b h𝔔b' hRB hsmF hsmF' hα₀F hα₁F hC1F hC2F hC1F' hC2F' hα₀6 hα₁6 hα88 ηh hηh0 hηhα hηh h6a h2a β₂ θ₂ γ₂ C₇
    hH1 hH2 hα₀K hα₁K hx hηs hgC hgAx hgq εg hεg hAg hgO hKσ hK1σ
  have hK3 := VspaceDef_eq3 Gg hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a
    Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  obtain ⟨-, -, -, -, -, -, hCbd0, hRL, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 Gg hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ h h28 rM hrM) hc₀E haE hCctE hcrE hCbrE hcdE hCbdE
  -- (d): the potential of the first setting at the representative `c` and its chart
  have hd := @hK3 G.S G.n G.mw G.hmw G.hC hSh αl₀ αl₁ G.hM G.hR G.ΩD G.hD G.instWide RW IH I0 IT ωH KH ω0 K0 ωT KT
    (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmn cset bset g G.hn hlev h3L hR8 hcO κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hκ hc₁₂.le (fun C => hPF _) Y
    (chartCritical G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
    (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) A
    (transA G.S G.n (chartTransport G.S G.n G.mw G.hmw G.hC Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y)
      c.chart) A) rfl (consK12 OD Tc) Q hSL hSame hϱ hMQ hβd h10 hM6 hRS hΩ2 hLS hmM1 OD E βo cZ hsmc C₁₇ hC₁₇
    h16 (fun m k => (hgg m k).choose) gg (fun m k q U A' => ((hgg m k).choose_spec.1 q U A').1)
    (fun m k => (hgg m k).choose_spec.2.1) (fun m k => (hgg m k).choose_spec.2.2)
    (chartReal G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart)
    (chartField G.S G.n Q G.hn hmc hRS (centreYc G.S G.n G.mw G.hmw G.hC Y) c.chart) α₀ α₁ E₀ κr hα₀ hα₁ hα₀a hα₁a
    T hET η hη hC1 hC2 hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hN0 hN4 hjY hRMS hRMT hbO hηB hR2 hRMr hML hcc hs1A hs2A
    hd1A hd2A hmc hYL hYO hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall h6 Z hYZ q c
    hz1 hz2 hz3 hJγ rfl rfl rfl rfl hAl hsmG hSEH hSE0 hSET hM3
    (fun i hi hk => by obtain ⟨c, rfl⟩ := mem_consK3top hi; exact not_inr_mem_consK12 OD Tc _ hk)
    sz Mz hsz hMz hpz haz hYc hYZt hsmT hRWM hZΩ hZc hsa1 hsa2
  -- the transported representative, with a chart of the second setting
  have hsp := spaceChoice_push_spec hβQ hBrQ hCZ hCZ' hZcub hZcub' hZq hZq' hNj hNj'
    hbw' hbwo hbwN' hblat hbside hmc hmc' hRS hRS' hYO' q c hderP hneP
  obtain ⟨c', hc'U, hc'A, hc'K, hc'ψ, hc'p⟩ := hsp
  have hAl' := transportNL_mem_lieC (G := G) hG hAl
  -- (a): the potential of the second setting at the transported representative `c'` and its chart
  have ha := @hK3 G.S' G.n G.mw G.hmw' G.hC' hSh' αl₀ αl₁ G.hM' G.hR' G.ΩD' G.hD' G.instWide' RW IH' I0' IT' ωH' KH' ω0' K0' ωT' KT'
    (retainedLinearisingRadius G.T.L c₄ κ κ' Bc) a₅ hmn' cset' bset' g G.hn' hlev' h3L' hR8' hcO' κ₁ β B δ θ ccube cE
    γ RX c₁₂ C₁₉ hκ hc₁₂.le (fun C => hPF' _) (Y.image G.cellMap)
    (chartCritical G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap))
      c'.chart)
    (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS'
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (G.transportNL A)
    (transA G.S' G.n (chartTransport G.S' G.n G.mw G.hmw' G.hC' Q' G.hn' hmc' hRS'
      (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart) (G.transportNL A)) rfl (consK12 OD' Tc') Q'
    hSL' hSame' hϱ' hMQ' hβd' h10' hM6' hRS' hΩ2' hLS' hmM1' OD' E' βo' cZ' hsmc' C₁₇ hC₁₇
    h16' (fun m k => (hgg' m k).choose) gg' (fun m k q U A' => ((hgg' m k).choose_spec.1 q U A').1)
    (fun m k => (hgg' m k).choose_spec.2.1) (fun m k => (hgg' m k).choose_spec.2.2)
    (chartReal G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)
    (chartField G.S' G.n Q' G.hn' hmc' hRS' (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) c'.chart)
    α₀ α₁ E₀ κr hα₀ hα₁ hα₀a hα₁a T' hET' η hη hC1' hC2' hββ' hC₁₉ hLT' h27T' hθ hr' hc1' hL9' hβ0 hN0' hN4' hjY'
    hRMS' hRMT' hbO' hηB' hR2' hRMr' hML' hcc hs1A' hs2A' hd1A' hd2A' hmc' hYL' hYO' hMw' hRW' hϱs' cGam cGam'
    hcG0 hcG1 hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall' h6 Z' hYZ' (pairPush hZq hZq' q) c' hz1' hz2' hz3' hJγ rfl
    rfl rfl rfl hAl' hsmG' hSEH' hSE0' hSET' hM3'
    (fun i hi hk => by obtain ⟨c, rfl⟩ := mem_consK3top hi; exact not_inr_mem_consK12 OD' Tc' _ hk)
    sz' Mz' hsz' hMz' hpz' haz' hYc' hYZt' hsmT' hRWM' hZΩ' hZc' hsa1' hsa2
  -- (b) and (c): the fourth term at the transported critical data, and the comparison of the two settings there
  have hb := @VspaceDef_grid_b N _ Gg hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM _ _ _ _ rfl hcgE hCgE hrgE _ _ _ rfl hCqE hrqE ct cG cdl Cdl
      cdl₂ Cdl₂ c5' B2' ϱs Cj c₀ a Cct cr Cbr cd Cbd hctE hcGE hcdlE hCdlE hcdl₂E hCdl₂E hc5E hB2E hϱsE hCjE hc₀E
      haE hCctE hcrE hCbrE hcdE hCbdE G hSh hSh' αl₀ αl₁ RW IH I0 IT IH' I0' IT' ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0'
      ωT' KT' c₄ κ κ' Bc a₅ hmn hmn' cset bset cset' bset' g hlev hlev' h3L h3L' hR8 hR8' hcO hcO' κ₁ β B δ θ ccube
      cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF hPF' Y A Q Q' hSL hSL' hSame hSame' hϱ hϱ' hMQ hMQ' hβd hβd' h10 h10' hM6 hM6' hRS
      hRS' hΩ2 hΩ2' hLS hLS' hmM1' OD OD' Tc' E E' βo βo' cZ cZ' hsmc hsmc' C₁₇ hC₁₇ h16 h16' gg gg' hgg' α₀ α₁
      E₀ κr E₀ κr hα₀ hα₁ hα₀a hα₁a T hET T' hET' η hη hC1 hC2 hC1' hC2' hββ hββ' hC₁₉ hLT hLT' h27T h27T' hθ hr
      hr' hc1 hc1' hL9 hL9' hβ0 hN0' hN4 hN4' hjY hjY' hRMS hRMS' hRMT hRMT' hbO hbO' hR2 hR2' hRMr hRMr' hML hML'
      hcc hs1A hs2A hd1A hd2A hd1A' hd2A' hmc hmc' hYL hYL' hYO hYO' hMw hMw' hRW hRW' hϱs hϱs' cGam cGam' hcG0 hcG1
      hcG2 hcE hc48 hγ0 hβp hβ1 hαl₀ hαl₁ hsmall hsmall' Z Z' hZq hZq' hYZ hYZ' q c hz1 hz1' hz2 hz2' hz3 hz3' hJγ
      hAl hsmG hsmG' sz Mz hsz hMz hpz haz hYc hYZt hsmT hsmT' hRWM hZΩ hZc hsa1 hsa2 hmM hvd hdN hdN' hbset hcset
      hRn hRn' hDP hYR hηB hsmA hsmA' h128 hN6 hN6' hsmw hsmw' hQ' hSz hMeshQ hϱ27 hTorQ hTorQ' hPC1 hPC2 hNj hNj' hMs hMs' hPCq1 hPCq2 hcq0 hcq1
      hgC hgAx c' hc'U
  have hc := @VspaceDef_grid_c N _ Gg hG hGc hconn hN R₀ hR₀ P₀ hP₀ h h28 rM hrM _ _ rfl rfl _ _ _ rfl hCqE hrqE _ _ _
      rfl rfl rfl _ _ rfl rfl _ _ _ rfl rfl rfl ct cG cdl Cdl cdl₂ Cdl₂ c5' B2' ϱs Cj hctE hcGE hcdlE hCdlE hcdl₂E
      hCdl₂E hc5E hB2E hϱsE hCjE G hSh hSh' αl₀ αl₁ RW IH I0 IT IH' I0' IT' ωH KH ω0 K0 ωT KT ωH' KH' ω0' K0' ωT' KT'
      c₄ κ κ' Bc a₅ hmn hmn' cset bset cset' bset' g hlev' hR8' hcO' κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hκ hc₁₂ hPF hPF'
      Y A Q Q' hSL hSL' hSame hSame' hϱ hϱ' hMQ hMQ' h10 h10' hRS hRS' hΩ2 hΩ2' hLS OD OD' Tc Tc' hTc hTc' E E' βo
      βo' cZ cZ' gg gg' α₀ α₁ E₀ κr T T' hββ hmc hmc' hYL hYO hYO' hMw hRW hϱs cGam cGam' hcG0 hcG1 hcG2 hcE hc48 hγ0
      hβp hβ1 hαl₀ hαl₁ hsmall Z Z' hZq hZq' hYZ hYZ' q c hz1 hz2 hz3 hJγ hsmG sz Mz hsz hMz hpz haz hYc hYZt hRWM
      hRWM' hZΩ hZc hsa1 hsa2 hFH hF0 hFT hmM hvd hdN hdN' hXcell hbset hcset h𝔔' hloc' hRn hRn' hMs hMs' h3s hNt hE
      hO2 hDP hYR hβo ha₅ h4 hcK hcψ hN6 hN6' hsmw hsmw' hQ' hSz hMeshQ hϱ27 hTorQ hTorQ' hsz4 hsmT hR2 hR2' hRMr
      hRMr' hML hML' hR8 hlev hcO h𝔔b h𝔔b' hRB hβd hβd' hM6 hM6' hLS' C₁₇ hC₁₇ h16 h16' hgg hgg' hα₀ hα₁ hET hET' harg hββ'
      η hη hC₁₉ hLT hLT' h27T h27T' hθ hr hr' hc1 hc1' hL9 hL9' hβ0 hN0 hN0' hN4 hN4' hjY hjY' hRMS hRMS' hRMT hRMT'
      hbO hbO' _ _ hRL hCbd0 (hcc.trans (min_le_right _ _)) hd1A hηB hNj hNj' hPCq1 hPCq2 hcq0 hcq1 hsmF hsmF' hα₀F hα₁F hC1F hC2F hC1F' hC2F' c' (hc'U ▸ harg') hc'U hc'K hc'ψ hc'p
      hα₀6 hα₁6 hα88 ηh hηh0 hηhα hηh hZc' h6a h2a β₂ θ₂ γ₂ C₇ hH1 hH2 hα₀K hα₁K hx hηs hgC hgAx hgq εg hεg hAg hgO hKσ hK1σ
  exact ha.trans (hb.trans (hc.trans hd.symm))

end WGrid
end GridMaps
end CoreLean
