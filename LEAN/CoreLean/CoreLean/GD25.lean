module

public import CoreLean.GD24
public import CoreLean.SBU2

@[expose] public section

/-! # `lem:g-walks` for one sequence

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9988), for one sequence: the families of the products (G4)–(G12) for
each direction `κ` (`gw_dir_family`), with constants which do not depend on `κ`, give the family of `G` through
`gw_G_of_dir`. The constant of one direction is `gwDirConst`, the remainder constant is `gwTheta`.
* `gwDirConst`, `gwTheta`, `psWd`, `psKd`, `gw_per_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

/-- **The constant of the family of one direction** (`gw_dir_family`). -/
def gwDirConst (S : SeqDom) (RW : ℕ) (δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) : ℝ :=
  (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BDk * BZP * BC * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BA * BC * BRho * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BGa * BZR * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 4 * (BA * BC * BW * BZR2 * BW) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 5 * (BA * BC * BW * BPG * BQ1 * BW)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (BB * BPG) * BZU)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      (((S.toContSeq).c1 (1 / 4) (δ / 4) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) * (Real.exp (-(δ * (1 / 8 * (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) * (((S.toContSeq).c1 (1 / 4) (δ) * (S.L : ℝ) ^ (8 : ℝ) * countN2 S.L RW) ^ 3 * (BE * BC * BW * BI)) * BGG)) +
      BT

/-- **The remainder constant** `θ = N(B_K + B_C + |a₀^{-1}|Σ_κB_κ)` of `πR_Gπ`. -/
def gwTheta (S : SeqDom) (N : ℕ) (BK BC : ℝ) (Bd : Fin 4 → ℝ) : ℝ :=
  Real.sqrt N * (Real.sqrt N * (BK + BC + (‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹‖ * Bd 0 +
    ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹‖ * Bd 1 + ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹‖ * Bd 2 +
    ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹‖ * Bd 3)))

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable (G : GaugeGroup N) (hG : G.LieInput) (RW : ℕ) (cw : ℝ)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD
local notation "cl" => LinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
local notation "QW" => Qw (hM := hM) (hR := hR) (N := N) G cw

/-- The walks of the families of the four directions (`gw_per_seq`). -/
abbrev psWd {IDk IE : Fin 4 → Type} {IC IW IGa IPG : Type} (ωDk : ∀ κ, IDk κ → RWalk hD RW) (ωZP : QD → RWalk hD RW)
    (ωC : IC → RWalk hD RW) (ωW : IW → RWalk hD RW) (ωGG : QD → RWalk hD RW) (ωA : Fin 4 → QD → RWalk hD RW)
    (ωRho : QD → RWalk hD RW) (ωGa : IGa → RWalk hD RW) (ωZR ωZR2 : QD → RWalk hD RW) (ωPG : IPG → RWalk hD RW)
    (ωQ1 : QD → RWalk hD RW) (ωB : Fin 4 → QD → RWalk hD RW) (ωZU : QD → RWalk hD RW)
    (ωE : ∀ κ, IE κ → RWalk hD RW) (ωI : QD → RWalk hD RW) (ωT : Fin 4 → QD → RWalk hD RW) (κ : Fin 4) :=
  dirW hD RW (ωDk κ) ωZP ωC ωW ωGG (ωA κ) ωRho ωGa ωZR ωZR2 ωPG ωQ1 (ωB κ) ωZU (ωE κ) ωI (ωT κ)

/-- The terms of the families of the four directions (`gw_per_seq`). -/
abbrev psKd {IDk IE : Fin 4 → Type} {IC IW IGa IPG : Type} {ωDk : ∀ κ, IDk κ → RWalk hD RW} {ωZP : QD → RWalk hD RW}
    {ωC : IC → RWalk hD RW} {ωW : IW → RWalk hD RW} {ωGG : QD → RWalk hD RW} {ωA : Fin 4 → QD → RWalk hD RW}
    {ωRho : QD → RWalk hD RW} {ωGa : IGa → RWalk hD RW} {ωZR ωZR2 : QD → RWalk hD RW} {ωPG : IPG → RWalk hD RW}
    {ωQ1 : QD → RWalk hD RW} {ωB : Fin 4 → QD → RWalk hD RW} {ωZU : QD → RWalk hD RW}
    {ωE : ∀ κ, IE κ → RWalk hD RW} {ωI : QD → RWalk hD RW} {ωT : Fin 4 → QD → RWalk hD RW}
    (Yh : Cube S hM hR → Set (Bp S)) (KDk : ∀ κ, IDk κ → Quad S N → CL) (KC : IC → Quad S N → CL)
    (KW : IW → Quad S N → CL) (KGa : IGa → Quad S N → CL) (KPG : IPG → Quad S N → CL)
    (KE : ∀ κ, IE κ → Quad S N → CL) (κ : Fin 4) :=
  dirK hme heM hD G hG RW κ (ωDk := ωDk κ) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA κ)
    (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB κ) (ωZU := ωZU)
    (ωE := ωE κ) (ωI := ωI) (ωT := ωT κ) Yh (KDk κ) KC KW KGa KPG (KE κ)

/-- **`lem:g-walks` for one sequence**, from the families of the factors at a common rate `δ`. -/
theorem gw_per_seq (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * 8 * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr5 : (S.toContSeq).r1 (1 / 4) (δ / 4 / 2 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr6 : (S.toContSeq).r1 (1 / 2) (δ / 4 / 2 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {P : Quad S N → Prop} (hP : ∀ Φ, P Φ → Admissible hD RW (QW) Set.univ Φ)
    (hM3 : 3 ≤ S.mM) (hL4 : 4 ≤ S.L)
    (hPg : ∀ Φ, P Φ → GwGood hme heM hD hG Φ.U)
    (hM2 : 2 ≤ S.mM) (hRMS : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (hRMT : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hK : ∀ Φ, P Φ → ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q)) (vectorCubeOp hM hR hme heM hD hG Φ.U q)))
    {BDk BA BB BE BT : Fin 4 → ℝ}
    {IDk : Fin 4 → Type} {ωDk : ∀ κ, IDk κ → RWalk hD RW} {KDk : ∀ κ, IDk κ → Quad S N → CL}
    (hDkF : ∀ κ : Fin 4, ∃ b : IDk κ → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (BDk κ) 1 δ (ωDk κ) b (KDk κ) ∧
      ∀ Φ, P Φ → IsWalkExpansion (KDk κ) Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωA : Fin 4 → QD → RWalk hD RW}
    (hAF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (BA κ) (1) δ (ωA κ) b
        (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {ωB : Fin 4 → QD → RWalk hD RW}
    (hBF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (BB κ) (-3) δ (ωB κ) b
        (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ))
    {IE : Fin 4 → Type} {ωE : ∀ κ, IE κ → RWalk hD RW} {KE : ∀ κ, IE κ → Quad S N → CL}
    (hEF : ∀ κ : Fin 4, ∃ b : IE κ → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (BE κ) 1 δ (ωE κ) b (KE κ) ∧
      ∀ Φ, P Φ → IsWalkExpansion (KE κ) Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop ΩD Φ.U) * Qsd S Φ.U)))
    {ωT : Fin 4 → QD → RWalk hD RW}
    (hTF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) (BT κ) 0 δ (ωT κ) b
        (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ))
    {ωZP : QD → RWalk hD RW} {bZP : QD → ℝ} {BZP : ℝ}
    (hZP : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZP (0) δ ωZP bZP
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop ΩD Φ.U))))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
    {ωRho : QD → RWalk hD RW} {bRho : QD → ℝ} {BRho : ℝ}
    (hRho : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BRho (0) δ ωRho bRho
      (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)))
    {IGa : Type} {ωGa : IGa → RWalk hD RW} {bGa : IGa → ℝ} {KGa : IGa → Quad S N → CL} {BGa : ℝ}
    (hGa : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BGa (2) δ ωGa bGa KGa)
    (hxGa : ∀ Φ, P Φ → IsWalkExpansion KGa Φ (cl (Gaop ΩD Φ.U)))
    {ωZR : QD → RWalk hD RW} {bZR : QD → ℝ} {BZR : ℝ}
    (hZR : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR (-4) δ ωZR bZR
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ))
    {ωZR2 : QD → RWalk hD RW} {bZR2 : QD → ℝ} {BZR2 : ℝ}
    (hZR2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR2 (-2) δ ωZR2 bZR2
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ))
    {IPG : Type} {ωPG : IPG → RWalk hD RW} {bPG : IPG → ℝ} {KPG : IPG → Quad S N → CL} {BPG : ℝ}
    (hPG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BPG (2) δ ωPG bPG KPG)
    (hxPG : ∀ Φ, P Φ → IsWalkExpansion KPG Φ (cl (piF0 hG Set.univ * Gaop ΩD Φ.U)))
    {ωQ1 : QD → RWalk hD RW} {bQ1 : QD → ℝ} {BQ1 : ℝ}
    (hQ1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BQ1 (-4) δ ωQ1 bQ1
      (fun q Φ => oneCubeT (hD := hD) (fun q _ U => gwQ1E hme heM hD hG U q) q.1 Φ))
    {ωZU : QD → RWalk hD RW} {bZU : QD → ℝ} {BZU : ℝ}
    (hZU : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BZU (1) δ ωZU bZU
      (fun q Φ => oneCubeG hD (fun q hq U => gwZU hme heM hD hG hq U) q.1 Φ))
    (Yh : Cube S hM hR → Set (Bp S)) (hYh : ∀ q : QD, Yh q.1 = YhG q.1)
    {ωI : QD → RWalk hD RW} {bI : QD → ℝ} {BI : ℝ}
    (hI : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BI (0) δ ωI bI
      (fun q Φ => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Yh q, (blockOf y : Set Fine))) :
        (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1 Φ))
    {ωK : QD → RWalk hD RW} {bK : QD → ℝ} {BK : ℝ}
    (hKf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BK 0 δ
      ωK bK (fun q Φ => oneCubeG hD (fun q _ U => gwKc hme heM hD hG U q) q.1 Φ))
    {ωCf : QD → RWalk hD RW} {bCf : QD → ℝ} {BCf : ℝ}
    (hCf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BCf 0 δ
      ωCf bCf (fun q Φ => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1 Φ))
    (β : ℝ) {B0 : ℝ} {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Forms →L[ℂ] Forms}
    (h0 : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (QW) B0 1 δ ω0 b0 K0)
    (hx0 : ∀ Φ, P Φ → IsWalkExpansion K0 Φ (cl (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U))))
    (hsmall : (S.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 S.L RW *
      gwTheta S N BK BCf (fun κ => gwDirConst S RW δ (BDk κ) BZP BC BW BGG (BA κ) BRho BGa BZR BZR2 BPG BQ1 (BB κ) BZU (BE κ) BI (BT κ)) ≤
        1 / 2)
    (h0r : ∀ ι, (ω0 ι).first.2 = 0) (h0L : LieValued G K0)
    (h0V : ∀ ι Φ f μ x, x ∉ enl (ω0 ι).first.1 0 → K0 ι Φ f μ x = 0) :
    ∃ b : I0 ⊕ ProdIdx ω0 (gwChainW (rgW (hD' := hD) (RW := RW) (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf)) → ℝ,
      (∀ ι, (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf ι).first.2 = 0) ∧
      LieValued G (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) ∧
      (∀ i Φ f μ x, x ∉ enl (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf i).first.1 0 →
        (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) i Φ f μ x = 0) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (QW)
        (B0 + (S.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * (S.L : ℝ) ^ (0 : ℤ).natAbs * countN2 S.L RW * B0 *
          (2 * gwTheta S N BK BCf
            (fun κ => gwDirConst S RW δ (BDk κ) BZP BC BW BGG (BA κ) BRho BGa BZR BZR2 BPG BQ1 (BB κ) BZU (BE κ) BI (BT κ))))
        1 (δ / 4 / 2 / 2 / 2) (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf) b (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) ∧
      ∀ Φ, P Φ → IsWalkExpansion (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) Φ (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  have hδ8 : 0 < δ / 4 / 2 := by positivity
  have hdir : ∀ κ : Fin 4, HasFamE G sourceKind1 sourceKind (QW)
      ((fun κ : Fin 4 => gwDirConst S RW δ (BDk κ) BZP BC BW BGG (BA κ) BRho BGa BZR BZR2 BPG BQ1 (BB κ) BZU (BE κ) BI (BT κ)) κ) 0
      (δ / 4 / 2) P ((psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) κ) ((psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE) κ) (fun Φ => ∑ q : QD,
        (cl (DdL true Φ.U κ * gwTerms hG hM hR hme heM hD Φ.U q.2)).comp (cl (gwG hG hM hR hme heM hD Φ.U q.1))) := by
    intro κ
    obtain ⟨bDk, hDk, hxDk⟩ := hDkF κ
    obtain ⟨bA, hA⟩ := hAF κ
    obtain ⟨bB, hB⟩ := hBF κ
    obtain ⟨bE, hE, hxE⟩ := hEF κ
    obtain ⟨bT, hT⟩ := hTF κ
    have hPg' : ∀ Φ, P Φ → (∀ μ x, Φ.U μ x ∈ G.complexified) ∧
        (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S Φ.U y x ∈ G.complexified) ∧
        IsUnit (CompressedInverse.ckern (piD (S.ef ⁻¹' ΩD)) (DeltaS S.toDomSeq Φ.U (Wf S Φ.U))) := fun Φ hΦ => by
      obtain ⟨h1, h2, h3, -⟩ := hPg Φ hΦ
      exact ⟨h1, h2, h3⟩
    exact gw_dir_family hme heM hD G hG RW cw κ h28 hsep hδ hr1 hlog hr2 hr4 hP hM3 hL4 hPg' hDk hxDk hZP hC hxC
      hW hxW hGG hA hRho hGa hxGa hZR hZR2 hPG hxPG hQ1 hB hZU hE hxE Yh hYh hI hT (by linarith)
  have hKf' := hKf.mono_rate src1_nonneg (show δ / 4 / 2 ≤ δ by linarith)
  have hCf' := hCf.mono_rate src1_nonneg (show δ / 4 / 2 ≤ δ by linarith)
  have h0' := h0.mono_rate src1_nonneg (show δ / 4 / 2 ≤ δ by linarith)
  exact gw_G_of_dir hme heM hD hG h28 hsep β hδ8 _ hdir hKf' hCf' hPg hr5 hr6 hsmall hP hM2 hRMS hn hRMT hK h0' hx0 h0r h0L h0V

end WalkFamilies
end CoreLean

end
