module

public import CoreLean.GD27

@[expose] public section

/-! # `lem:g-walks` for one sequence, with the constants of the factors normalised

The constants of the families of the factors are given in the form `a₀·n` (the families of `D_κπG_a`, `𝒜_□`,
`ℬ_□`, `D_κπG_aQ'^*`), `a₀·n/M_w` (`𝒯⁵_□`), `n/M_w` (`𝒵^P_□`, `ρ₁`, `𝒵^ρ_□`, `𝒵^ρ'_□`, `𝒵^u_□`, (G1), (G2)) or `n`.
Then `|a₀^{-1}|·gwDirConst` is `gwDirConst` of the numbers `n` (`gwDirConst_smul`, `gwTheta_smul`), at most
`gwDirK/M_w` (`gwDirConst_le`), and the remainder constant is at most `K_θ/M_w` with `K_θ = gwKθ`, which depends on
the sequence through `L` only. Under `2c₁N''K_θ ≤ M_w` the condition `c₁N''θ ≤ ½` of `gw_per_seq` holds and the
constant `B₀(1 + 2c₁N''θ)` of the family of `G` is at most `2B₀`.
* `gwDirConst_smul`, `gwTheta_smul`, `gwKθ`, `gwKθ_congr`, `half_of_le'`, `gw_seq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

lemma gwDirConst_smul (S : SeqDom) (RW : ℕ) (δ a BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT : ℝ) :
    gwDirConst S RW δ (a * BDk) BZP BC BW BGG (a * BA) BRho BGa BZR BZR2 BPG BQ1 (a * BB) BZU (a * BE) BI (a * BT) =
      a * gwDirConst S RW δ BDk BZP BC BW BGG BA BRho BGa BZR BZR2 BPG BQ1 BB BZU BE BI BT := by
  rw [gwDirConst_eq, gwDirConst_eq, gwDirE_smul]

lemma gwTheta_smul (S : SeqDom) (N : ℕ) (BK BC : ℝ) (D : Fin 4 → ℝ) :
    gwTheta S N BK BC (fun κ => SequenceAverages.a0 S * D κ) =
      Real.sqrt N * (Real.sqrt N * (BK + BC + (D 0 + D 1 + D 2 + D 3))) := by
  have ha := SequenceAverages.a0_pos S
  have hn : ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹‖ = (SequenceAverages.a0 S)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  unfold gwTheta
  rw [hn]
  field_simp

/-- **`B₀(1 + 2c₁N''θ) ≤ 2B₀`** when `c₁N''θ ≤ ½`. -/
lemma const_two_le {B0 c N2 θ : ℝ} (hB0 : 0 ≤ B0) (h : c * N2 * θ ≤ 1 / 2) (L : ℝ) :
    B0 + c * L ^ (0 : ℤ).natAbs * N2 * B0 * (2 * θ) ≤ 2 * B0 := by
  simp only [Int.natAbs_zero, pow_zero, mul_one]
  nlinarith [mul_le_mul_of_nonneg_left h hB0]

/-- **`K_θ`**: `M_w` times the bound of the remainder constant. -/
def gwKθ (S : SeqDom) (N RW : ℕ) (δ nK nCf : ℝ) (nDk : Fin 4 → ℝ) (nZP BC BW BGG : ℝ) (nA : Fin 4 → ℝ)
    (nRho BGa nZR nZR2 BPG BQ1 : ℝ) (nB : Fin 4 → ℝ) (nZU : ℝ) (nE : Fin 4 → ℝ) (BI : ℝ) (nT : Fin 4 → ℝ) : ℝ :=
  Real.sqrt N * (Real.sqrt N * (nK + nCf +
    (gwDirK S RW δ (nDk 0) nZP BC BW BGG (nA 0) nRho BGa nZR nZR2 BPG BQ1 (nB 0) nZU (nE 0) BI (nT 0) +
      gwDirK S RW δ (nDk 1) nZP BC BW BGG (nA 1) nRho BGa nZR nZR2 BPG BQ1 (nB 1) nZU (nE 1) BI (nT 1) +
      gwDirK S RW δ (nDk 2) nZP BC BW BGG (nA 2) nRho BGa nZR nZR2 BPG BQ1 (nB 2) nZU (nE 2) BI (nT 2) +
      gwDirK S RW δ (nDk 3) nZP BC BW BGG (nA 3) nRho BGa nZR nZR2 BPG BQ1 (nB 3) nZU (nE 3) BI (nT 3))))

lemma gwKθ_congr {S T : SeqDom} (h : S.L = T.L) (N RW : ℕ) (δ nK nCf : ℝ) (nDk : Fin 4 → ℝ) (nZP BC BW BGG : ℝ)
    (nA : Fin 4 → ℝ) (nRho BGa nZR nZR2 BPG BQ1 : ℝ) (nB : Fin 4 → ℝ) (nZU : ℝ) (nE : Fin 4 → ℝ) (BI : ℝ)
    (nT : Fin 4 → ℝ) :
    gwKθ S N RW δ nK nCf nDk nZP BC BW BGG nA nRho BGa nZR nZR2 BPG BQ1 nB nZU nE BI nT =
      gwKθ T N RW δ nK nCf nDk nZP BC BW BGG nA nRho BGa nZR nZR2 BPG BQ1 nB nZU nE BI nT := by
  unfold gwKθ
  rw [gwDirK_congr h, gwDirK_congr h, gwDirK_congr h, gwDirK_congr h]

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
variable (G : GaugeGroup N) (hG : G.LieInput) (RW : ℕ) (cw : ℝ)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "CL" => (Fine → Mat) →L[ℂ] (Fine → Mat)
local notation "DD" => S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "cl" => LinearMap.toContinuousLinearMap
set_option quotPrecheck false in
local notation "QD" => {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}
local notation "QW" => Qw (hM := hM) (hR := hR) (N := N) G cw

/-- **`lem:g-walks` for one sequence** with the constants of the factors `a₀^k·n` or `n/M_w`, under
`2c₁N''K_θ ≤ M_w`. -/
theorem gw_seq (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ : ℝ} (hδ : 0 < δ)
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
    {nDk nA nB nE nT : Fin 4 → ℝ}
    {IDk : Fin 4 → Type} {ωDk : ∀ κ, IDk κ → RWalk hD RW} {KDk : ∀ κ, IDk κ → Quad S N → CL}
    (hDkF : ∀ κ : Fin 4, ∃ b : IDk κ → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (SequenceAverages.a0 S * nDk κ) 1 δ (ωDk κ) b
        (KDk κ) ∧
      ∀ Φ, P Φ → IsWalkExpansion (KDk κ) Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U))))
    {ωA : Fin 4 → QD → RWalk hD RW}
    (hAF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (SequenceAverages.a0 S * nA κ) (1) δ (ωA κ) b
        (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwA hme heM hD hG κ U hq) q.1 Φ))
    {ωB : Fin 4 → QD → RWalk hD RW}
    (hBF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (SequenceAverages.a0 S * nB κ) (-3) δ (ωB κ) b
        (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwB hme heM hD hG κ U hq) q.1 Φ))
    {IE : Fin 4 → Type} {ωE : ∀ κ, IE κ → RWalk hD RW} {KE : ∀ κ, IE κ → Quad S N → CL}
    (hEF : ∀ κ : Fin 4, ∃ b : IE κ → ℝ,
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) (SequenceAverages.a0 S * nE κ) 1 δ (ωE κ) b
        (KE κ) ∧
      ∀ Φ, P Φ → IsWalkExpansion (KE κ) Φ (cl (DdL true Φ.U κ * (piF0 hG Set.univ * Gaop Φ.U) * Qsd S Φ.U)))
    {ωT : Fin 4 → QD → RWalk hD RW}
    (hTF : ∀ κ : Fin 4, ∃ b : QD → ℝ,
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) (SequenceAverages.a0 S * (nT κ / (S.L : ℝ) ^ S.mM)) 0 δ
        (ωT κ) b
        (fun q Φ => oneCubeG hD (fun q hq U => gwT5 hme heM hD hG κ U hq) q.1 Φ))
    {ωZP : QD → RWalk hD RW} {bZP : QD → ℝ} {BZP : ℝ}
    (hZP : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZP (0) δ ωZP bZP
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZP hme heM hD hq U) q.1 Φ))
    {IC : Type} {ωC : IC → RWalk hD RW} {bC : IC → ℝ} {KC : IC → Quad S N → CL} {BC : ℝ}
    (hC : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BC (-4) δ ωC bC KC)
    (hxC : ∀ Φ, P Φ → IsWalkExpansion KC Φ (cl (blockSiteInverse hG S DD Φ.U)))
    {IW : Type} {ωW : IW → RWalk hD RW} {bW : IW → ℝ} {KW : IW → Quad S N → CL} {BW : ℝ}
    (hW : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BW (2) δ ωW bW KW)
    (hxW : ∀ Φ, P Φ → IsWalkExpansion KW Φ (cl (Qd S Φ.U * (piF0 hG Set.univ * Gaop Φ.U))))
    {ωGG : QD → RWalk hD RW} {bGG : QD → ℝ} {BGG : ℝ}
    (hGG : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind (QW) BGG (1) δ ωGG bGG
      (fun q Φ => oneCubeG hD (fun q _ U => gwG hG hM hR hme heM hD U q) q.1 Φ))
    {ωRho : QD → RWalk hD RW} {bRho : QD → ℝ} {BRho : ℝ}
    (hRho : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BRho (0) δ ωRho bRho
      (fun q Φ => (PB S N).comp (oneCubeT (hD := hD) (fun q _ U => gwRho1 hG hM hR hme heM hD U q) q.1 Φ)))
    {IGa : Type} {ωGa : IGa → RWalk hD RW} {bGa : IGa → ℝ} {KGa : IGa → Quad S N → CL} {BGa : ℝ}
    (hGa : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BGa (2) δ ωGa bGa KGa)
    (hxGa : ∀ Φ, P Φ → IsWalkExpansion KGa Φ (cl (Gaop Φ.U)))
    {ωZR : QD → RWalk hD RW} {bZR : QD → ℝ} {BZR : ℝ}
    (hZR : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR (-4) δ ωZR bZR
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR hme heM hD hG hq U) q.1 Φ))
    {ωZR2 : QD → RWalk hD RW} {bZR2 : QD → ℝ} {BZR2 : ℝ}
    (hZR2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BZR2 (-2) δ ωZR2 bZR2
      (fun q Φ => oneCubeT (hD := hD) (fun q hq U => gwZR2 hme heM hD hG hq U) q.1 Φ))
    {IPG : Type} {ωPG : IPG → RWalk hD RW} {bPG : IPG → ℝ} {KPG : IPG → Quad S N → CL} {BPG : ℝ}
    (hPG : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (QW) BPG (2) δ ωPG bPG KPG)
    (hxPG : ∀ Φ, P Φ → IsWalkExpansion KPG Φ (cl (piF0 hG Set.univ * Gaop Φ.U)))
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
      ωK bK (fun q Φ => oneCubeG hD (fun q _ U => gwK hG hM hR hme heM hD U q) q.1 Φ))
    {ωCf : QD → RWalk hD RW} {bCf : QD → ℝ} {BCf : ℝ}
    (hCf : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind1 (QW) BCf 0 δ
      ωCf bCf (fun q Φ => oneCubeG hD (fun q _ U => gwC hG hM hR hme heM hD U q) q.1 Φ))
    (β : ℝ) {B0 : ℝ} {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Forms →L[ℂ] Forms}
    (h0 : IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (QW) B0 1 δ ω0 b0 K0)
    (hx0 : ∀ Φ, P Φ → IsWalkExpansion K0 Φ (cl (WalkIdentities.G0 (fun q => HL (hWDir S hM hR hD q))
      (vectorCubeGreen hM hR hme heM hD hG Φ.U))))
    {nZP nRho nZR nZR2 nZU nK nCf : ℝ}
    (eZP : BZP = nZP / (S.L : ℝ) ^ S.mM) (eRho : BRho = nRho / (S.L : ℝ) ^ S.mM) (eZR : BZR = nZR / (S.L : ℝ) ^ S.mM)
    (eZR2 : BZR2 = nZR2 / (S.L : ℝ) ^ S.mM) (eZU : BZU = nZU / (S.L : ℝ) ^ S.mM) (eK : BK = nK / (S.L : ℝ) ^ S.mM) (eCf : BCf = nCf / (S.L : ℝ) ^ S.mM)
    (hnDk : ∀ κ, 0 ≤ nDk κ) (hnA : ∀ κ, 0 ≤ nA κ) (hnB : ∀ κ, 0 ≤ nB κ) (hnE : ∀ κ, 0 ≤ nE κ)
    (hnZP : 0 ≤ nZP) (hBC : 0 ≤ BC) (hBW : 0 ≤ BW) (hBGG : 0 ≤ BGG) (hnRho : 0 ≤ nRho) (hBGa : 0 ≤ BGa)
    (hnZR : 0 ≤ nZR) (hnZR2 : 0 ≤ nZR2) (hBPG : 0 ≤ BPG) (hBQ1 : 0 ≤ BQ1) (hnZU : 0 ≤ nZU) (hBI : 0 ≤ BI)
    (hB0 : 0 ≤ B0)
    (hX1 : 2 * ((S.toContSeq).c1 (1 / 2) (δ / 4 / 2 / 2) * countN2 S.L RW) *
      gwKθ S N RW δ nK nCf nDk nZP BC BW BGG nA nRho BGa nZR nZR2 BPG BQ1 nB nZU nE BI nT ≤ (S.L : ℝ) ^ S.mM)
    (hX2 : 2 * ((S.toContSeq).c1 (1 / 4) (δ / 4 / 2 / 2) * countN2 S.L RW) *
      gwKθ S N RW δ nK nCf nDk nZP BC BW BGG nA nRho BGa nZR nZR2 BPG BQ1 nB nZU nE BI nT ≤ (S.L : ℝ) ^ S.mM)
    (h0r : ∀ ι, (ω0 ι).first.2 = 0) (h0L : LieValued G K0)
    (h0V : ∀ ι Φ f μ x, x ∉ enl (ω0 ι).first.1 0 → K0 ι Φ f μ x = 0) :
    ∃ b : I0 ⊕ ProdIdx ω0 (gwChainW (rgW (hD' := hD) (RW := RW) (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf)) → ℝ,
      (∀ ι, (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf ι).first.2 = 0) ∧
      LieValued G (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) ∧
      (∀ i Φ f μ x, x ∉ enl (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf i).first.1 0 →
        (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) i Φ f μ x = 0) ∧
      IsWalkFamily G (sourceKind1 (N := N) (S := S)) (fieldKind1 β) (QW) (2 * B0)
        1 (δ / 4 / 2 / 2 / 2) (godW hD ω0 (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT) ωK ωCf) b (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) ∧
      ∀ Φ, P Φ → IsWalkExpansion (godK hme heM hD hG (ω0 := ω0) (ωd := (psWd hD RW ωDk ωZP ωC ωW ωGG ωA ωRho ωGa ωZR ωZR2 ωPG ωQ1 ωB ωZU ωE ωI ωT)) (ωK := ωK) (ωC := ωCf) K0 (psKd hme heM hD G hG RW (ωDk := ωDk) (ωZP := ωZP) (ωC := ωC) (ωW := ωW) (ωGG := ωGG) (ωA := ωA) (ωRho := ωRho) (ωGa := ωGa) (ωZR := ωZR) (ωZR2 := ωZR2) (ωPG := ωPG) (ωQ1 := ωQ1) (ωB := ωB) (ωZU := ωZU) (ωE := ωE) (ωI := ωI) (ωT := ωT) Yh KDk KC KW KGa KPG KE)) Φ (cl (GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) Φ.U 1 DD
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'))) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have ha := SequenceAverages.a0_pos S
  have hDir : ∀ κ, gwDirConst S RW δ (nDk κ) (nZP / (S.L : ℝ) ^ S.mM) BC BW BGG (nA κ) (nRho / (S.L : ℝ) ^ S.mM) BGa (nZR / (S.L : ℝ) ^ S.mM)
      (nZR2 / (S.L : ℝ) ^ S.mM) BPG BQ1 (nB κ) (nZU / (S.L : ℝ) ^ S.mM) (nE κ) BI (nT κ / (S.L : ℝ) ^ S.mM) ≤
      gwDirK S RW δ (nDk κ) nZP BC BW BGG (nA κ) nRho BGa nZR nZR2 BPG BQ1 (nB κ) nZU (nE κ) BI (nT κ) / (S.L : ℝ) ^ S.mM :=
    fun κ => gwDirConst_le S RW hδ (hnDk κ) hnZP hBC hBW hBGG (hnA κ) hnRho hBGa hnZR hnZR2 hBPG hBQ1 (hnB κ) hnZU
      (hnE κ) hBI
  have hθ : gwTheta S N (nK / (S.L : ℝ) ^ S.mM) (nCf / (S.L : ℝ) ^ S.mM) (fun κ => gwDirConst S RW δ (SequenceAverages.a0 S * nDk κ) (nZP / (S.L : ℝ) ^ S.mM) BC BW BGG
      (SequenceAverages.a0 S * nA κ) (nRho / (S.L : ℝ) ^ S.mM) BGa (nZR / (S.L : ℝ) ^ S.mM) (nZR2 / (S.L : ℝ) ^ S.mM) BPG BQ1 (SequenceAverages.a0 S * nB κ) (nZU / (S.L : ℝ) ^ S.mM) (SequenceAverages.a0 S * nE κ) BI
      (SequenceAverages.a0 S * (nT κ / (S.L : ℝ) ^ S.mM))) ≤
      gwKθ S N RW δ nK nCf nDk nZP BC BW BGG nA nRho BGa nZR nZR2 BPG BQ1 nB nZU nE BI nT / (S.L : ℝ) ^ S.mM := by
    simp only [gwDirConst_smul]
    rw [gwTheta_smul]
    calc _ ≤ Real.sqrt N * (Real.sqrt N * (nK / (S.L : ℝ) ^ S.mM + nCf / (S.L : ℝ) ^ S.mM +
          (gwDirK S RW δ (nDk 0) nZP BC BW BGG (nA 0) nRho BGa nZR nZR2 BPG BQ1 (nB 0) nZU (nE 0) BI (nT 0) / (S.L : ℝ) ^ S.mM +
            gwDirK S RW δ (nDk 1) nZP BC BW BGG (nA 1) nRho BGa nZR nZR2 BPG BQ1 (nB 1) nZU (nE 1) BI (nT 1) / (S.L : ℝ) ^ S.mM +
            gwDirK S RW δ (nDk 2) nZP BC BW BGG (nA 2) nRho BGa nZR nZR2 BPG BQ1 (nB 2) nZU (nE 2) BI (nT 2) / (S.L : ℝ) ^ S.mM +
            gwDirK S RW δ (nDk 3) nZP BC BW BGG (nA 3) nRho BGa nZR nZR2 BPG BQ1 (nB 3) nZU (nE 3) BI (nT 3) / (S.L : ℝ) ^ S.mM)))
          := by gcongr <;> exact hDir _
      _ = _ := by unfold gwKθ; ring
  have hN2 : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
  have hs1 := half_of_le (mul_nonneg (c1_nonneg (S := S) _ _) hN2) hX hX1 hθ
  have hs2 := half_of_le (mul_nonneg (c1_nonneg (S := S) _ _) hN2) hX hX2 hθ
  subst eZP eRho eZR eZR2 eZU eK eCf
  obtain ⟨b, hrad, hlie, hvan, hfam, hexp⟩ := gw_per_seq hme heM hD G hG RW cw h28 hsep hδ hr1 hlog hr2 hr4 hr5 hr6 hP hM3 hL4
    hPg hM2 hRMS hn hRMT hK hDkF hAF hBF hEF hTF hZP hC hxC hW hxW hGG hRho hGa hxGa hZR hZR2 hPG hxPG hQ1 hZU Yh
    hYh hI hKf hCf β h0 hx0 hs1 h0r h0L h0V
  exact ⟨b, hrad, hlie, hvan, hfam.mono_const (const_two_le hB0 hs2 _), hexp⟩

end WalkFamilies
end CoreLean

end
